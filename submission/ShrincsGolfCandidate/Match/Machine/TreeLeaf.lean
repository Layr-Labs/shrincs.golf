import ShrincsGolfCandidate.Match.Machine.TreeLeafFrame
import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldRun
import ShrincsGolfCandidate.Match.Machine.HtVerDbl
import ShrincsGolfCandidate.Match.Machine.TreeLeafPos

section E1TreeLeafChain

/-! # Lane T1: one chain of `ht_leaf` (hybrid guest VM calling native `poly_at` and `run_fold`) -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.S2769.Scheme.Fold (foldChainM pairOf)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000

theorem hybRun_ghost {s : MachineState} {α γ : Type} (g0 : γ) {y : OracleComp HashSpec (α × γ)} {m : Nat}
    {P : MachineState → α → ExecCost → Prop} (h : HybRun s (Prod.fst <$> y) m P) : HybRun s y m (fun t x c => P t x.1 c) :=
  fun h0 hm => simRun_ghost g0 (h h0 hm)

/-! ### One call of `run_fold` -/

/-- `n` steps of chain `c`, ordinary or absorbing. `es`: ends of the ordinary chains. -/
def runM (l tree lf c : Nat) (es : List Node) (st n : Nat) (x : Node) : OracleComp HashSpec Node :=
  if c < foldA l then htChainM l tree lf c st n x else foldChainM l tree lf c es st n x

theorem runM_add (l tree lf c : Nat) (es : List Node) (a b st : Nat) (x : Node) :
    runM l tree lf c es st (a + b) x = runM l tree lf c es st a x >>= fun mid => runM l tree lf c es (st + a) b mid := by
  unfold runM; split_ifs
  · exact htChainM_add ..
  · exact foldChainM_add ..

/-- What `run_fold` needs before chain `c`. -/
def FoldPre (s : MachineState) (l tree c : Nat) (es : List Node) : Prop := foldA l ≤ c → es.length = foldA l ∧ if c = foldA l then EndsIn s l es else PairBlk s l tree es

theorem endsKeep {s t : MachineState} {l : Nat} {es : List Node} {rs : List (Nat × Nat)} (hl : l < 4) (h : EndsIn s l es) (hr : t.getReg .x24 = s.getReg .x24) (hm : MemEqOutside rs s t)
    (ho : ∀ r ∈ rs, r.2 ≤ 0x1610 ∨ 0x1750 ≤ r.1) : EndsIn t l es := by
  have hM : 2 * foldM l ≤ 20 := by rcases layer_cases hl with rfl | rfl | rfl | rfl <;> decide
  refine ⟨fun i hi => ?_, hr.trans h.hi⟩
  rw [hm _ fun r hx => by have := ho r hx; natw; omega, hm _ fun r hx => by have := ho r hx; natw; omega]
  exact h.mem i hi

theorem pairKeep {s t : MachineState} {l tree : Nat} {es : List Node} {rs : List (Nat × Nat)} (hl : l < 4) (h : PairBlk s l tree es) (hm : MemEqOutside rs s t)
    (ho : ∀ r ∈ rs, r.2 ≤ 0x3600 ∨ 0x38d0 ≤ r.1) : PairBlk t l tree es := fun p hp => by
  have hM : foldM l ≤ 10 := by rcases layer_cases hl with rfl | rfl | rfl | rfl <;> decide
  have k : ∀ z < 72, t.getMem (BitVec.ofNat 64 (pairA p + z)) = s.getMem (BitVec.ofNat 64 (pairA p + z)) := fun z hz =>
    hm _ fun r hx => by
      have := ho r hx
      have hz' : pairA p + z < 2 ^ 64 ∧ 0x3600 ≤ pairA p + z ∧ pairA p + z < 0x38d0 := by unfold pairA; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hz'.1]; omega
  have k0 := k 0 (by omega)
  rw [Nat.add_zero] at k0
  rw [k0, k 16 (by omega), k 40 (by omega), k 48 (by omega), k 56 (by omega), k 64 (by omega)]
  exact h p hp

theorem FoldPre.keep {s t : MachineState} {l tree c : Nat} {es : List Node} {rs : List (Nat × Nat)} (hl : l < 4) (h : FoldPre s l tree c es) (hr : t.getReg .x24 = s.getReg .x24)
    (hm : MemEqOutside rs s t) (ho : ∀ r ∈ rs, (r.2 ≤ 0x1610 ∨ 0x1750 ≤ r.1) ∧ (r.2 ≤ 0x3600 ∨ 0x38d0 ≤ r.1)) : FoldPre t l tree c es := fun hc => by
  obtain ⟨h1, h2⟩ := h hc
  refine ⟨h1, ?_⟩
  split_ifs at h2 ⊢
  · exact endsKeep hl h2 hr hm fun r hx => (ho r hx).1
  · exact pairKeep hl h2 hm fun r hx => (ho r hx).2

/-- Costs of a call: `59 + r + a n` steps, `59 + r + b n` cycles (hybrid VM `run_fold` + native `fold_hot`). -/
def Rt (l c r a b : Nat) : Prop := (c < foldA l ∧ r = 149 ∧ a = 21 ∧ b = 23) ∨ (c = foldA l ∧ r = 4666 ∧ a = 26 ∧ b = 28) ∨ (foldA l < c ∧ r = 490 ∧ a = 26 ∧ b = 28)

/-- Cold entry sequence from `pc` to `target` (at most `1 + extra` cold guest instructions). -/
def FoldEntry (pc target : Word) (s : MachineState) (extra : Nat) : Prop :=
  ∃ t n, n ≤ 1 + extra ∧ ColdSteps s n n t ∧ t.pc = target ∧
    t.getReg .x1 &&& ~~~1#64 = pc + 4#64 ∧ RegsPreserved [.x1, .x5] s t ∧ ∀ a, t.getMem a = s.getMem a

private theorem cold_add4_even {pc : Word} (hp : ColdPC pc) : (pc + 4#64) &&& ~~~1#64 = pc + 4#64 := by
  obtain ⟨_, h4, _, _, _⟩ := hp.unpack
  apply bv_and_not_one_of_even
  rw [BitVec.toNat_add, show (4#64 : Word).toNat = 4 from rfl]
  omega

theorem directEntry {pc target : Word} (h : CallAt signImage pc target) (hp : ColdPC pc)
    (s : MachineState) (hpc : s.pc = pc) (extra : Nat) : FoldEntry pc target s extra := by
  obtain ⟨t, st, p, a, r, m⟩ := cold_call_step h hp s hpc
  exact ⟨t, 1, by omega, st, p, by rw [a]; exact cold_add4_even hp, r.mono (by decide), m⟩

def FullRoute (l : Nat) : Prop :=
  ∀ s : MachineState, s.pc = SG_PC_ht_leaf + 0x114#64 → s.getReg .x8 = BitVec.ofNat 64 l →
    FoldEntry (SG_PC_ht_leaf + 0x114#64) SG_PC_run_fold s 3

theorem chainCall {off : Word} {extra : Nat}
    (s : MachineState) (entry : FoldEntry (SG_PC_ht_leaf + off) SG_PC_run_fold s extra)
    (l tree lf c start steps : Nat) (nd : Node) (es : List Node) {r a b : Nat} (hR : Rt l c r a b) (hl : l < 4) (hc : c < htL l)
    (hb : start + steps ≤ htW l - 1) (hP : FoldPre s l tree c es)
    (hn : NodeRegs s .x10 .x11 .x12 nd) (h13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0) (h14 : s.getReg .x14 = BitVec.ofNat 64 tree)
    (h15 : s.getReg .x15 = BitVec.ofNat 64 start) (h16 : s.getReg .x16 = BitVec.ofNat 64 steps) (h17 : s.getReg .x17 = 0#64) :
    HybRun s (runM l tree lf c es start steps nd) (25 * (1 + extra) + 59 + r + a * steps) (fun t res k =>
      t.pc = SG_PC_ht_leaf + off + 4#64 ∧ NodeRegs t .x10 .x11 .x12 res ∧ RegsPreserved callerClob s t ∧ MemEqOutside [(0x1000, 0x1060), (0x3600, 0x38d0)] s t ∧
      (foldA l ≤ c → PairBlk t l tree es) ∧ Cost k (27 * (1 + extra) + 59 + r + b * steps) steps) := by
  obtain ⟨-, -, hW1, hW2, -⟩ := htL_bd hl
  obtain ⟨u, n, hnStep, hu, upc, ura, ur, um⟩ := entry
  have k : ∀ r, r ∉ [Reg.x1, Reg.x5] → u.getReg r = s.getReg r := ur
  have A : ChainArgs u l tree lf c start steps nd := ⟨⟨(k _ (by decide)).trans hn.1, (k _ (by decide)).trans hn.2.1, (k _ (by decide)).trans hn.2.2⟩, (k _ (by decide)).trans h13,
    (k _ (by decide)).trans h14, (k _ (by decide)).trans h15, (k _ (by decide)).trans h16, (k _ (by decide)).trans h17⟩
  by_cases h0 : c < foldA l
  · have h := SgNat.hyb_run_fold_low u upc l tree lf c start steps nd hl h0 hb A
    rw [runM, if_pos h0]
    obtain ⟨-, rfl, rfl, rfl⟩ | ⟨z, -⟩ | ⟨z, -⟩ := hR
    · refine (hybPre hu h fun t res c0 c' _ hc0 hbl0 _ ⟨h2, ⟨h1, h5, h6⟩, h8⟩ => ?_).conseq (by omega) (fun _ _ _ h _ => h)
      refine ⟨h1.trans ura, h2, ur.trans h5 (by decide) (by decide),
        fun a ha => (h6 a fun r hx => ha r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto)).trans (um a),
        fun h => absurd h (by omega), ?_⟩
      have h8c := h8.1; have h8b := h8.2
      exact ⟨by simp only [ExecCost.add, hbl0, Nat.zero_add]; omega, by simp only [ExecCost.add, hbl0, Nat.zero_add]; omega⟩
    all_goals omega
  · have P : FoldPre u l tree c es := hP.keep (rs := []) hl (k _ (by decide)) (fun a _ => um a) (by simp)
    obtain ⟨p1, p2⟩ := P (by omega)
    have h := SgNat.hyb_run_fold_high u upc l tree lf c start steps nd es hl (by omega) hc hb p1 A p2
    rw [runM, if_neg h0]
    have hC : SgNat.foldVmOv l c = 59 + r ∧ a = 26 ∧ b = 28 := by
      unfold SgNat.foldVmOv
      rcases hR with ⟨z, -⟩ | ⟨z, rfl, rfl, rfl⟩ | ⟨z, rfl, rfl, rfl⟩
      · omega
      · rw [if_pos z]; exact ⟨rfl, rfl, rfl⟩
      · rw [if_neg (by omega)]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨hOv, rfl, rfl⟩ := hC
    rw [hOv] at h
    refine (hybPre hu h fun t res c0 c' _ hc0 hbl0 _ ⟨h2, h3, ⟨h1, h5, h6⟩, h8⟩ => ?_).conseq (by omega) (fun _ _ _ h _ => h)
    refine ⟨h1.trans ura, h2, ur.trans h5 (by decide) (by decide), fun a ha => (h6 a ha).trans (um a), fun _ => h3, ?_⟩
    have h8c := h8.1; have h8b := h8.2
    exact ⟨by simp only [ExecCost.add, hbl0, Nat.zero_add]; omega, by simp only [ExecCost.add, hbl0, Nat.zero_add]; omega⟩

/-- One chain as the ideal leaf runs it: end and opened value. -/
def oneChainM (l tree lf : Nat) (cs ds : List Nat) (es : List Node) (c : Nat) : OracleComp HashSpec (Node × Node) := do
  let mid ← runM l tree lf c es 0 (htW l - 1 - ds.getD c 0) (startOf cs lf c)
  let fin ← runM l tree lf c es (htW l - 1 - ds.getD c 0) (ds.getD c 0) mid
  pure (fin, mid)

theorem oneChainM_fst (l tree lf : Nat) (cs ds : List Nat) (es : List Node) (c : Nat) (hd : ds.getD c 0 ≤ htW l - 1) :
    Prod.fst <$> oneChainM l tree lf cs ds es c = runM l tree lf c es 0 (htW l - 1) (startOf cs lf c) := by
  conv_rhs => rw [← Nat.sub_add_cancel hd, runM_add, Nat.zero_add]
  simp [oneChainM]

theorem out1 {a : Word} {r : Nat × Nat} (h : a.toNat < r.1 ∨ r.2 ≤ a.toNat) : ∀ x ∈ [r], a.toNat < x.1 ∨ x.2 ≤ a.toNat := List.forall_mem_singleton.2 h
theorem out2 {a : Word} {r r' : Nat × Nat} (h : a.toNat < r.1 ∨ r.2 ≤ a.toNat) (h' : a.toNat < r'.1 ∨ r'.2 ≤ a.toNat) : ∀ x ∈ [r, r'], a.toNat < x.1 ∨ x.2 ≤ a.toNat :=
  List.forall_mem_cons.2 ⟨h, out1 h'⟩

/-- Where chain `c` is saved. -/
def slotR (sv c : Nat) : Nat × Nat := if sv = 0 then (0, 0) else (sv + 32 * c, sv + 32 * c + 32)

/-- Fixed step/cycle overheads of `oneChain_spec` (excluding `a*(W-1)` / `b*(W-1)`). -/
def ocS (sv r : Nat) : Nat := if sv = 0 then 2089 + r else 2573 + 2 * r
def ocC (sv r : Nat) : Nat := if sv = 0 then 2733 + r else 3251 + 2 * r

theorem oneChain_spec {F l tree lf sv : Nat} {cb : Word} {c : Nat} (route : FullRoute l) (cs ds : List Nat) (es : List Node) {r a b : Nat} (hR : Rt l c r a b)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_leaf + 0x68#64) (h : LeafRegs s F l tree lf sv cb c) (hl : l < 4) (hlf : lf < 4096) (hc : c < htL l)
    (hF8 : F % 8 = 0) (hFlo : VM_HI + 32 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES) (hsv8 : sv % 8 = 0) (hsv : sv + 704 ≤ 0x3600)
    (hcb : CBuf cb) (hcs : CoefAt s cb cs) (hds : ds.getD c 0 < htW l) (hw : sv ≠ 0 → 0x2000 ≤ sv ∧ WDigs s ds (htL l)) (hP : FoldPre s l tree c es) :
    HybRun s (oneChainM l tree lf cs ds es c) (ocS sv r + a * (htW l - 1)) (fun t y k =>
      t.pc = SG_PC_ht_leaf + 0x118#64 ∧ NodeRegs t .x10 .x11 .x12 y.1 ∧ RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1000, 0x1060), (0x3600, 0x38d0), slotR sv c, (F - 32, F), (F + 104, F + 128)] s t ∧ (sv ≠ 0 → NodeAt t (BitVec.ofNat 64 (sv + 32 * c)) y.2) ∧
      (foldA l ≤ c → PairBlk t l tree es) ∧ Cost k (ocC sv r + b * (htW l - 1)) (htW l - 1)) := by
  have split : ∀ z d, d ≤ htW l - 1 → z * (htW l - 1 - d) + z * d = z * (htW l - 1) := fun z d hd => by rw [← Nat.mul_add, Nat.sub_add_cancel hd]
  obtain ⟨hL1, hL2, hW1, hW2, _⟩ := htL_bd hl
  have hc' : c < 22 := by omega
  have hFhi' := hFhi; unfold MEMORY_BYTES at hFhi'
  have hFlo' := hFlo; unfold VM_HI at hFlo'
  -- start value: lfA (7 cold) + call poly_at (1 cold) + hyb_poly_at (1480 st / 2080 cyc) + lfB (6 cold)
  obtain ⟨s1, a1, p1, r1, m1, v1, w1⟩ := lfA_spec s hpc h hlf hc'
  obtain ⟨s2, a2, p2, ra2, r2, m2⟩ := cold_call_step sg_leaf_c0 (htLeaf_cold_all 33 (by decide)) s1 p1
  have R2 : RegsPreserved callerClob s s2 := r1.trans r2 (fun _ h => h) (by decide)
  have M2 : ∀ a, s2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have sp2 : (s2.getReg .x2).toNat = F := by rw [(h.keep R2).r2, BitVec.toNat_ofNat]; omega
  have hPoly := SgNat.hyb_poly_at s2 p2 (L_MAX * (lf % 12) + c + 1) cb cs (by simp only [L_MAX]; omega) hcb
    (coef_keep (rs := []) (fun a _ => M2 a) hcs hcb (by simp))
    ⟨by rw [sp2]; exact hF8, by rw [sp2]; omega, by rw [sp2]; unfold MEMORY_BYTES; omega⟩
    (by rw [sp2]; exact hFlo) ((r2 _ (by decide)).trans v1) ((r2 _ (by decide)).trans w1)
  have hPre : HybRun s (pure ()) 1830 (fun s4 _ c0 =>
      s4.pc = SG_PC_ht_leaf + (if sv = 0 then 0x104#64 else 0xa0#64) ∧
      RegsPreserved callerClob s s4 ∧ MemEqOutside [(F - 32, F)] s s4 ∧
      NodeRegs s4 .x10 .x11 .x12 (startOf cs lf c) ∧ s4.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0 ∧
      FoldPre s4 l tree c es ∧ Cost c0 2458 0) := by
    have h1 : HybRun s2 (pure ()) (1480 + 25 * 6) (fun s4 _ c0 =>
        s4.pc = SG_PC_ht_leaf + (if sv = 0 then 0x104#64 else 0xa0#64) ∧
        RegsPreserved callerClob s s4 ∧ MemEqOutside [(F - 32, F)] s s4 ∧
        NodeRegs s4 .x10 .x11 .x12 (startOf cs lf c) ∧ s4.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0 ∧
        FoldPre s4 l tree c es ∧ Cost c0 2242 0) := by
      refine HybRun.then_steps_var27 (M := 6) hPoly fun s3 _ c3 ⟨v3, ⟨p3, r3, m3⟩, hc3⟩ _ => ?_
      have p3' : s3.pc = SG_PC_ht_leaf + 0x88#64 := by rw [p3, ra2]; decide
      have R3 : RegsPreserved callerClob s s3 := R2.trans r3 (fun _ h => h) (fun _ h => h)
      have M3 : MemEqOutside [(F - 32, F)] s s3 := fun a ha => (m3 a (by rw [stk, sp2]; exact ha)).trans (M2 a)
      obtain ⟨s4, a4, p4, r4, m4, v4⟩ := lfB_spec s3 p3' (h.keep R3) hl hlf hc' (by omega)
      have R4 : RegsPreserved callerClob s s4 := R3.trans r4 (fun _ h => h) (by decide)
      have M4 : MemEqOutside [(F - 32, F)] s s4 := fun a ha => (m4 a).trans (M3 a ha)
      have V4 : NodeRegs s4 .x10 .x11 .x12 (startOf cs lf c) :=
        ⟨(r4 _ (by decide)).trans v3.1, (r4 _ (by decide)).trans v3.2.1, (r4 _ (by decide)).trans v3.2.2⟩
      have P4 : FoldPre s4 l tree c es := hP.keep hl (R4 _ (by decide)) M4 (by simp only [List.forall_mem_singleton]; omega)
      refine ⟨6, 6, s4, le_rfl, a4, fun hk hc_4 _ hcy4 => ⟨p4, R4, M4, V4, v4, P4, ?_⟩⟩
      have h3c := hc3.1; have h3b := hc3.2
      exact ⟨by simp only [ExecCost.add, Nat.add_zero]; omega, by simp only [ExecCost.add, Nat.add_zero]; omega⟩
    refine (hybPre (a1.trans a2) h1 fun s4 _ c0 c' _ hc0 hbl0 _ ⟨q1, q2, q3, q4, q5, q6, q7⟩ => ?_).conseq (by decide) (fun _ _ _ h _ => h)
    have h7c := q7.1; have h7b := q7.2
    exact ⟨q1, q2, q3, q4, q5, q6, ⟨by simp only [ExecCost.add, hbl0, Nat.zero_add]; omega, by simp only [ExecCost.add, hbl0, Nat.zero_add]; omega⟩⟩
  rw [show oneChainM l tree lf cs ds es c = pure () >>= fun _ => oneChainM l tree lf cs ds es c from (pure_bind _ _).symm]
  by_cases h0 : sv = 0
  · simp only [ocS, ocC, if_pos h0]
    refine (HybRun.bind_flat (m₂ := 25 * 4 + (25 * (1 + 3) + 59 + r + a * (htW l - 1))) hPre fun s4 _ c0 ⟨p4, R4, M4, V4, v4, P4, hc0⟩ _ => ?_).conseq
      (by omega) (fun _ _ _ h _ => h)
    rw [if_pos h0] at p4
    obtain ⟨s5, a5, p5, r5, m5, x14, x15, x16, x17⟩ := lfG_spec s4 p4 (h.keep R4)
    have run := chainCall (off := 0x114#64) s5 (route s5 p5 ((r5 _ (by decide)).trans (h.keep R4).r8)) l tree lf c 0 (htW l - 1) (startOf cs lf c) es hR hl hc (by omega)
      (P4.keep (rs := []) hl (r5 _ (by decide)) (fun a _ => m5 a) (by simp))
      ⟨(r5 _ (by decide)).trans V4.1, (r5 _ (by decide)).trans V4.2.1, (r5 _ (by decide)).trans V4.2.2⟩ ((r5 _ (by decide)).trans v4) x14 x15 x16 x17
    rw [← oneChainM_fst l tree lf cs ds es c (by omega)] at run
    refine hybPre a5 (hybRun_ghost 0 run) fun t y cg c1 _ hcg hbg _ ⟨q1, q2, q3, q4, qP, q5⟩ => ?_
    refine ⟨by rw [q1, BitVec.add_assoc]; rfl, q2, (R4.trans r5 (fun _ h => h) (by decide)).trans q3 (fun _ h => h) (fun _ h => h), fun a ha => ?_,
      fun h => absurd h0 h, qP, ?_⟩
    · rw [q4 a (out2 (ha _ (by simp)) (ha _ (by simp))), m5, M4 a (out1 (ha _ (by simp)))]
    · have h0c := hc0.1; have h0b : c0.blocks = 0 := Nat.le_zero.mp hc0.2; have h5c := q5.1; have h5b := q5.2
      exact ⟨by simp only [ExecCost.add, hbg, h0b, Nat.zero_add, Nat.mul_zero] at h0c ⊢; omega,
             by simp only [ExecCost.add, hbg, h0b, Nat.zero_add]; omega⟩
  · simp only [ocS, ocC, if_neg h0]
    obtain ⟨hlo, hwd⟩ := hw h0
    refine (HybRun.bind_flat (m₂ := 25 * 12 + ((25 * (1 + 0) + 59 + r + a * (htW l - 1 - ds.getD c 0)) +
        (25 * 10 + ((25 * (1 + 0) + 59 + r + a * ds.getD c 0) + 25 * 1)))) hPre fun s4 _ c0 ⟨p4, R4, M4, V4, v4, P4, hc0⟩ _ => ?_).conseq
      (by have := split a _ (by omega : ds.getD c 0 ≤ htW l - 1); omega) (fun _ _ _ h _ => h)
    rw [if_neg h0] at p4
    obtain ⟨s5, a5, p5, r5, m5, x14, x15, x16, x17, y13, yd, yr⟩ := lfC_spec s4 p4 (h.keep R4) hc' hF8 (by omega) hFhi (ds.getD c 0) (by omega) hW2
      ((M4 _ (by simp only [List.forall_mem_singleton]; natw; omega)).trans (hwd c hc))
    have R5 : RegsPreserved callerClob s s5 := R4.trans r5 (fun _ h => h) (by decide)
    have run := chainCall (off := 0xd0#64) s5 (directEntry sg_leaf_c1 (htLeaf_cold_all 52 (by decide)) s5 p5 0)
      l tree lf c 0 (htW l - 1 - ds.getD c 0) (startOf cs lf c) es hR hl hc (by omega)
      (P4.keep hl (r5 _ (by decide)) m5 (by simp only [List.forall_mem_singleton]; omega))
      ⟨(r5 _ (by decide)).trans V4.1, (r5 _ (by decide)).trans V4.2.1, (r5 _ (by decide)).trans V4.2.2⟩ ((r5 _ (by decide)).trans v4) x14 x15 x16 x17
    have h0b : c0.blocks = 0 := Nat.le_zero.mp hc0.2
    have hMid1 : HybRun s5 (oneChainM l tree lf cs ds es c)
        ((25 * (1 + 0) + 59 + r + a * (htW l - 1 - ds.getD c 0)) + (25 * 10 + ((25 * (1 + 0) + 59 + r + a * ds.getD c 0) + 25 * 1)))
        (fun t y cr => t.pc = SG_PC_ht_leaf + 0x118#64 ∧ NodeRegs t .x10 .x11 .x12 y.1 ∧ RegsPreserved callerClob s t ∧
          MemEqOutside [(0x1000, 0x1060), (0x3600, 0x38d0), slotR sv c, (F - 32, F), (F + 104, F + 128)] s t ∧
          (sv ≠ 0 → NodeAt t (BitVec.ofNat 64 (sv + 32 * c)) y.2) ∧
          (foldA l ≤ c → PairBlk t l tree es) ∧ Cost (c0.add cr) (2927 + 2 * r + b * (htW l - 1)) (htW l - 1)) := by
      refine HybRun.bind_flat (m₂ := 25 * 10 + ((25 * (1 + 0) + 59 + r + a * ds.getD c 0) + 25 * 1)) run ?_
      rintro s6 mid k1 ⟨q1, q2, q3, q4, qP, q5⟩ _
      have R6 : RegsPreserved callerClob s s6 := R5.trans q3 (fun _ h => h) (fun _ h => h)
      obtain ⟨s7, a7, p7, r7, m7, z13, z14, z15, z16, z17, g0, g1, g2⟩ := lfD_spec s6 (by rw [q1, BitVec.add_assoc]; rfl) (h.keep R6) hc' hF8 (by omega)
        hFhi hsv8 (by omega)
      have M6 : ∀ n, F ≤ n → n < 2 ^ 64 → s6.getMem (BitVec.ofNat 64 n) = s5.getMem (BitVec.ofNat 64 n) := fun n h1 h2 =>
        q4 _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; natw; omega)
      rw [M6 _ (by omega) (by omega)] at z13 z15 z16
      have P6 : FoldPre s6 l tree c es := fun hc' => by
        obtain ⟨o1, o2⟩ := P4 hc'
        refine ⟨o1, ?_⟩
        split_ifs at o2 ⊢
        · exact endsKeep hl (endsKeep hl o2 (r5 _ (by decide)) m5 (by simp only [List.forall_mem_singleton]; omega)) (q3 _ (by decide)) q4 (by simp)
        · exact qP hc'
      have P7 : FoldPre s7 l tree c es := P6.keep hl (r7 _ (by decide)) m7 (by simp only [List.forall_mem_singleton]; omega)
      have run2 := chainCall (off := 0xfc#64) s7 (directEntry sg_leaf_c2 (htLeaf_cold_all 63 (by decide)) s7 p7 0)
        l tree lf c (htW l - 1 - ds.getD c 0) (ds.getD c 0) mid es hR hl hc (by omega) P7
        ⟨(r7 _ (by decide)).trans q2.1, (r7 _ (by decide)).trans q2.2.1, (r7 _ (by decide)).trans q2.2.2⟩ (z13.trans (y13.trans v4)) z14
        (z15.trans yr) (z16.trans yd) z17
      have hMid2 : HybRun s7 (runM l tree lf c es (htW l - 1 - ds.getD c 0) (ds.getD c 0) mid >>= fun fin => pure (fin, mid))
          ((25 * (1 + 0) + 59 + r + a * ds.getD c 0) + 25 * 1)
          (fun t y cr => t.pc = SG_PC_ht_leaf + 0x118#64 ∧ NodeRegs t .x10 .x11 .x12 y.1 ∧ RegsPreserved callerClob s t ∧
            MemEqOutside [(0x1000, 0x1060), (0x3600, 0x38d0), slotR sv c, (F - 32, F), (F + 104, F + 128)] s t ∧
            (sv ≠ 0 → NodeAt t (BitVec.ofNat 64 (sv + 32 * c)) y.2) ∧
            (foldA l ≤ c → PairBlk t l tree es) ∧ Cost (c0.add (k1.add cr)) (2657 + 2 * r + b * (htW l - 1)) (htW l - 1)) := by
        refine HybRun.bind_flat (m₂ := 25 * 1) run2 ?_
        rintro s8 fin k2 ⟨e1, e2, e3, e4, eP, e5⟩ _
        obtain ⟨s9, a9, p9, r9, m9⟩ := lfE_spec s8 (by rw [e1, BitVec.add_assoc]; rfl)
        refine (HybRun.of_cold_steps_val27 a9 (fin, mid)).conseq le_rfl ?_
        rintro t y k ⟨rfl, rfl, _, hke, hbe, _⟩ _
        have hN : NodeAt s7 (BitVec.ofNat 64 (sv + 32 * c)) mid := ⟨g0.trans q2.1, g1.trans q2.2.1, g2.trans q2.2.2⟩
        have hN8 := hN.of_memEqOutside (t := t) (fun a ha => (m9 a).trans (e4 a ha)) (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; natw; omega)
          (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; natw; omega) (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; natw; omega)
        refine ⟨p9, ⟨(r9 _ (by decide)).trans e2.1, (r9 _ (by decide)).trans e2.2.1, (r9 _ (by decide)).trans e2.2.2⟩,
          ((R6.trans r7 (fun _ h => h) (by decide)).trans e3 (fun _ h => h) (fun _ h => h)).trans r9 (fun _ h => h) (by decide), fun a ha => ?_, fun _ => hN8,
          fun h => pairKeep (rs := []) hl (eP h) (fun a _ => m9 a) (by simp), ?_⟩
        · simp only [slotR, h0, if_false] at ha
          have g1 := ha (0x1000, 0x1060) (by simp)
          have g2 := ha (0x3600, 0x38d0) (by simp)
          have g3 := ha (sv + 32 * c, sv + 32 * c + 32) (by simp)
          have g4 := ha (F - 32, F) (by simp)
          have g5 := ha (F + 104, F + 128) (by simp)
          rw [m9, e4 a (out2 g1 g2), m7 a (out1 g3), q4 a (out2 g1 g2), m5 a (out1 g5), M4 a (out1 g4)]
        · have h0c := hc0.1; have h1c := q5.1; have h1b := q5.2; have h2c := e5.1; have h2b := e5.2
          have hsp := split b _ (by omega : ds.getD c 0 ≤ htW l - 1)
          refine ⟨?_, ?_⟩
          · simp only [ExecCost.add, hbe, h0b, Nat.add_zero, Nat.zero_add, Nat.mul_zero] at h0c ⊢
            have : ORACLE_QUERY_RISCV_CYCLES * (k1.blocks + k2.blocks) =
                ORACLE_QUERY_RISCV_CYCLES * k1.blocks + ORACLE_QUERY_RISCV_CYCLES * k2.blocks := by ring
            omega
          · simp only [ExecCost.add, hbe, h0b, Nat.add_zero, Nat.zero_add]; omega
      refine hybPre a7 hMid2 fun t y cd cr _ hcd hbd _ ⟨q1, q2, q3, q4, q5, q6, q7⟩ => ⟨q1, q2, q3, q4, q5, q6, ?_⟩
      have h7c := q7.1; have h7b := q7.2
      exact ⟨by simp only [ExecCost.add, hbd, Nat.zero_add] at h7c ⊢; omega, by simp only [ExecCost.add, hbd, Nat.zero_add] at h7b ⊢; omega⟩
    refine hybPre a5 hMid1 fun t y cc cr _ hcc hbc _ ⟨q1, q2, q3, q4, q5, q6, q7⟩ => ⟨q1, q2, q3, q4, q5, q6, ?_⟩
    have h7c := q7.1; have h7b := q7.2
    exact ⟨by simp only [ExecCost.add, hbc, Nat.zero_add] at h7c ⊢; omega, by simp only [ExecCost.add, hbc, Nat.zero_add] at h7b ⊢; omega⟩

end ShrincsGolfCandidate.S2769.Machine.TreeT

end E1TreeLeafChain

section E1TreeLeafRun

/-! # Lane T1: the chain loop of `ht_leaf` and the leaf hash (hybrid VM) -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.S2769.Scheme.Fold (wireFoldLeaf)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000

theorem getD_snoc {α : Type} (xs : List α) (a d : α) (j : Nat) (hj : j < xs.length + 1) :
    (xs ++ [a]).getD j d = if j < xs.length then xs.getD j d else a := by
  split_ifs with h
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · obtain rfl : j = xs.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl

/-- Where the opened values go. -/
def saveR (sv L : Nat) : Nat × Nat := if sv = 0 then (0, 0) else (sv, sv + 32 * L)

/-- Before chain `i`: `s` is the state at the entry of `ht_leaf`, `xs` the chains that are done. -/
structure LeafInv (F l tree lf sv : Nat) (cb : Word) (s : MachineState) (i : Nat) (xs : List (Node × Node)) (t : MachineState) : Prop where
  pc : t.pc = SG_PC_ht_leaf + if i < htL l then 0x68#64 else 0x140#64
  regs : LeafRegs t F l tree lf sv cb i
  len : xs.length = i
  hi : t.getReg .x24 = BitVec.ofNat 64 (hiMaskOf (xs.map Prod.fst))
  keep : RegsPreserved leafAll s t
  mem : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), saveR sv (htL l), (F - 32, F + 128)] s t
  saved : Saved leafSave F s t
  ends : ∀ j < i, t.getMem (BitVec.ofNat 64 (0x1610 + 16 * j)) = nodeLo0 (xs.getD j 0).1 ∧ t.getMem (BitVec.ofNat 64 (0x1618 + 16 * j)) = nodeLo1 (xs.getD j 0).1
  zero : ∀ n, 0x1610 + 16 * i ≤ n → n < 0x1780 → n % 8 = 0 → t.getMem (BitVec.ofNat 64 n) = 0#64
  opened : sv ≠ 0 → ∀ j < i, NodeAt t (BitVec.ofNat 64 (sv + 32 * j)) (xs.getD j 0).2
  pair : foldA l < i → PairBlk t l tree ((xs.map Prod.fst).take (foldA l))

/-- What chain `i` needs. -/
theorem LeafInv.pre {F l tree lf sv : Nat} {cb : Word} {s : MachineState} {i : Nat} {xs : List (Node × Node)} {t : MachineState} (hl : l < 4)
    (I : LeafInv F l tree lf sv cb s i xs t) : FoldPre t l tree i ((xs.map Prod.fst).take (foldA l)) := fun hi => by
  obtain ⟨hL1, hL2, -, -, hA, hM⟩ := htL_bd hl
  have hlen := I.len
  refine ⟨by rw [List.length_take, List.length_map]; omega, ?_⟩
  split_ifs with h
  · have e : (xs.map Prod.fst).take (foldA l) = xs.map Prod.fst := List.take_of_length_le (by rw [List.length_map]; omega)
    rw [e]
    refine ⟨fun j hj => ?_, I.hi⟩
    by_cases h1 : j < i
    · have g : (xs.map Prod.fst).getD j 0 = (xs.getD j 0).1 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega)]; rfl
      rw [g]; exact I.ends j h1
    · rw [List.getD_eq_default _ _ (by rw [List.length_map]; omega), show nodeLo0 0 = 0#64 from rfl, show nodeLo1 0 = 0#64 from rfl]
      have : htL l % 21 ≤ 1 := by omega
      exact ⟨I.zero _ (by omega) (by omega) (by omega), I.zero _ (by omega) (by omega) (by omega)⟩
  · exact I.pair (by omega)

theorem leafLoop_step {F l tree lf sv : Nat} {cb : Word} (route : FullRoute l) (cs ds : List Nat) (s : MachineState)
    (hl : l < 4) (hlf : lf < 4096) (hF8 : F % 8 = 0) (hFlo : VM_HI + 32 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES) (hsv8 : sv % 8 = 0) (hsv : sv + 704 ≤ 0x3600)
    (hcb : CBuf cb) (hcs : CoefAt s cb cs) (hds : ∀ c, ds.getD c 0 < htW l) (hw : sv ≠ 0 → 0x2000 ≤ sv ∧ WDigs s ds (htL l))
    (i : Nat) (xs : List (Node × Node)) (t : MachineState) (hi : i < htL l) (I : LeafInv F l tree lf sv cb s i xs t) (es : List Node)
    (hes : foldA l ≤ i → es = (xs.map Prod.fst).take (foldA l)) {r a b : Nat} (hR : Rt l i r a b) :
    HybRun t (oneChainM l tree lf cs ds es i) (ocS sv r + 250 + a * (htW l - 1)) (fun u y c => LeafInv F l tree lf sv cb s (i + 1) (xs ++ [y]) u ∧
      Cost c (ocC sv r + 270 + b * (htW l - 1)) (htW l - 1)) := by
  obtain ⟨hL1, hL2, hW1, hW2, _⟩ := htL_bd hl
  have pre : FoldPre t l tree i es := fun h => by rw [hes h]; exact I.pre hl h
  have hFhi' := hFhi; unfold MEMORY_BYTES at hFhi'
  have hFlo' := hFlo; unfold VM_HI at hFlo'
  have hb : cb.toNat = 0x5c00 ∨ cb.toNat = 0x6000 ∨ cb.toNat = 0x6400 := by rcases hcb with rfl | rfl | rfl <;> decide
  have sR : sv = 0 ∧ saveR sv (htL l) = (0, 0) ∧ slotR sv i = (0, 0) ∨
      0x2000 ≤ sv ∧ saveR sv (htL l) = (sv, sv + 32 * htL l) ∧ slotR sv i = (sv + 32 * i, sv + 32 * i + 32) := by
    by_cases h0 : sv = 0
    · left; simp [saveR, slotR, h0]
    · right; simp [saveR, slotR, h0, (hw h0).1]
  have run := oneChain_spec route cs ds es hR t (by rw [I.pc, if_pos hi]) I.regs hl hlf hi hF8 hFlo hFhi hsv8 hsv hcb
    (coef_keep I.mem hcs hcb (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
                                 rcases sR with ⟨_, e, _⟩ | ⟨_, e, _⟩ <;> rw [e] <;> omega)) (hds i)
    (fun h0 => ⟨(hw h0).1, wdigs_keep I.mem (hw h0).2 hL2 (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      rcases sR with ⟨_, e, _⟩ | ⟨_, e, _⟩ <;> rw [e] <;> omega)⟩) pre
  refine (HybRun.then_steps_var27 (M := 10) run ?_).conseq (by omega) (fun _ _ _ h _ => h)
  rintro u y c ⟨p1, n1, r1, m1, o1, oP, c1⟩ _
  obtain ⟨v, st, p2, r2, m2, x27, x24, g0, g1⟩ := lfH_spec u p1 (I.regs.keep r1) hi hL2
  refine ⟨10, 10, v, le_rfl, st, fun hk hc_h _ hcy_h => ⟨?_, ?_⟩⟩
  · have R := I.regs.keep r1
    have k : ∀ r, r ∉ [Reg.x5, .x6, .x24, .x27] → v.getReg r = u.getReg r := r2
    have M : ∀ a : Word, (a.toNat < 0x1000 ∨ 0x1060 ≤ a.toNat) → (a.toNat < 0x3600 ∨ 0x38d0 ≤ a.toNat) → (a.toNat < 0x1610 + 16 * i ∨ 0x1620 + 16 * i ≤ a.toNat) → (a.toNat < F - 32 ∨ F ≤ a.toNat) →
        (a.toNat < F + 104 ∨ F + 128 ≤ a.toNat) → (sv = 0 ∨ a.toNat < sv + 32 * i ∨ sv + 32 * i + 32 ≤ a.toNat) → v.getMem a = t.getMem a := by
      intro a h1 h6 h2 h3 h4 h5
      rw [m2 a (by simp only [List.forall_mem_singleton]; exact h2), m1 a]
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      rcases sR with ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> rw [e] <;> omega
    have hlen := I.len
    refine ⟨p2, ⟨(k _ (by decide)).trans R.r2, (k _ (by decide)).trans R.r8, (k _ (by decide)).trans R.r9, (k _ (by decide)).trans R.r18,
      (k _ (by decide)).trans R.r19, (k _ (by decide)).trans R.r20, (k _ (by decide)).trans R.r21, (k _ (by decide)).trans R.r22, x27⟩,
      by simp [hlen], ?_, (I.keep.trans r1 (fun _ h => h) (by decide)).trans r2 (fun _ h => h) (by decide), fun a ha => ?_, fun p hp => ?_, fun j hj => ?_,
      fun n h1 h2 h3 => ?_, fun h0 j hj => ?_, fun h => ?_⟩
    · rw [x24, r1 .x24 (by decide), I.hi, n1.2.2, List.map_append, List.map_singleton, ← hiMaskOf_or_append _ _ (by rw [List.length_map]; omega),
        List.length_map, hlen]
    · have ha' := ha
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha'
      rw [M a (by omega) (by omega) (by omega) (by omega) (by omega) (by rcases sR with ⟨_, e, _⟩ | ⟨_, e, _⟩ <;> rw [e] at ha' <;> omega), I.mem a ha]
    · have h104 : p.2 ≤ 96 := by revert p; decide
      rw [M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega), I.saved p hp]
    · rw [getD_snoc _ _ _ _ (by omega), hlen]
      split_ifs with h
      · rw [M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega),
          M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega)]
        exact I.ends j h
      · obtain rfl : j = i := by omega
        exact ⟨g0.trans n1.1, g1.trans n1.2.1⟩
    · rw [M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega)]
      exact I.zero n (by omega) h2 h3
    · have hlo := (hw h0).1
      rw [getD_snoc _ _ _ _ (by omega), hlen]
      split_ifs with h
      · obtain ⟨o0, o8, o16⟩ := I.opened h0 j h
        refine ⟨?_, ?_, ?_⟩ <;> rw [M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega)] <;> assumption
      · obtain rfl : j = i := by omega
        exact (o1 h0).of_memEqOutside m2 (by simp only [List.forall_mem_singleton]; natw; omega) (by simp only [List.forall_mem_singleton]; natw; omega)
          (by simp only [List.forall_mem_singleton]; natw; omega)
    · have e : (((xs ++ [y]).map Prod.fst).take (foldA l)) = es := by
        rw [hes (by omega), List.map_append, List.take_append_of_le_length (by rw [List.length_map]; omega)]
      rw [e]
      exact pairKeep hl (oP (by omega)) m2 (by simp only [List.forall_mem_singleton]; omega)
  · have h1c := c1.1; have h1b := c1.2
    exact ⟨by simp only [ExecCost.add, Nat.add_zero]; omega, by simp only [ExecCost.add, Nat.add_zero]; omega⟩

/-- Leaf hash and exit, after all chains (hybrid VM: ≤ 1500 steps, ≤ 1600 non-oracle cycles). -/
theorem leafTail_spec {F l tree lf sv : Nat} {cb : Word} (s : MachineState)
    (hl : l < 4) (hlf : lf < 4096) (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES) (hsv : sv + 704 ≤ 0x3600)
    (hw : sv ≠ 0 → 0x2000 ≤ sv) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 128)) (xs : List (Node × Node)) (t : MachineState)
    (I : LeafInv F l tree lf sv cb s (htL l) xs t) :
    HybRun t (hQuery (wireFoldLeaf l tree lf ((xs.drop (foldA l)).map Prod.fst)) >>= Scheme.Fold.leafFinM l tree lf) 1500 (fun u nd c =>
      u.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s u ∧
      MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), saveR sv (htL l), (F - 32, F + 128)] s u ∧ NodeRegs u .x10 .x11 .x12 nd ∧
      InLeaf l nd ∧ (sv ≠ 0 → ∀ j < htL l, NodeAt u (BitVec.ofNat 64 (sv + 32 * j)) (xs.getD j 0).2) ∧ Cost c 1600 (1 + dblN l)) := by
  obtain ⟨hL1, hL2, hW1, hW2, hA, _⟩ := htL_bd hl
  have hFhi' := hFhi; unfold MEMORY_BYTES at hFhi'
  have hFlo' := hFlo; unfold VM_HI at hFlo'
  have hlen := I.len
  have hld : ((xs.drop (foldA l)).map Prod.fst).length = 3 := by rw [List.length_map, List.length_drop]; omega
  have hhm : hiMaskOf ((xs.drop (foldA l)).map Prod.fst) < 2 ^ 24 := lt_of_lt_of_le (hiMaskOf_lt_pow _) (Nat.pow_le_pow_right (by decide) (by omega))
  have h24 : t.getReg .x24 >>> (htL l - 3) = BitVec.ofNat 64 (hiMaskOf ((xs.drop (foldA l)).map Prod.fst)) := by
    have e := hiMaskOf_append ((xs.take (foldA l)).map Prod.fst) ((xs.drop (foldA l)).map Prod.fst)
    have hlt := hiMaskOf_lt_pow ((xs.take (foldA l)).map Prod.fst)
    have hall := hiMaskOf_lt_pow (xs.map Prod.fst)
    rw [← List.map_append, List.take_append_drop] at e
    rw [List.length_map, List.length_take, Nat.min_eq_left (by omega)] at e hlt
    rw [List.length_map] at hall
    have h64 : hiMaskOf (xs.map Prod.fst) < 2 ^ 64 := hall.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [I.hi, show htL l - 3 = foldA l by omega]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt (hhm.trans (by decide)), Nat.shiftRight_eq_div_pow, e,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, Nat.zero_add]
  obtain ⟨t1, a1, p1, r1, m1, x5, x10, x11, x12, g0, g8⟩ := lfQ_spec t (by rw [I.pc, if_neg (by omega)]) I.regs hl hlf _ hhm h24
  have hf : fetch signImage t1 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at sg_leaf_s6 13 0x00000073#32 rfl t1 (by rw [p1, BitVec.add_assoc]; rfl), decode_ecall]
  have hv : hashArgumentsValid t1 = true := by
    rcases layer_cases hl with rfl | rfl | rfl | rfl <;> exact hashArgumentsValid_of t1 _ ADDR_HOUT 1 x10 x11 x12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hsf : SafeHash t1 := by
    refine ⟨Or.inl ?_, Or.inl ?_⟩
    · rw [x10, x11, bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; simp only [BitVec.toNat_ofNat]; omega
    · rw [x12]; unfold ADDR_HOUT VM_LO; decide
  have hcold : ColdPC t1.pc := by rw [p1]; exact htLeaf_cold_all 95 (by decide)
  have hq : hashInput t1 = wireFoldLeaf l tree lf ((xs.drop (foldA l)).map Prod.fst) := by
    unfold wireFoldLeaf wireCircuit
    apply hashInput_eq_mkQuery t1 (BitVec.ofNat 64 (0x15d0 + 16 * htL l)) 1 (by decide) _ x10 x11 (by natw; omega) (by natw; omega)
    intro j hj
    rw [← BitVec.ofNat_add]
    by_cases hj0 : j = 0
    · subst hj0; exact g0
    by_cases hj1 : j = 1
    · subst hj1
      rw [show 0x15d0 + 16 * htL l + 8 * 1 = 0x15d8 + 16 * htL l by omega]; exact g8
    simp only [hj0, hj1, if_false]
    rw [m1 _ (by simp only [List.forall_mem_singleton]; natw; omega)]
    unfold nodesPayloadWord
    have hge : ((xs.drop (foldA l)).map Prod.fst)[(j - 2) / 2]? = some (xs.getD (foldA l + (j - 2) / 2) 0).1 := by
      rw [List.getElem?_map, List.getElem?_drop, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [hge]
    dsimp only
    have e := I.ends (foldA l + (j - 2) / 2) (by omega)
    split_ifs with hp
    · rw [show 0x15d0 + 16 * htL l + 8 * j = 0x1610 + 16 * (foldA l + (j - 2) / 2) by omega]; exact e.1
    · rw [show 0x15d0 + 16 * htL l + 8 * j = 0x1618 + 16 * (foldA l + (j - 2) / 2) by omega]; exact e.2
  have hBody : HybRun t1 (hQuery (wireFoldLeaf l tree lf ((xs.drop (foldA l)).map Prod.fst)) >>= Scheme.Fold.leafFinM l tree lf)
      (26 + (25 * 1 + (560 + 25 * 12)))
      (fun u nd c => u.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s u ∧
        MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), saveR sv (htL l), (F - 32, F + 128)] s u ∧ NodeRegs u .x10 .x11 .x12 nd ∧
        InLeaf l nd ∧ (sv ≠ 0 → ∀ j < htL l, NodeAt u (BitVec.ofNat 64 (sv + 32 * j)) (xs.getD j 0).2) ∧ Cost c 1006 (1 + dblN l)) := by
    refine HybRun.bind_flat (HybRun.of_hash hf x5 hv hsf hcold hq) fun w ans c1 ⟨hw1, _, hcy1, hbl1, _⟩ _ => ?_
    subst hw1
    have hwo := writeHash_getMem_words t1 ans
    rw [x12] at hwo
    have m2 : MemEqOutside [(0x1040, 0x1060)] t1 (writeHash t1 ans) := fun a ha => by
      simp only [List.forall_mem_singleton] at ha
      apply writeHash_getMem_ne <;> rw [x12] <;> rintro rfl <;> revert ha <;> decide
    obtain ⟨t3, a3, p3, ra3, r3, m3⟩ := cold_call_step sg_leaf_c4 (htLeaf_cold_all 96 (by decide)) (writeHash t1 ans) (by rw [writeHash_pc, p1, BitVec.add_assoc]; rfl)
    have R3 : RegsPreserved (.x24 :: callerClob) t t3 :=
      (r1.trans (writeHash_regsPreserved [] t1 ans) (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide)
    have hAt : HoutAt t3 ans := fun i hi => by
      rw [m3]
      interval_cases i
      · simpa using hwo.1
      · exact hwo.2.1
      · exact hwo.2.2.1
      · exact hwo.2.2.2
    have q10 : t3.getReg .x10 = BitVec.ofNat 64 (0x15d0 + 16 * htL l) := (r3 .x10 (by decide)).trans ((writeHash_getReg _ _ _).trans x10)
    have D := dbl_hyb t3 p3 hl hlf ((R3 _ (by decide)).trans I.regs.r8) ((R3 _ (by decide)).trans I.regs.r9) ((R3 _ (by decide)).trans I.regs.r18) q10
      ((r3 .x5 (by decide)).trans ((writeHash_getReg _ _ _).trans x5))
      ((r3 .x11 (by decide)).trans ((writeHash_getReg _ _ _).trans x11))
      ((r3 .x12 (by decide)).trans ((writeHash_getReg _ _ _).trans x12))
      (by omega) (by omega) (by omega) hAt
    have hD2 : HybRun t3 (Scheme.Fold.leafFinM l tree lf ans) (560 + 25 * 12)
        (fun u nd c' => u.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s u ∧
          MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), saveR sv (htL l), (F - 32, F + 128)] s u ∧ NodeRegs u .x10 .x11 .x12 nd ∧
          InLeaf l nd ∧ (sv ≠ 0 → ∀ j < htL l, NodeAt u (BitVec.ofNat 64 (sv + 32 * j)) (xs.getD j 0).2) ∧ Cost c' 929 (dblN l)) := by
      refine HybRun.then_steps_var27 (M := 12) D ?_
      rintro t4 nd c4 ⟨p4, v4, i4, r4, m4, k4⟩ _
      have R4 : RegsPreserved (.x24 :: callerClob) t t4 := R3.trans r4 (fun _ h => h) (by decide)
      have M4 : MemEqOutside [(0x1000, 0x1060), (0x15d0 + 16 * htL l, 0x15d0 + 16 * htL l + 64)] t t4 := fun a ha => by
        have h1 := ha _ List.mem_cons_self
        have h2 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
        simp only at h1 h2
        rw [m4 a ha, m3, m2 a (by simp only [List.forall_mem_singleton]; omega), m1 a (by simp only [List.forall_mem_singleton]; omega)]
      have sv4 : Saved leafSave F s t4 := I.saved.keep M4 (by decide) (by omega)
        (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega) (by decide)
      obtain ⟨t5, a5, p5, r5, m5, v5, s5⟩ := lfX_spec t4 (by rw [p4, ra3]; decide) ((R4 _ (by decide)).trans I.regs.r2) hF8 hFlo hFhi
      have S5 : ∀ p ∈ leafSave, t5.getReg p.1 = s.getReg p.1 := fun p hp => (s5 p hp).trans (sv4 p hp)
      refine ⟨12, 12, t5, le_rfl, a5, fun hk hc_x _ hcy_x => ⟨?_, ?_, fun a ha => ?_, ⟨?_, ?_, ?_⟩, i4, fun h0 j hj => ?_, ?_⟩⟩
      · rw [p5, S5 (.x1, 0) (by decide)]
      · have sub1 : ∀ r ∈ Reg.x2 :: leafSave.map Prod.fst, r ∈ leafAll := by decide
        have sub2 : ∀ r ∈ leafAll, r ∈ callerClob ∨ r = .x2 ∨ r ∈ leafSave.map Prod.fst := by decide
        have R5 : ∀ r, r ∉ leafAll → t5.getReg r = s.getReg r := fun r hr =>
          ((r5 r (fun h => hr (sub1 r h))).trans (R4 r (fun h => hr ((by decide : ∀ r ∈ Reg.x24 :: callerClob, r ∈ leafAll) r h)))).trans (I.keep r hr)
        intro r hr
        by_cases h2 : r = .x2
        · subst h2; exact v5.trans hsp.symm
        by_cases h3 : r ∈ leafSave.map Prod.fst
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h3
          exact S5 p hp
        · refine R5 r fun h => ?_
          rcases sub2 r h with h | h | h
          exacts [hr h, h2 h, h3 h]
      · have ha' := ha
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha'
        rw [m5, M4 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega), I.mem a ha]
      · exact (r5 _ (by decide)).trans v4.1
      · exact (r5 _ (by decide)).trans v4.2.1
      · exact (r5 _ (by decide)).trans v4.2.2
      · have := hw h0
        refine (I.opened h0 j hj).of_memEqOutside (fun a ha => (m5 a).trans (M4 a ha)) ?_ ?_ ?_ <;>
          simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] <;> natw <;> omega
      · have h4c := k4.1; have h4b := k4.2
        exact ⟨by simp only [ExecCost.add, Nat.add_zero]; omega, by simp only [ExecCost.add, Nat.add_zero]; omega⟩
    refine hybPre a3 hD2 fun u nd c0 c' _ hcy0 hbl0 _ ⟨q1, q2, q3, q4, q5, q6, q7⟩ => ?_
    have h1b : (wireFoldLeaf l tree lf ((xs.drop (foldA l)).map Prod.fst)).blocks = 1 := mkQuery_blocks _ le_rfl _
    have h7c := q7.1; have h7b := q7.2
    refine ⟨q1, q2, q3, q4, q5, q6, ?_⟩
    exact ⟨by simp only [ExecCost.add, hbl1, h1b, hbl0, Nat.zero_add, Nat.mul_add, Nat.mul_one] at hcy1 ⊢; omega,
           by simp only [ExecCost.add, hbl1, h1b, hbl0, Nat.zero_add]; omega⟩
  refine (hybPre a1 hBody fun u nd c0 c' _ hcy0 hbl0 _ ⟨q1, q2, q3, q4, q5, q6, q7⟩ => ?_).conseq (by decide) (fun _ _ _ h _ => h)
  have h7c := q7.1; have h7b := q7.2
  exact ⟨q1, q2, q3, q4, q5, q6, ⟨by simp only [ExecCost.add, hbl0, Nat.zero_add]; omega, by simp only [ExecCost.add, hbl0, Nat.zero_add]; omega⟩⟩

end ShrincsGolfCandidate.S2769.Machine.TreeT

end E1TreeLeafRun

section E1TreeLeaf

/-! # Lane T1: `ht_leaf` in the hybrid sign VM -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.S2769.Scheme.Fold (wireFoldLeaf foldChainM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000

/-- `ht_leaf` in the hybrid sign VM: all chains of one leaf and the leaf hash.
    With `sv = 0`: `≤ 87300` steps, `≤ 103900` non-oracle cycles;
    with `sv ≠ 0`: `≤ 105800` steps, `≤ 123100` non-oracle cycles. -/
theorem htLeaf_hyb (s : MachineState) (hpc : s.pc = SG_PC_ht_leaf)
    (l tree lf : Nat) (cs ds : List Nat) (cb : Word) (sv : Nat) (hl : l < 4) (route : TreeT.FullRoute l) (hlf : lf < htN l) (hcb : CBuf cb)
    (hcs : CoefAt s cb cs) (hds : ∀ c, ds.getD c 0 < htW l) (hsv : sv = 0 ∨ sv = slotA (1 + htChainOff l) ∧ WDigs s ds (htL l))
    (hsp : StackOK s 160) (hvm_sp : VM_HI + 160 ≤ (s.getReg .x2).toNat)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 lf) (ha3 : s.getReg .x13 = BitVec.ofNat 64 sv) (ha4 : s.getReg .x14 = BitVec.ofNat 64 (htL l))
    (ha5 : s.getReg .x15 = BitVec.ofNat 64 (htW l - 1)) (ha6 : s.getReg .x16 = cb) :
    HybRun s (htLeafM l tree lf cs ds) (if sv = 0 then 87300 else 105800) (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), if sv = 0 then (0, 0) else (sv, sv + 32 * htL l), stk s 160] ∧
      NodeRegs t .x10 .x11 .x12 r.1 ∧ InLeaf l r.1 ∧ (sv ≠ 0 → ∀ c < htL l, NodeAt t (BitVec.ofNat 64 (sv + 32 * c)) (r.2.getD c 0)) ∧
      Cost c (if sv = 0 then 103900 else 123100) (htL l * (htW l - 1) + 1 + dblN l)) := by
  obtain ⟨hL1, hL2, hW1, hW2, hA, -⟩ := TreeT.htL_bd hl
  obtain ⟨sp8, splo, sphi⟩ := hsp
  have hN := TreeT.htN_bd hl
  have hso : htChainOff l + htL l ≤ 132 := by rcases TreeT.layer_cases hl with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 128 := ⟨(s.getReg .x2).toNat - 128, by omega⟩
  have hx2 : s.getReg .x2 = BitVec.ofNat 64 (F + 128) := by rw [← hF, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hmb : MEMORY_BYTES = 16777216 := rfl
  rw [hF] at sp8 splo sphi hvm_sp
  have hsv8 : sv % 8 = 0 := by rcases hsv with rfl | ⟨rfl, _⟩ <;> (try simp only [slotA]) <;> omega
  have hsvh : sv + 704 ≤ 0x3600 := by rcases hsv with rfl | ⟨rfl, _⟩ <;> (try simp only [slotA]) <;> omega
  have hw : sv ≠ 0 → 0x2000 ≤ sv ∧ WDigs s ds (htL l) := by
    rcases hsv with rfl | ⟨rfl, h⟩
    · exact fun h => absurd rfl h
    · exact fun _ => ⟨by simp only [slotA]; omega, h⟩
  obtain ⟨t, a1, p1, r1, m1, R1, x24, S1, z1⟩ := TreeT.lfP_spec s hpc hx2 (by omega) (by omega) sphi ha0 ha1 ha2 ha3 ha4 ha5 ha6
  have I0 : TreeT.LeafInv F l tree lf sv cb s 0 [] t := by
    refine ⟨by rw [p1, if_pos (by omega)], R1, rfl, x24, r1, m1.mono fun a ha => ?_, S1, fun _ h => absurd h (by omega), fun n h1 h2 h3 => z1 n (by omega) h2 h3,
      fun _ _ h => absurd h (by omega), fun h => absurd h (by omega)⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha ⊢
    omega
  have step := TreeT.leafLoop_step (F := F) (l := l) (tree := tree) (lf := lf) (sv := sv) (cb := cb) route cs ds s hl (by omega) (by omega) (by omega) sphi hsv8 hsvh hcb hcs hds hw
  let f1 : Nat → OracleComp HashSpec (Node × Node) := fun c => do
    let mid ← htChainM l tree lf c 0 (htW l - 1 - ds.getD c 0) (startOf cs lf c)
    let fin ← htChainM l tree lf c (htW l - 1 - ds.getD c 0) (ds.getD c 0) mid
    pure (fin, mid)
  let f2 : List Node → Nat → OracleComp HashSpec (Node × Node) := fun es c => do
    let mid ← foldChainM l tree lf c es 0 (htW l - 1 - ds.getD c 0) (startOf cs lf c)
    let fin ← foldChainM l tree lf c es (htW l - 1 - ds.getD c 0) (ds.getD c 0) mid
    pure (fin, mid)
  have e1 : ∀ c < foldA l, f1 c = TreeT.oneChainM l tree lf cs ds [] c := fun c hc => by simp only [f1, TreeT.oneChainM, TreeT.runM, if_pos hc]
  have e2 : ∀ es c, foldA l ≤ c → f2 es c = TreeT.oneChainM l tree lf cs ds es c := fun es c hc => by simp only [f2, TreeT.oneChainM, TreeT.runM, if_neg (Nat.not_lt.2 hc)]
  have loop1 := TreeT.hyb_seqM_run (f := f1) (I := TreeT.LeafInv F l tree lf sv cb s) (n := foldA l) (m := TreeT.ocS sv 149 + 250 + 21 * (htW l - 1))
    (K := TreeT.ocC sv 149 + 270 + 23 * (htW l - 1)) (B := htW l - 1)
    (fun i xs t hi I => by rw [e1 i hi]; exact step i xs t (by omega) I [] (fun h => absurd h (by omega)) (Or.inl ⟨hi, rfl, rfl, rfl⟩)) (foldA l) 0 [] t (by omega) I0
  have e : htLeafM l tree lf cs ds = seqM f1 (foldA l) 0 >>= fun xs => seqM (f2 (xs.map Prod.fst)) 3 (foldA l) >>= fun ys =>
      hQuery (wireFoldLeaf l tree lf (ys.map Prod.fst)) >>= fun ans => Scheme.Fold.leafFinM l tree lf ans >>= fun nd => pure (nd, (xs ++ ys).map Prod.snd) := rfl
  have num : 25 * 167 + (foldA l * (TreeT.ocS sv 149 + 250 + 21 * (htW l - 1)) +
      ((TreeT.ocS sv 4666 + 250 + 26 * (htW l - 1) + 2 * (TreeT.ocS sv 490 + 250 + 26 * (htW l - 1))) + 1500)) ≤ (if sv = 0 then 87300 else 105800) ∧
      27 * 167 + (foldA l * (TreeT.ocC sv 149 + 270 + 23 * (htW l - 1)) +
      ((TreeT.ocC sv 4666 + 270 + 28 * (htW l - 1) + 2 * (TreeT.ocC sv 490 + 270 + 28 * (htW l - 1))) + 1600)) ≤ (if sv = 0 then 103900 else 123100) ∧
      foldA l * (htW l - 1) + (2 + 1) * (htW l - 1) = htL l * (htW l - 1) := by
    by_cases h0 : sv = 0 <;> simp only [TreeT.ocS, TreeT.ocC, h0, ↓reduceIte] <;>
      rcases TreeT.layer_cases hl with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨num1, num2, num3⟩ := num
  rw [e]
  have hLoops : HybRun t (seqM f1 (foldA l) 0 >>= fun xs => seqM (f2 (xs.map Prod.fst)) 3 (foldA l) >>= fun ys =>
      hQuery (wireFoldLeaf l tree lf (ys.map Prod.fst)) >>= fun ans => Scheme.Fold.leafFinM l tree lf ans >>= fun nd => pure (nd, (xs ++ ys).map Prod.snd))
      (foldA l * (TreeT.ocS sv 149 + 250 + 21 * (htW l - 1)) +
        ((TreeT.ocS sv 4666 + 250 + 26 * (htW l - 1) + 2 * (TreeT.ocS sv 490 + 250 + 26 * (htW l - 1))) + 1500))
      (fun v r c' =>
        Ret s v callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), if sv = 0 then (0, 0) else (sv, sv + 32 * htL l), stk s 160] ∧
        NodeRegs v .x10 .x11 .x12 r.1 ∧ InLeaf l r.1 ∧ (sv ≠ 0 → ∀ c < htL l, NodeAt v (BitVec.ofNat 64 (sv + 32 * c)) (r.2.getD c 0)) ∧
        Cost c' (foldA l * (TreeT.ocC sv 149 + 270 + 23 * (htW l - 1)) +
          ((TreeT.ocC sv 4666 + 270 + 28 * (htW l - 1) + 2 * (TreeT.ocC sv 490 + 270 + 28 * (htW l - 1))) + 1600))
          (htL l * (htW l - 1) + 1 + dblN l)) := by
    refine HybRun.bind_flat loop1 fun t1 ws c1 ⟨I1, hc1⟩ _ => ?_
    rw [List.nil_append] at I1
    have hes : (ws.map Prod.fst).take (foldA l) = ws.map Prod.fst := List.take_of_length_le (by rw [List.length_map, I1.len])
    have step2 : ∀ {r a b : Nat} i xs t, i < htL l → TreeT.LeafInv F l tree lf sv cb s i xs t ∧ foldA l ≤ i ∧ (xs.map Prod.fst).take (foldA l) = ws.map Prod.fst → TreeT.Rt l i r a b →
        HybRun t (f2 (ws.map Prod.fst) i) (TreeT.ocS sv r + 250 + a * (htW l - 1)) (fun u y c =>
          (TreeT.LeafInv F l tree lf sv cb s (i + 1) (xs ++ [y]) u ∧ foldA l ≤ i + 1 ∧ ((xs ++ [y]).map Prod.fst).take (foldA l) = ws.map Prod.fst) ∧
          Cost c (TreeT.ocC sv r + 270 + b * (htW l - 1)) (htW l - 1)) := fun i xs t hi ⟨I, h1, h2⟩ hR => by
      rw [e2 _ i h1]
      refine (step i xs t hi I _ (fun _ => h2.symm) hR).conseq le_rfl ?_
      rintro u y c ⟨J, hc⟩ _
      exact ⟨⟨J, by omega, by rw [List.map_append, List.take_append_of_le_length (by rw [List.length_map, I.len]; exact h1), h2]⟩, hc⟩
    have loop2 := TreeT.hyb_seqM_run_first (f := f2 (ws.map Prod.fst)) (n := htL l)
      (I := fun i xs t => foldA l < i ∧ TreeT.LeafInv F l tree lf sv cb s i xs t ∧ foldA l ≤ i ∧ (xs.map Prod.fst).take (foldA l) = ws.map Prod.fst)
      (m := TreeT.ocS sv 490 + 250 + 26 * (htW l - 1)) (K := TreeT.ocC sv 490 + 270 + 28 * (htW l - 1)) (B := htW l - 1)
      (m0 := TreeT.ocS sv 4666 + 250 + 26 * (htW l - 1)) (K0 := TreeT.ocC sv 4666 + 270 + 28 * (htW l - 1))
      (fun i xs t hi ⟨h0, I⟩ => (step2 i xs t hi I (Or.inr (Or.inr ⟨h0, rfl, rfl, rfl⟩))).conseq le_rfl (by rintro u y c ⟨J, hc⟩ _; exact ⟨⟨by omega, J⟩, hc⟩)) 2 (foldA l) ws t1 (by omega)
      ((step2 (foldA l) ws t1 (by omega) ⟨I1, le_rfl, hes⟩ (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))).conseq le_rfl (by rintro u y c ⟨J, hc⟩ _; exact ⟨⟨by omega, J⟩, hc⟩))
    refine HybRun.bind_flat loop2 ?_
    rintro u ys c ⟨⟨-, I, -, -⟩, hc⟩ _
    have hys : (ws ++ ys).drop (foldA l) = ys := by rw [← I1.len, List.drop_left]
    have tail := (TreeT.leafTail_spec s hl (by omega) (by omega) (by omega) sphi hsvh (fun h => (hw h).1) hx2 (ws ++ ys) u I).map
      (fun nd => (nd, (ws ++ ys).map Prod.snd))
    rw [map_eq_bind_pure_comp, bind_assoc, hys] at tail
    refine tail.conseq le_rfl ?_
    rintro v r c2 ⟨nd, ⟨q1, q2, q3, q4, qi, q5, q6⟩, rfl⟩ _
    refine ⟨⟨q1, q2, q3.mono fun a ha => ?_⟩, q4, qi, fun h0 c hc => ?_, ?_⟩
    · simp only [stk, hF, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha ⊢
      refine ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, by have := ha.2.2.2.2; omega⟩
    · have e : ((ws ++ ys).map Prod.snd).getD c 0 = ((ws ++ ys).getD c 0).2 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (ws ++ ys)[c]? <;> rfl
      rw [e]; exact q5 h0 c hc
    · exact TreeT.cost_mono (TreeT.cost_add hc1 (TreeT.cost_add hc q6)) le_rfl (by omega)
  refine (TreeT.hybPre a1 hLoops fun v r c0 c' _ hc0 hbl0 _ ⟨q1, q2, q3, q4, q5⟩ => ?_).conseq num1 (fun _ _ _ h _ => h)
  have h5c := q5.1; have h5b := q5.2
  refine ⟨q1, q2, q3, q4, ?_⟩
  exact ⟨by simp only [ExecCost.add, hbl0, Nat.zero_add]; omega, by simp only [ExecCost.add, hbl0, Nat.zero_add]; omega⟩

end ShrincsGolfCandidate.S2769.Machine

end E1TreeLeaf
