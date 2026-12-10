import ShrincsGolfCandidate.Match.Machine.TreeLeafBlocks
import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldRun

/-! # Lane T1: one chain of `ht_leaf` -/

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

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000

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
    (ho : ∀ r ∈ rs, r.2 ≤ 0x1610 ∨ 0x1710 ≤ r.1) : EndsIn t l es := by
  have hM : 2 * foldM l ≤ 16 := by rcases layer_cases hl with rfl | rfl | rfl | rfl <;> decide
  refine ⟨fun i hi => ?_, hr.trans h.hi⟩
  rw [hm _ fun r hx => by have := ho r hx; natw; omega, hm _ fun r hx => by have := ho r hx; natw; omega]
  exact h.mem i hi

theorem pairKeep {s t : MachineState} {l tree : Nat} {es : List Node} {rs : List (Nat × Nat)} (hl : l < 4) (h : PairBlk s l tree es) (hm : MemEqOutside rs s t)
    (ho : ∀ r ∈ rs, r.2 ≤ 0x1780 ∨ 0x19c0 ≤ r.1) : PairBlk t l tree es := fun p hp => by
  have hM : foldM l ≤ 8 := by rcases layer_cases hl with rfl | rfl | rfl | rfl <;> decide
  have k : ∀ z < 72, t.getMem (BitVec.ofNat 64 (pairA p + z)) = s.getMem (BitVec.ofNat 64 (pairA p + z)) := fun z hz =>
    hm _ fun r hx => by
      have := ho r hx
      have hz' : pairA p + z < 2 ^ 64 ∧ 0x1780 ≤ pairA p + z ∧ pairA p + z < 0x19c0 := by unfold pairA; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hz'.1]; omega
  have k0 := k 0 (by omega)
  rw [Nat.add_zero] at k0
  rw [k0, k 16 (by omega), k 40 (by omega), k 48 (by omega), k 56 (by omega), k 64 (by omega)]
  exact h p hp

theorem FoldPre.keep {s t : MachineState} {l tree c : Nat} {es : List Node} {rs : List (Nat × Nat)} (hl : l < 4) (h : FoldPre s l tree c es) (hr : t.getReg .x24 = s.getReg .x24)
    (hm : MemEqOutside rs s t) (ho : ∀ r ∈ rs, (r.2 ≤ 0x1610 ∨ 0x1710 ≤ r.1) ∧ (r.2 ≤ 0x1780 ∨ 0x19c0 ≤ r.1)) : FoldPre t l tree c es := fun hc => by
  obtain ⟨h1, h2⟩ := h hc
  refine ⟨h1, ?_⟩
  split_ifs at h2 ⊢
  · exact endsKeep hl h2 hr hm fun r hx => (ho r hx).1
  · exact pairKeep hl h2 hm fun r hx => (ho r hx).2

/-- Costs of a call: `r + a n` steps, `r + b n` cycles. -/
def Rt (l c r a b : Nat) : Prop := (c < foldA l ∧ r = 33 ∧ a = 19 ∧ b = 21) ∨ (c = foldA l ∧ r = 185 ∧ a = 23 ∧ b = 25) ∨ (foldA l < c ∧ r = 45 ∧ a = 23 ∧ b = 25)

theorem chainCall {image : Image} {T : TreeEnt} (hT : TreeAt image T) {off : Word} (hcall : CallAt image (T.ht_leaf + off) T.run_fold)
    (s : MachineState) (hgp : GpRun.Gp3Ok GpRun.GP3 s) (hpc : s.pc = T.ht_leaf + off) (l tree lf c start steps : Nat) (nd : Node) (es : List Node) {r a b : Nat} (hR : Rt l c r a b) (hl : l < 4) (hc : c < htL l)
    (hb : start + steps ≤ htW l - 1) (hP : FoldPre s l tree c es)
    (hn : NodeRegs s .x10 .x11 .x12 nd) (h13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0) (h14 : s.getReg .x14 = BitVec.ofNat 64 tree)
    (h15 : s.getReg .x15 = BitVec.ofNat 64 start) (h16 : s.getReg .x16 = BitVec.ofNat 64 steps) (h17 : s.getReg .x17 = 0#64) :
    SimRun image s (runM l tree lf c es start steps nd) (r + a * steps) (fun t res k =>
      t.pc = T.ht_leaf + off + 4#64 ∧ NodeRegs t .x10 .x11 .x12 res ∧ RegsPreserved callerClob s t ∧ MemEqOutside [(0x1000, 0x1060), (0x1780, 0x19c0)] s t ∧
      (foldA l ≤ c → PairBlk t l tree es) ∧ Cost k (r + b * steps) steps) := by
  obtain ⟨-, -, hW1, hW2, -⟩ := htL_bd hl
  obtain ⟨u, hu, upc, ura, ur, um⟩ := call_step hcall s hpc
  have k : ∀ r ≠ Reg.x1, u.getReg r = s.getReg r := fun r hr => ur r (by simpa using hr)
  have A : ChainArgs u l tree lf c start steps nd := ⟨⟨(k _ (by decide)).trans hn.1, (k _ (by decide)).trans hn.2.1, (k _ (by decide)).trans hn.2.2⟩, (k _ (by decide)).trans h13,
    (k _ (by decide)).trans h14, (k _ (by decide)).trans h15, (k _ (by decide)).trans h16, (k _ (by decide)).trans h17⟩
  by_cases h0 : c < foldA l
  · have h := hT.fold.low u l tree lf c start steps nd upc hl h0 (by omega) A ((k _ (by decide)).trans hgp)
    rw [runM, if_pos h0]
    obtain ⟨-, rfl, rfl, rfl⟩ | ⟨z, -⟩ | ⟨z, -⟩ := hR
    · refine (SimRun.steps_then hu h).conseq (by omega) ?_
      rintro t res k' ⟨k1, ⟨h2, ⟨h1, h5, h6⟩, h8⟩, _, rfl⟩ _
      exact ⟨h1.trans ura, h2, ur.trans h5 (by decide) (by decide), fun a ha => (h6 a fun r hx => ha r (by simp_all)).trans (um a), fun h => absurd h (by omega),
        cost_mono (cost_add (cost_steps _ _) h8) (by omega) (by omega)⟩
    all_goals omega
  · have P : FoldPre u l tree c es := hP.keep (rs := []) hl (k _ (by decide)) (fun a _ => um a) (by simp)
    obtain ⟨p1, p2⟩ := P (by omega)
    have h := hT.fold.high u l tree lf c start steps nd es upc hl (by omega) hc hb p1 A ((k _ (by decide)).trans hgp) p2
    rw [runM, if_neg h0]
    have hC : r = 1 + foldC l c ∧ a = 23 ∧ b = 25 := by
      unfold foldC
      rcases hR with ⟨z, -⟩ | ⟨z, rfl, rfl, rfl⟩ | ⟨z, rfl, rfl, rfl⟩
      · omega
      · rw [if_pos z]; exact ⟨rfl, rfl, rfl⟩
      · rw [if_neg (by omega)]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨rfl, rfl, rfl⟩ := hC
    refine (SimRun.steps_then hu h).conseq (by omega) ?_
    rintro t res k' ⟨k1, ⟨h2, h3, ⟨h1, h5, h6⟩, h8⟩, _, rfl⟩ _
    exact ⟨h1.trans ura, h2, ur.trans h5 (by decide) (by decide), fun a ha => (h6 a ha).trans (um a), fun _ => h3,
      cost_mono (cost_add (cost_steps _ _) h8) (by omega) (by omega)⟩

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

theorem oneChain_spec {image : Image} {T : TreeEnt} (hT : TreeAt image T) {F l tree lf sv : Nat} {cb : Word} {c : Nat} (cs ds : List Nat) (es : List Node) {r a b : Nat} (hR : Rt l c r a b)
    (s : MachineState) (hgp : GpRun.Gp3Ok GpRun.GP3 s) (hpc : s.pc = T.ht_leaf + 0x64#64) (h : LeafRegs s F l tree lf sv cb c) (hl : l < 4) (hlf : lf < 4096) (hc : c < htL l)
    (hF8 : F % 8 = 0) (hFlo : 0x200020 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES) (hsv8 : sv % 8 = 0) (hsv : sv + 704 ≤ 0x4000)
    (hcb : CBuf cb) (hcs : CoefAt s cb cs) (hds : ds.getD c 0 < htW l) (hw : sv ≠ 0 → 0x2000 ≤ sv ∧ WDigs s ds (htL l)) (hP : FoldPre s l tree c es) :
    SimRun image s (oneChainM l tree lf cs ds es c) (646 + 2 * r + a * (htW l - 1)) (fun t y k =>
      t.pc = T.ht_leaf + 0x10c#64 ∧ NodeRegs t .x10 .x11 .x12 y.1 ∧ RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1000, 0x1060), (0x1780, 0x19c0), slotR sv c, (F - 32, F), (F + 104, F + 128)] s t ∧ (sv ≠ 0 → NodeAt t (BitVec.ofNat 64 (sv + 32 * c)) y.2) ∧
      (foldA l ≤ c → PairBlk t l tree es) ∧ Cost k (806 + 2 * r + b * (htW l - 1)) (htW l - 1)) := by
  have split : ∀ z d, d ≤ htW l - 1 → z * (htW l - 1 - d) + z * d = z * (htW l - 1) := fun z d hd => by rw [← Nat.mul_add, Nat.sub_add_cancel hd]
  obtain ⟨hL1, hL2, hW1, hW2, _⟩ := htL_bd hl
  have hc' : c < 22 := by omega
  have hFhi' := hFhi
  unfold MEMORY_BYTES at hFhi'
  -- start value
  obtain ⟨s1, a1, p1, r1, m1, v1, w1⟩ := lfA_spec hT s hpc h hlf hc'
  obtain ⟨s2, a2, p2, ra2, r2, m2⟩ := call_step hT.ht_leaf_c0 s1 p1
  have R2 : RegsPreserved callerClob s s2 := r1.trans r2 (fun _ h => h) (by decide)
  have M2 : ∀ a, s2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have sp2 : (s2.getReg .x2).toNat = F := by rw [(h.keep R2).r2, BitVec.toNat_ofNat]; omega
  obtain ⟨s3, n3, y3, hn3, hy3, a3, v3, p3, r3, m3⟩ := polyAt_spec hT.field s2 p2 (L_MAX * (lf % 4) + c + 1) cb cs (by simp only [L_MAX]; omega) hcb
    (coef_keep (rs := []) (fun a _ => M2 a) hcs hcb (by simp)) ⟨by rw [sp2]; exact hF8, by rw [sp2]; omega, by rw [sp2]; unfold MEMORY_BYTES; omega⟩
    ((r2 _ (by decide)).trans v1) ((r2 _ (by decide)).trans w1)
  rw [ra2] at p3
  have R3 : RegsPreserved callerClob s s3 := R2.trans r3 (fun _ h => h) (fun _ h => h)
  have M3 : MemEqOutside [(F - 32, F)] s s3 := fun a ha => (m3 a (by rw [stk, sp2]; exact ha)).trans (M2 a)
  obtain ⟨s4, a4, p4, r4, m4, v4⟩ := lfB_spec hT s3 (by rw [p3, BitVec.add_assoc]; rfl) (h.keep R3) hl hlf hc' (by omega)
  have R4 : RegsPreserved callerClob s s4 := R3.trans r4 (fun _ h => h) (by decide)
  have M4 : MemEqOutside [(F - 32, F)] s s4 := fun a ha => (m4 a).trans (M3 a ha)
  have V4 : NodeRegs s4 .x10 .x11 .x12 (startOf cs lf c) :=
    ⟨(r4 _ (by decide)).trans v3.1, (r4 _ (by decide)).trans v3.2.1, (r4 _ (by decide)).trans v3.2.2⟩
  have A4 := ((a1.trans a2).trans a3).trans a4
  have P4 : FoldPre s4 l tree c es := hP.keep hl (R4 _ (by decide)) M4 (by simp only [List.forall_mem_singleton]; omega)
  have hgp4 : GpRun.Gp3Ok GpRun.GP3 s4 := (R4 _ (by decide)).trans hgp
  by_cases h0 : sv = 0
  · -- one run of all steps
    rw [if_pos h0] at p4
    obtain ⟨s5, a5, p5, r5, m5, x14, x15, x16, x17⟩ := lfG_spec hT s4 p4 (h.keep R4)
    have run := chainCall hT hT.ht_leaf_c3 s5 ((r5 _ (by decide)).trans hgp4) p5 l tree lf c 0 (htW l - 1) (startOf cs lf c) es hR hl hc (by omega) (P4.keep (rs := []) hl (r5 _ (by decide)) (fun a _ => m5 a) (by simp))
      ⟨(r5 _ (by decide)).trans V4.1, (r5 _ (by decide)).trans V4.2.1, (r5 _ (by decide)).trans V4.2.2⟩ ((r5 _ (by decide)).trans v4) x14 x15 x16 x17
    rw [← oneChainM_fst l tree lf cs ds es c (by omega)] at run
    refine (SimRun.steps_then (A4.trans a5) (simRun_ghost 0 run)).conseq (by omega) ?_
    rintro t y k ⟨k1, ⟨q1, q2, q3, q4, qP, q5⟩, _, rfl⟩ _
    refine ⟨by rw [q1, BitVec.add_assoc]; rfl, q2, (R4.trans r5 (fun _ h => h) (by decide)).trans q3 (fun _ h => h) (fun _ h => h), fun a ha => ?_,
      fun h => absurd h0 h, qP, cost_mono (cost_add (cost_steps _ _) q5) (by omega) (by omega)⟩
    rw [q4 a (out2 (ha _ (by simp)) (ha _ (by simp))), m5, M4 a (out1 (ha _ (by simp)))]
  · -- two runs with a save in between
    obtain ⟨hlo, hwd⟩ := hw h0
    rw [if_neg h0] at p4
    obtain ⟨s5, a5, p5, r5, m5, x14, x15, x16, x17, y13, yd, yr⟩ := lfC_spec hT s4 p4 (h.keep R4) hgp4 hc' hF8 (by omega) hFhi (ds.getD c 0) (by omega) hW2
      ((M4 _ (by simp only [List.forall_mem_singleton]; natw; omega)).trans (hwd c hc))
    have R5 : RegsPreserved callerClob s s5 := R4.trans r5 (fun _ h => h) (by decide)
    have run := chainCall hT hT.ht_leaf_c1 s5 ((r5 _ (by decide)).trans hgp4) p5 l tree lf c 0 (htW l - 1 - ds.getD c 0) (startOf cs lf c) es hR hl hc (by omega)
      (P4.keep hl (r5 _ (by decide)) m5 (by simp only [List.forall_mem_singleton]; omega))
      ⟨(r5 _ (by decide)).trans V4.1, (r5 _ (by decide)).trans V4.2.1, (r5 _ (by decide)).trans V4.2.2⟩ ((r5 _ (by decide)).trans v4) x14 x15 x16 x17
    refine steps_run (m := (r + a * (htW l - 1 - ds.getD c 0)) + (11 + r + a * ds.getD c 0)) (A4.trans a5) ?_ (by have := split a _ (by omega : ds.getD c 0 ≤ htW l - 1); omega)
    refine VfCommonHelpers.SimRun.bind_flat run ?_
    rintro s6 mid k1 ⟨q1, q2, q3, q4, qP, q5⟩ _
    have R6 : RegsPreserved callerClob s s6 := R5.trans q3 (fun _ h => h) (fun _ h => h)
    obtain ⟨s7, a7, p7, r7, m7, z13, z14, z15, z16, z17, g0, g1, g2⟩ := lfD_spec hT s6 (by rw [q1, BitVec.add_assoc]; rfl) (h.keep R6) hc' hF8 (by omega)
      hFhi hsv8 hsv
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
    have run2 := chainCall hT hT.ht_leaf_c2 s7 ((r7 _ (by decide)).trans (q3 _ (by decide) |>.trans ((r5 _ (by decide)).trans hgp4))) p7 l tree lf c (htW l - 1 - ds.getD c 0) (ds.getD c 0) mid es hR hl hc (by omega) P7
      ⟨(r7 _ (by decide)).trans q2.1, (r7 _ (by decide)).trans q2.2.1, (r7 _ (by decide)).trans q2.2.2⟩ (z13.trans (y13.trans v4)) z14
      (z15.trans yr) (z16.trans yd) z17
    refine steps_run (m := r + a * ds.getD c 0 + 1) a7 ?_ (by omega)
    refine VfCommonHelpers.SimRun.bind_flat (m₂ := 1) run2 ?_
    rintro s8 fin k2 ⟨e1, e2, e3, e4, eP, e5⟩ _
    obtain ⟨s9, a9, p9, r9, m9⟩ := lfE_spec hT s8 (by rw [e1, BitVec.add_assoc]; rfl)
    refine (SimRun.of_steps_val (fin, mid) a9).conseq le_rfl ?_
    rintro t y k ⟨rfl, rfl, rfl⟩ _
    have hN : NodeAt s7 (BitVec.ofNat 64 (sv + 32 * c)) mid := ⟨g0.trans q2.1, g1.trans q2.2.1, g2.trans q2.2.2⟩
    have hN8 := hN.of_memEqOutside (t := t) (fun a ha => (m9 a).trans (e4 a ha)) (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; natw; omega)
      (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; natw; omega) (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; natw; omega)
    refine ⟨p9, ⟨(r9 _ (by decide)).trans e2.1, (r9 _ (by decide)).trans e2.2.1, (r9 _ (by decide)).trans e2.2.2⟩,
      ((R6.trans r7 (fun _ h => h) (by decide)).trans e3 (fun _ h => h) (fun _ h => h)).trans r9 (fun _ h => h) (by decide), fun a ha => ?_, fun _ => hN8, fun h => pairKeep (rs := []) hl (eP h) (fun a _ => m9 a) (by simp),
      cost_mono (cost_add (cost_steps _ _) (cost_add q5 (cost_add (cost_steps _ _) (cost_add e5 (cost_steps _ _))))) (by have := split b _ (by omega : ds.getD c 0 ≤ htW l - 1); omega) (by omega)⟩
    simp only [slotR, h0, if_false] at ha
    have g1 := ha (0x1000, 0x1060) (by simp)
    have g2 := ha (0x1780, 0x19c0) (by simp)
    have g3 := ha (sv + 32 * c, sv + 32 * c + 32) (by simp)
    have g4 := ha (F - 32, F) (by simp)
    have g5 := ha (F + 104, F + 128) (by simp)
    rw [m9, e4 a (out2 g1 g2), m7 a (out1 g3), q4 a (out2 g1 g2), m5 a (out1 g5), M4 a (out1 g4)]

end ShrincsGolfCandidate.S2769.Machine.TreeT
