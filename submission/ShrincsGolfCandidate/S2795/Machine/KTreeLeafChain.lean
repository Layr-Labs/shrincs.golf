import ShrincsGolfCandidate.S2795.Machine.KTreeLeafBlocks
import ShrincsGolfCandidate.S2795.Machine.FieldRun

/-! # Lane T1: one chain of `ht_leaf` -/

namespace ShrincsGolfCandidate.S2795.Machine.TreeK

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

set_option maxRecDepth 8000

/-- A call of `run_chain` for a hypertree chain. -/
theorem chainCall {image : Image} {T : TreeEnt} (hT : TreeAtK image T) {pc0 : Word} (hcall : CallAt image pc0 (T.core + CORE_run_chain))
    (s : MachineState) (hpc : s.pc = pc0) (l tree lf c start steps : Nat) (nd : Node) (hb : start + steps < 128)
    (hn : NodeRegs s .x10 .x11 .x12 nd) (h13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0) (h14 : s.getReg .x14 = BitVec.ofNat 64 tree)
    (h15 : s.getReg .x15 = BitVec.ofNat 64 start) (h16 : s.getReg .x16 = BitVec.ofNat 64 steps) (h17 : s.getReg .x17 = 0#64) :
    SimRun image s (htChainM l tree lf c start steps nd) (27 + 19 * steps) (fun t res k =>
      t.pc = pc0 + 4#64 ∧ NodeRegs t .x10 .x11 .x12 res ∧ RegsPreserved callerClob s t ∧ MemEqOutside [(0x1000, 0x1060)] s t ∧
      Cost k (27 + 21 * steps) steps) := by
  obtain ⟨u, hu, upc, ura, ur, um⟩ := call_step hcall s hpc
  have k : ∀ r ≠ Reg.x1, u.getReg r = s.getReg r := fun r hr => ur r (by simpa using hr)
  have h := runChain_spec hT.core.run_chain u upc KIND_F_HT l lf c tree start steps false nd hb ((k _ (by decide)).trans hn.1)
    ((k _ (by decide)).trans hn.2.1) ((k _ (by decide)).trans hn.2.2) ((k _ (by decide)).trans h13) ((k _ (by decide)).trans h14)
    ((k _ (by decide)).trans h15) ((k _ (by decide)).trans h16) ((k _ (by decide)).trans h17)
  rw [chainIdeal_eq_htChainM] at h
  refine (SimRun.steps_then hu h).conseq (by omega) ?_
  rintro t res k' ⟨k1, ⟨h1, h2, h3, h4, h5, h6, _, h8, h9, _⟩, _, rfl⟩ _
  refine ⟨h1.trans ura, ⟨h2, h3, h4⟩, ur.trans h5 (by decide) (by decide), fun a ha => (h6 a ha).trans (um a), ?_⟩
  unfold Cost ExecCost.add
  simp only [h9, ORACLE_QUERY_RISCV_CYCLES, Nat.zero_add] at h8 ⊢
  constructor <;> omega

/-- One chain as the ideal leaf runs it: end and opened value. -/
def oneChainM (l tree lf : Nat) (cs ds : List Nat) (c : Nat) : OracleComp HashSpec (Node × Node) := do
  let mid ← htChainM l tree lf c 0 (htW l - 1 - ds.getD c 0) (startOf cs lf c)
  let fin ← htChainM l tree lf c (htW l - 1 - ds.getD c 0) (ds.getD c 0) mid
  pure (fin, mid)

theorem oneChainM_fst (l tree lf : Nat) (cs ds : List Nat) (c : Nat) (hd : ds.getD c 0 ≤ htW l - 1) :
    Prod.fst <$> oneChainM l tree lf cs ds c = htChainM l tree lf c 0 (htW l - 1) (startOf cs lf c) := by
  conv_rhs => rw [← Nat.sub_add_cancel hd, htChainM_add, Nat.zero_add]
  simp [oneChainM]

/-- Where chain `c` is saved. -/
def slotR (sv c : Nat) : Nat × Nat := if sv = 0 then (0, 0) else (sv + 32 * c, sv + 32 * c + 32)

theorem oneChain_spec {image : Image} {T : TreeEnt} (hT : TreeAtK image T) {F l tree lf sv : Nat} {cb : Word} {c : Nat} (cs ds : List Nat)
    (s : MachineState) (hpc : s.pc = T.ht_leaf + 0x6c#64) (h : LeafRegs s F l tree lf sv cb c) (hl : l < 4) (hlf : lf < 4096) (hc : c < htL l)
    (hF8 : F % 8 = 0) (hFlo : 0x200020 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES) (hsv8 : sv % 8 = 0) (hsv : sv + 704 ≤ 0x4000)
    (hcb : cb = ADDR_COEF_A ∨ cb = ADDR_COEF_B) (hcs : CoefAt s cb cs) (hds : ds.getD c 0 < htW l) (hw : sv ≠ 0 → 0x2000 ≤ sv ∧ WDigs s ds (htL l))
    (hop : sv ≠ 0 → T.ht_leaf2 = T.ht_leaf + 0x104#64) :
    SimRun image s (oneChainM l tree lf cs ds c) (700 + 19 * (htW l - 1)) (fun t r k =>
      t.pc = T.ht_leaf2 + 0x14#64 ∧ NodeRegs t .x10 .x11 .x12 r.1 ∧ RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1000, 0x1060), slotR sv c, (F - 32, F), (F + 104, F + 128)] s t ∧ (sv ≠ 0 → NodeAt t (BitVec.ofNat 64 (sv + 32 * c)) r.2) ∧
      Cost k (860 + 21 * (htW l - 1)) (htW l - 1)) := by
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
  by_cases h0 : sv = 0
  · -- one run of all steps
    rw [if_pos h0] at p4
    obtain ⟨s5, a5, p5, r5, m5, x14, x15, x16, x17⟩ := lfG_spec hT s4 p4 (h.keep R4)
    have run := chainCall hT hT.ht_leaf_c3 s5 p5 l tree lf c 0 (htW l - 1) (startOf cs lf c) (by omega)
      ⟨(r5 _ (by decide)).trans V4.1, (r5 _ (by decide)).trans V4.2.1, (r5 _ (by decide)).trans V4.2.2⟩ ((r5 _ (by decide)).trans v4) x14 x15 x16 x17
    rw [← oneChainM_fst l tree lf cs ds c (by omega)] at run
    refine (SimRun.steps_then (A4.trans a5) (simRun_ghost 0 run)).conseq (by omega) ?_
    rintro t r k ⟨k1, ⟨q1, q2, q3, q4, q5⟩, _, rfl⟩ _
    refine ⟨by rw [q1, BitVec.add_assoc]; rfl, q2, (R4.trans r5 (fun _ h => h) (by decide)).trans q3 (fun _ h => h) (fun _ h => h), fun a ha => ?_,
      fun h => absurd h0 h, cost_mono (cost_add (cost_steps _ _) q5) (by omega) (by omega)⟩
    rw [q4 a (by intro r hr; exact ha r (by simp_all)), m5, M4 a (by intro r hr; exact ha r (by simp_all))]
  · -- two runs with a save in between
    obtain ⟨hlo, hwd⟩ := hw h0
    -- only the image with the opened-leaf path gets here
    have hS : LeafSignK image T := by
      rcases hT.ht_leaf_var with hS | ⟨e, -⟩
      · exact hS
      · exact absurd ((hop h0).symm.trans e) (by intro h; bv_omega)
    rw [if_neg h0] at p4
    obtain ⟨s5, a5, p5, r5, m5, x14, x15, x16, x17, y13, yd, yr⟩ := lfC_spec hT hS s4 p4 (h.keep R4) hc' hF8 (by omega) hFhi (ds.getD c 0) (by omega) hW2
      ((M4 _ (by simp only [List.forall_mem_singleton]; natw; omega)).trans (hwd c hc))
    have R5 : RegsPreserved callerClob s s5 := R4.trans r5 (fun _ h => h) (by decide)
    have run := chainCall hT hS.2.2.1 s5 p5 l tree lf c 0 (htW l - 1 - ds.getD c 0) (startOf cs lf c) (by omega)
      ⟨(r5 _ (by decide)).trans V4.1, (r5 _ (by decide)).trans V4.2.1, (r5 _ (by decide)).trans V4.2.2⟩ ((r5 _ (by decide)).trans v4) x14 x15 x16 x17
    refine steps_run (m := (27 + 19 * (htW l - 1 - ds.getD c 0)) + (38 + 19 * ds.getD c 0)) (A4.trans a5) ?_ (by omega)
    refine VfCommonHelpers.SimRun.bind_flat run ?_
    rintro s6 mid k1 ⟨q1, q2, q3, q4, q5⟩ _
    have R6 : RegsPreserved callerClob s s6 := R5.trans q3 (fun _ h => h) (fun _ h => h)
    obtain ⟨s7, a7, p7, r7, m7, z13, z14, z15, z16, z17, g0, g1, g2⟩ := lfD_spec hT hS s6 (by rw [q1, BitVec.add_assoc]; rfl) (h.keep R6) hc' hF8 (by omega)
      hFhi hsv8 hsv
    have M6 : ∀ n, F ≤ n → n < 2 ^ 64 → s6.getMem (BitVec.ofNat 64 n) = s5.getMem (BitVec.ofNat 64 n) := fun n h1 h2 =>
      q4 _ (by simp only [List.forall_mem_singleton]; natw; omega)
    rw [M6 _ (by omega) (by omega)] at z13 z15 z16
    have run2 := chainCall hT hS.2.2.2.2.1 s7 p7 l tree lf c (htW l - 1 - ds.getD c 0) (ds.getD c 0) mid (by omega)
      ⟨(r7 _ (by decide)).trans q2.1, (r7 _ (by decide)).trans q2.2.1, (r7 _ (by decide)).trans q2.2.2⟩ (z13.trans (y13.trans v4)) z14
      (z15.trans yr) (z16.trans yd) z17
    refine steps_run (m := 27 + 19 * ds.getD c 0 + 1) a7 ?_ (by omega)
    refine VfCommonHelpers.SimRun.bind_flat (m₂ := 1) run2 ?_
    rintro s8 fin k2 ⟨e1, e2, e3, e4, e5⟩ _
    obtain ⟨s9, a9, p9, r9, m9⟩ := lfE_spec hT hS s8 (by rw [e1, BitVec.add_assoc]; rfl)
    refine (SimRun.of_steps_val (fin, mid) a9).conseq le_rfl ?_
    rintro t r k ⟨rfl, rfl, rfl⟩ _
    have hN : NodeAt s7 (BitVec.ofNat 64 (sv + 32 * c)) mid := ⟨g0.trans q2.1, g1.trans q2.2.1, g2.trans q2.2.2⟩
    have hN8 := hN.of_memEqOutside (t := t) (fun a ha => (m9 a).trans (e4 a ha)) (by simp only [List.forall_mem_singleton]; natw; omega)
      (by simp only [List.forall_mem_singleton]; natw; omega) (by simp only [List.forall_mem_singleton]; natw; omega)
    refine ⟨by rw [p9, hS.1, BitVec.add_assoc]; rfl, ⟨(r9 _ (by decide)).trans e2.1, (r9 _ (by decide)).trans e2.2.1, (r9 _ (by decide)).trans e2.2.2⟩,
      ((R6.trans r7 (fun _ h => h) (by decide)).trans e3 (fun _ h => h) (fun _ h => h)).trans r9 (fun _ h => h) (by decide), fun a ha => ?_, fun _ => hN8,
      cost_mono (cost_add (cost_steps _ _) (cost_add q5 (cost_add (cost_steps _ _) (cost_add e5 (cost_steps _ _))))) (by omega) (by omega)⟩
    simp only [slotR, h0, if_false] at ha
    rw [m9, e4 a (by intro r hr; exact ha r (by simp_all)), m7 a (by intro r hr; exact ha r (by simp_all)), q4 a (by intro r hr; exact ha r (by simp_all)),
      m5 a (by intro r hr; exact ha r (by simp_all)), M4 a (by intro r hr; exact ha r (by simp_all))]

end ShrincsGolfCandidate.S2795.Machine.TreeK
