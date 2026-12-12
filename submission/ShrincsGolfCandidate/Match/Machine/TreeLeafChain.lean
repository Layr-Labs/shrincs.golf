import ShrincsGolfCandidate.Match.Machine.TreeLeafBlocks
import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldRun

/-! # Lane T1: one chain of `ht_leaf` (cold VM calling native `poly_at` and `run_fold`) -/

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
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.VmHybrid

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### One call of `run_fold` (cold VM → native escape) -/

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

/-- Costs of a call: `r + a n` steps, `r + b n` cycles (native); cold VM call adds `+53`. -/
def Rt (l c r a b : Nat) : Prop := (c < foldA l ∧ r = 32 ∧ a = 21 ∧ b = 23) ∨ (c = foldA l ∧ r = 221 ∧ a = 26 ∧ b = 28) ∨ (foldA l < c ∧ r = 46 ∧ a = 26 ∧ b = 28)

private theorem endsIn_safe {s h_nat : MachineState} {l : Nat} {es : List Node} (hl : l < 4)
    (hmem : ∀ a : Word, SafeWord a → h_nat.getMem a = s.getMem a) (h24 : h_nat.getReg .x24 = s.getReg .x24) (h : EndsIn s l es) :
    EndsIn h_nat l es := by
  have hM : 2 * foldM l ≤ 20 := by rcases layer_cases hl with rfl | rfl | rfl | rfl <;> decide
  refine ⟨fun i hi => ?_, h24.trans h.hi⟩
  rw [hmem _ (Or.inl (by dsimp only [VM_LO]; natw; omega)), hmem _ (Or.inl (by dsimp only [VM_LO]; natw; omega))]
  exact h.mem i hi

private theorem pairBlk_safe {s h_nat : MachineState} {l tree : Nat} {es : List Node} (hl : l < 4)
    (hmem : ∀ a : Word, SafeWord a → h_nat.getMem a = s.getMem a) (h : PairBlk s l tree es) :
    PairBlk h_nat l tree es := fun p hp => by
  have hM : foldM l ≤ 10 := by rcases layer_cases hl with rfl | rfl | rfl | rfl <;> decide
  have k : ∀ z < 72, h_nat.getMem (BitVec.ofNat 64 (pairA p + z)) = s.getMem (BitVec.ofNat 64 (pairA p + z)) := fun z hz =>
    hmem _ (Or.inl (by rw [bv_ofNat_toNat_of_lt (by unfold pairA; omega)]; unfold pairA VM_LO; omega))
  have k0 := k 0 (by omega); rw [Nat.add_zero] at k0
  rw [k0, k 16 (by omega), k 40 (by omega), k 48 (by omega), k 56 (by omega), k 64 (by omega)]
  exact h p hp

theorem chainCall {image : Image} {T : TreeEnt} (hT : TreeAt image T) (hrf_lt : T.run_fold.toNat < SG_PC_COLD_BASE.toNat)
    {off : Word} (hcall : CallAt coldSignImage (T.ht_leaf + off) T.run_fold)
    (s : MachineState) (hpc : s.pc = T.ht_leaf + off) (hgp : s.getReg .x3 = 0x1000#64) (l tree lf c start steps : Nat) (nd : Node) (es : List Node) {r a b : Nat} (hR : Rt l c r a b) (hl : l < 4) (hc : c < htL l)
    (hb : start + steps ≤ htW l - 1) (hP : FoldPre s l tree c es)
    (hn : NodeRegs s .x10 .x11 .x12 nd) (h13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0) (h14 : s.getReg .x14 = BitVec.ofNat 64 tree)
    (h15 : s.getReg .x15 = BitVec.ofNat 64 start) (h16 : s.getReg .x16 = BitVec.ofNat 64 steps) (h17 : s.getReg .x17 = 0#64) :
    HybridSimRun s (runM l tree lf c es start steps nd) (r + 53 + a * steps) (fun t res k =>
      t.pc = T.ht_leaf + off + 4#64 ∧ NodeRegs t .x10 .x11 .x12 res ∧ RegsPreserved callerClob s t ∧ MemEqOutside [(0x1000, 0x1060), (0x3600, 0x38d0)] s t ∧
      (foldA l ≤ c → PairBlk t l tree es) ∧ Cost k (r + 53 + b * steps) steps) := by
  obtain ⟨rfl, _⟩ := hT.field.isSG
  obtain ⟨-, -, hW1, hW2, -⟩ := htL_bd hl
  obtain ⟨u, hu, upc, ura, ur, um⟩ := safeCall_step hcall s hpc
  have k : ∀ r ≠ Reg.x1, u.getReg r = s.getReg r := fun r hr => ur r (by simpa using hr)
  have hret_al : PC_SG_VM_NATIVE_RET &&& ~~~1#64 = PC_SG_VM_NATIVE_RET := by decide
  by_cases h0 : c < foldA l
  · rw [runM, if_pos h0]
    obtain ⟨-, rfl, rfl, rfl⟩ | ⟨z, -⟩ | ⟨z, -⟩ := hR
    · refine HybridSimRun.steps_run hu (m := (31 + 21 * steps) + 24) (HybridSimRun.of_native (upc ▸ hrf_lt) fun h_nat hp_n h1_n _ h3_n _ hin_n hmem_n => ?_) (by omega)
      have A : ChainArgs h_nat l tree lf c start steps nd :=
        ⟨⟨(hin_n .x10 (by decide)).trans ((k _ (by decide)).trans hn.1),
          (hin_n .x11 (by decide)).trans ((k _ (by decide)).trans hn.2.1),
          (hin_n .x12 (by decide)).trans ((k _ (by decide)).trans hn.2.2)⟩,
         (hin_n .x13 (by decide)).trans ((k _ (by decide)).trans h13),
         (hin_n .x14 (by decide)).trans ((k _ (by decide)).trans h14),
         (hin_n .x15 (by decide)).trans ((k _ (by decide)).trans h15),
         (hin_n .x16 (by decide)).trans ((k _ (by decide)).trans h16),
         (hin_n .x17 (by decide)).trans ((k _ (by decide)).trans h17)⟩
      have h := hT.fold.low h_nat l tree lf c start steps nd (hp_n.trans upc) (h3_n.trans ((k .x3 (by decide)).trans hgp)) hl h0 (by omega) A
      refine h.conseq le_rfl fun t_nat res c' ⟨h2, ⟨h1, h5, h6⟩, h8⟩ _ => ?_
      refine ⟨by rw [h1, h1_n, hret_al], h5.mono (by decide),
        memEqOutside_preserves_vm h6 (by simp [VM_LO]),
        ura,
        ⟨(guestAfterNative_getReg_out u t_nat (by decide)).trans h2.1,
         (guestAfterNative_getReg_out u t_nat (by decide)).trans h2.2.1,
         (guestAfterNative_getReg_out u t_nat (by decide)).trans h2.2.2⟩,
        ur.trans (guestAfterNative_regsPreserved u t_nat callerClob nativeOutRegs_sub_callerClob) (by decide) (fun _ h => h),
        fun a ha => (guestAfterNative_memEqOutside u h_nat t_nat [(0x1000, 0x1060)] hmem_n h6 a (fun r hr => ha r (by simp_all))).trans (um a),
        fun h => absurd h (by omega),
        ?_⟩
      unfold Cost at h8 ⊢; simp only [ExecCost.add, Nat.zero_add] at h8 ⊢; omega
    all_goals omega
  · rw [runM, if_neg h0]
    have hC : r = 1 + foldC l c ∧ a = 26 ∧ b = 28 := by
      unfold foldC
      rcases hR with ⟨z, -⟩ | ⟨z, rfl, rfl, rfl⟩ | ⟨z, rfl, rfl, rfl⟩
      · omega
      · rw [if_pos z]; exact ⟨rfl, rfl, rfl⟩
      · rw [if_neg (by omega)]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨rfl, rfl, rfl⟩ := hC
    have P : FoldPre u l tree c es := hP.keep (rs := []) hl (k _ (by decide)) (fun a _ => um a) (by simp)
    obtain ⟨p1, p2⟩ := P (by omega)
    refine HybridSimRun.steps_run hu (m := (foldC l c + 26 * steps) + 24) (HybridSimRun.of_native (upc ▸ hrf_lt) fun h_nat hp_n h1_n _ h3_n _ hin_n hmem_n => ?_) (by omega)
    have A : ChainArgs h_nat l tree lf c start steps nd :=
      ⟨⟨(hin_n .x10 (by decide)).trans ((k _ (by decide)).trans hn.1),
        (hin_n .x11 (by decide)).trans ((k _ (by decide)).trans hn.2.1),
        (hin_n .x12 (by decide)).trans ((k _ (by decide)).trans hn.2.2)⟩,
       (hin_n .x13 (by decide)).trans ((k _ (by decide)).trans h13),
       (hin_n .x14 (by decide)).trans ((k _ (by decide)).trans h14),
       (hin_n .x15 (by decide)).trans ((k _ (by decide)).trans h15),
       (hin_n .x16 (by decide)).trans ((k _ (by decide)).trans h16),
       (hin_n .x17 (by decide)).trans ((k _ (by decide)).trans h17)⟩
    have p2_n : if c = foldA l then EndsIn h_nat l es else PairBlk h_nat l tree es := by
      split_ifs at p2 ⊢
      · exact endsIn_safe hl hmem_n (hin_n .x24 (by decide)) p2
      · exact pairBlk_safe hl hmem_n p2
    have h := hT.fold.high h_nat l tree lf c start steps nd es (hp_n.trans upc) (h3_n.trans ((k .x3 (by decide)).trans hgp)) hl (by omega) hc hb p1 A p2_n
    refine h.conseq le_rfl fun t_nat res c' ⟨h2, h3, ⟨h1, h5, h6⟩, h8⟩ _ => ?_
    refine ⟨by rw [h1, h1_n, hret_al], h5.mono (by decide),
      memEqOutside_preserves_vm h6 (by simp [VM_LO]),
      ura,
      ⟨(guestAfterNative_getReg_out u t_nat (by decide)).trans h2.1,
       (guestAfterNative_getReg_out u t_nat (by decide)).trans h2.2.1,
       (guestAfterNative_getReg_out u t_nat (by decide)).trans h2.2.2⟩,
      ur.trans (guestAfterNative_regsPreserved u t_nat callerClob nativeOutRegs_sub_callerClob) (by decide) (fun _ h => h),
      fun a ha => (guestAfterNative_memEqOutside u h_nat t_nat [(0x1000, 0x1060), (0x3600, 0x38d0)] hmem_n h6 a ha).trans (um a),
      fun _ => pairBlk_safe hl (fun a ha => guestAfterNative_getMem_safe u t_nat ha) h3,
      ?_⟩
    unfold Cost at h8 ⊢; simp only [ExecCost.add, Nat.zero_add] at h8 ⊢; omega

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

private theorem coefAt_safe {s h_nat : MachineState} {cb : Word} {cs : List Nat}
    (hmem : ∀ a : Word, SafeWord a → h_nat.getMem a = s.getMem a) (hcb : CBuf cb) (hcs : CoefAt s cb cs) :
    CoefAt h_nat cb cs := by
  have hcb' : cb.toNat = 0x4100 ∨ cb.toNat = 0x4300 ∨ cb.toNat = 0x4700 := by rcases hcb with rfl | rfl | rfl <;> decide
  have hlen := hcs.len
  refine ⟨hcs.pos, hcs.len, hcs.lt, fun i hi => ?_, (hmem _ (Or.inl (by dsimp only [VM_LO]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))).trans hcs.last⟩
  obtain ⟨m0, m1, m2⟩ := hcs.mem i hi
  exact ⟨(hmem _ (Or.inl (by dsimp only [VM_LO]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))).trans m0,
    (hmem _ (Or.inl (by dsimp only [VM_LO]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))).trans m1,
    (hmem _ (Or.inl (by dsimp only [VM_LO]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))).trans m2⟩

theorem oneChain_spec {image : Image} {T : TreeEnt} (hT : TreeAt image T) (hrf_lt : T.run_fold.toNat < SG_PC_COLD_BASE.toNat)
    {F l tree lf sv : Nat} {cb : Word} {c : Nat} (cs ds : List Nat) (es : List Node) {r a b : Nat} (hR : Rt l c r a b)
    (s : MachineState) (hpc : s.pc = T.ht_leaf + 0x70#64) (h : LeafRegs s F l tree lf sv cb c) (hl : l < 4) (hlf : lf < 4096) (hc : c < htL l)
    (hF8 : F % 8 = 0) (hFlo : VM_HI + 32 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES) (hsv8 : sv % 8 = 0) (hsv : sv + 704 ≤ 0x3600)
    (hcb : CBuf cb) (hcs : CoefAt s cb cs) (hds : ds.getD c 0 < htW l) (hw : sv ≠ 0 → 0x2000 ≤ sv ∧ WDigs s ds (htL l)) (hP : FoldPre s l tree c es) :
    HybridSimRun s (oneChainM l tree lf cs ds es c) (1570 + 2 * r + a * (htW l - 1)) (fun t y k =>
      t.pc = T.ht_leaf + 0xf0#64 ∧ NodeRegs t .x10 .x11 .x12 y.1 ∧ RegsPreserved (.x25 :: .x26 :: callerClob) s t ∧
      MemEqOutside [(0x1000, 0x1060), (0x3600, 0x38d0), slotR sv c, (F - 32, F)] s t ∧ (sv ≠ 0 → NodeAt t (BitVec.ofNat 64 (sv + 32 * c)) y.2) ∧
      (foldA l ≤ c → PairBlk t l tree es) ∧ Cost k (1790 + 2 * r + b * (htW l - 1)) (htW l - 1)) := by
  have split : ∀ z d, d ≤ htW l - 1 → z * (htW l - 1 - d) + z * d = z * (htW l - 1) := fun z d hd => by rw [← Nat.mul_add, Nat.sub_add_cancel hd]
  obtain ⟨hL1, hL2, hW1, hW2, _⟩ := htL_bd hl
  have hc' : c < 22 := by omega
  have hFhi' := hFhi; unfold MEMORY_BYTES at hFhi'
  have hFlo20 : 0x200020 ≤ F := by dsimp only [VM_HI] at hFlo; omega
  have hpa_lt : (T.field + FIELD_poly_at).toNat < SG_PC_COLD_BASE.toNat := by
    rw [hT.field.isSG.2]; decide
  have hret_al : PC_SG_VM_NATIVE_RET &&& ~~~1#64 = PC_SG_VM_NATIVE_RET := by decide
  -- 1. lfA + jal poly_at + native polyAt_spec + lfB
  obtain ⟨s1, a1, p1, r1, m1, v1, w1⟩ := lfA_spec hT s hpc h hlf hc'
  obtain ⟨s2, a2, p2, ra2, r2, m2⟩ := safeCall_step hT.ht_leaf_c0 s1 p1
  have R2 : RegsPreserved callerClob s s2 := r1.trans r2 (fun _ h => h) (by decide)
  have M2 : ∀ a, s2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have sp2 : (s2.getReg .x2).toNat = F := by rw [(h.keepC R2).r2, BitVec.toNat_ofNat]; omega
  have hpa_hyb : HybridSimRun s (pure ()) 774 (fun s3 _ c3 =>
      s3.pc = T.ht_leaf + 0x8c#64 ∧ NodeRegs s3 .x10 .x11 .x12 (startOf cs lf c) ∧
      RegsPreserved callerClob s s3 ∧ MemEqOutside [(F - 32, F)] s s3 ∧
      c3.steps ≤ 774 ∧ c3.cycles ≤ 994 ∧ c3.blocks = 0 ∧ c3.calls = 0) := by
    refine HybridSimRun.steps_run (a1.trans a2) (m := 540 + 24)
      (FieldRun.hyb_of_native_steps (k_nat := 540) (cyc_nat := 760) (p2 ▸ hpa_lt) fun h_nat hp_n h1_n h2_n _ _ hin_n hmem_n => ?_) (by omega)
    have hsp_n : (h_nat.getReg .x2).toNat = F := by rw [h2_n, sp2]
    obtain ⟨t_nat, n3, y3, hn3, hy3, a3, v3, p3, r3, m3⟩ := polyAt_spec hT.field h_nat (hp_n.trans p2)
      (L_MAX * (lf % 4) + c + 1) cb cs (by simp only [L_MAX]; omega) hcb
      (coefAt_safe hmem_n hcb (coef_keep (rs := []) (fun a _ => M2 a) hcs hcb (by simp)))
      ⟨by rw [hsp_n]; exact hF8, by rw [hsp_n]; omega, by rw [hsp_n]; unfold MEMORY_BYTES; omega⟩
      ((hin_n .x10 (by decide)).trans ((r2 _ (by decide)).trans v1))
      ((hin_n .x11 (by decide)).trans ((r2 _ (by decide)).trans w1))
    have hstk_n : stk h_nat 32 = (F - 32, F) := by unfold stk; rw [hsp_n]
    rw [hstk_n] at m3
    have hvm : ∀ a : Word, ¬SafeWord a → t_nat.getMem a = h_nat.getMem a :=
      memEqOutside_preserves_vm m3 (by simp only [List.forall_mem_singleton]; right; omega)
    refine ⟨t_nat, n3, y3, hn3, hy3, hT.field.isSG.1 ▸ a3, by rw [p3, h1_n, hret_al], r3, hvm,
      by rw [guestAfterNative_pc, ra2, BitVec.add_assoc]; rfl,
      ⟨(guestAfterNative_getReg_out s2 t_nat (by decide)).trans v3.1,
       (guestAfterNative_getReg_out s2 t_nat (by decide)).trans v3.2.1,
       (guestAfterNative_getReg_out s2 t_nat (by decide)).trans v3.2.2⟩,
      R2.trans (guestAfterNative_regsPreserved s2 t_nat callerClob nativeOutRegs_sub_callerClob) (fun _ h => h) (fun _ h => h),
      fun a ha => (guestAfterNative_memEqOutside s2 h_nat t_nat [(F - 32, F)] hmem_n m3 a ha).trans (M2 a),
      by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega, rfl, rfl⟩
  have hpre : HybridSimRun s (pure ()) 984 (fun s4 _ c4 =>
      s4.pc = T.ht_leaf + (if sv = 0 then 0xec#64 else 0xa8#64) ∧
      NodeRegs s4 .x10 .x11 .x12 (startOf cs lf c) ∧
      RegsPreserved callerClob s s4 ∧ MemEqOutside [(F - 32, F)] s s4 ∧
      s4.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0 ∧ s4.getReg .x14 = BitVec.ofNat 64 tree ∧
      s4.getReg .x15 = 0#64 ∧ s4.getReg .x16 = BitVec.ofNat 64 (htW l - 1) ∧ s4.getReg .x17 = 0#64 ∧
      c4.steps ≤ 984 ∧ c4.cycles ≤ 1204 ∧ c4.blocks = 0 ∧ c4.calls = 0) := by
    refine (hpa_hyb.then_steps_var (M := 7) ?_).conseq (by omega) (fun _ _ _ h _ => h)
    rintro s3 _ c3 ⟨p3, v3, R3, M3, hc3s, hc3y, hc3b, hc3c⟩ _
    obtain ⟨s4, a4, p4, r4, m4, v13, v14, v15, v16, v17⟩ := lfB_spec hT s3 p3 (h.keepC R3) hl hlf hc' (by omega)
    refine ⟨7, 7, s4, le_rfl, a4, p4,
      ⟨(r4 _ (by decide)).trans v3.1, (r4 _ (by decide)).trans v3.2.1, (r4 _ (by decide)).trans v3.2.2⟩,
      R3.trans r4 (fun _ h => h) (by decide), fun a ha => (m4 a).trans (M3 a ha),
      v13, v14, v15, v16, v17, by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega, by simp [ExecCost.add, hc3b], by simp [ExecCost.add, hc3c]⟩
  rw [← pure_bind () (fun _ => oneChainM l tree lf cs ds es c)]
  refine (hpre.bind_flat (m₂ := 586 + 2 * r + a * (htW l - 1)) fun s4 _ c4 h4' _ => ?_).conseq (by omega) (fun _ _ _ h _ => h)
  obtain ⟨p4, V4, R4, M4, v13, v14, v15, v16, v17, hc4s, hc4y, hc4b, hc4c⟩ := h4'
  have P4 : FoldPre s4 l tree c es := hP.keep hl (R4 _ (by decide)) M4 (by simp only [List.forall_mem_singleton]; omega)
  by_cases h0 : sv = 0
  · rw [if_pos h0] at p4
    have run := chainCall hT hrf_lt hT.ht_leaf_c2 s4 p4 ((R4 _ (by decide)).trans h.r3) l tree lf c 0 (htW l - 1) (startOf cs lf c) es hR hl hc (by omega) P4
      V4 v13 v14 v15 v16 v17
    rw [← oneChainM_fst l tree lf cs ds es c (by omega)] at run
    refine (HybridSimRun.ghost 0 run).conseq (by omega) ?_
    rintro t y k ⟨q1, q2, q3, q4, qP, q5⟩ _
    refine ⟨by rw [q1, BitVec.add_assoc]; rfl, q2, (R4.trans q3 (fun _ h => h) (fun _ h => h)).mono (by decide), fun a ha => ?_,
      fun h => absurd h0 h, qP, ?_⟩
    · rw [q4 a (out2 (ha _ (by simp)) (ha _ (by simp))), M4 a (out1 (ha _ (by simp)))]
    · unfold Cost at q5 ⊢; simp only [ExecCost.add, hc4b, Nat.zero_add]; omega
  · obtain ⟨hlo, hwd⟩ := hw h0
    rw [if_neg h0] at p4
    obtain ⟨s5, a5, p5, r5, m5, x16, x25, x26⟩ := lfC_spec hT s4 p4 (h.keepC R4) hc' (ds.getD c 0) (by omega) hW2
      ((M4 _ (by simp only [List.forall_mem_singleton]; natw; omega)).trans (hwd c hc))
    have R5 : RegsPreserved (.x25 :: .x26 :: callerClob) s s5 := R4.trans r5 (by decide) (by decide)
    have run := chainCall hT hrf_lt hT.ht_leaf_c1 s5 p5 ((R5 _ (by decide)).trans h.r3) l tree lf c 0 (htW l - 1 - ds.getD c 0) (startOf cs lf c) es hR hl hc (by omega)
      (P4.keep (rs := []) hl (r5 _ (by decide)) (fun a _ => m5 a) (by simp))
      ⟨(r5 _ (by decide)).trans V4.1, (r5 _ (by decide)).trans V4.2.1, (r5 _ (by decide)).trans V4.2.2⟩
      ((r5 _ (by decide)).trans v13) ((r5 _ (by decide)).trans v14) ((r5 _ (by decide)).trans v15) x16 ((r5 _ (by decide)).trans v17)
    refine HybridSimRun.steps_run a5 (m := (r + 53 + a * (htW l - 1 - ds.getD c 0)) + (330 + r + 53 + a * ds.getD c 0)) ?_
      (by have := split a _ (by omega : ds.getD c 0 ≤ htW l - 1); omega)
    refine run.bind_flat ?_
    rintro s6 mid k1 ⟨q1, q2, q3, q4, qP, q5⟩ _
    have R6 : RegsPreserved (.x25 :: .x26 :: callerClob) s s6 := R5.trans q3 (fun _ h => h) (by decide)
    obtain ⟨s7, a7, p7, r7, m7, z13, z14, z15, z16, z17, g0, g1, g2⟩ := lfD_spec hT s6 (by rw [q1, BitVec.add_assoc]; rfl) (h.keep R6) hl hlf hc' hsv8 (by omega)
    have P6 : FoldPre s6 l tree c es := fun hc'' => by
      obtain ⟨o1, o2⟩ := P4 hc''
      refine ⟨o1, ?_⟩
      split_ifs at o2 ⊢
      · exact endsKeep hl (endsKeep hl o2 (r5 _ (by decide)) (rs := []) (fun a _ => m5 a) (by simp)) (q3 _ (by decide)) q4 (by simp)
      · exact qP hc''
    have P7 : FoldPre s7 l tree c es := P6.keep hl (r7 _ (by decide)) m7 (by simp only [List.forall_mem_singleton]; omega)
    have run2 := chainCall hT hrf_lt hT.ht_leaf_c2 s7 p7 ((r7 _ (by decide)).trans ((R6 _ (by decide)).trans h.r3)) l tree lf c (htW l - 1 - ds.getD c 0) (ds.getD c 0) mid es hR hl hc (by omega) P7
      ⟨(r7 _ (by decide)).trans q2.1, (r7 _ (by decide)).trans q2.2.1, (r7 _ (by decide)).trans q2.2.2⟩ z13 z14
      (z15.trans ((q3 .x26 (by decide)).trans x26)) (z16.trans ((q3 .x25 (by decide)).trans x25)) z17
    refine HybridSimRun.steps_run a7 (m := r + 53 + a * ds.getD c 0) ?_ (by omega)
    refine run2.bind_flat (m₂ := 0) ?_
    rintro s8 fin k2 ⟨e1, e2, e3, e4, eP, e5⟩ _
    refine (HybridSimRun.of_steps_val (fin, mid) (SafeSteps.refl s8)).conseq le_rfl ?_
    rintro t y k ⟨rfl, rfl, rfl⟩ _
    have hN : NodeAt s7 (BitVec.ofNat 64 (sv + 32 * c)) mid := ⟨g0.trans q2.1, g1.trans q2.2.1, g2.trans q2.2.2⟩
    have hN8 := hN.of_memEqOutside e4 (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; natw; omega)
      (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; natw; omega) (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; natw; omega)
    refine ⟨by rw [e1, BitVec.add_assoc]; rfl, e2,
      (R6.trans r7 (fun _ h => h) (by decide)).trans e3 (fun _ h => h) (by decide), fun a ha => ?_, fun _ => hN8, eP, ?_⟩
    · simp only [slotR, h0, if_false] at ha
      have g1 := ha (0x1000, 0x1060) (by simp)
      have g2 := ha (0x3600, 0x38d0) (by simp)
      have g3 := ha (sv + 32 * c, sv + 32 * c + 32) (by simp)
      have g4 := ha (F - 32, F) (by simp)
      rw [e4 a (out2 g1 g2), m7 a (out1 g3), q4 a (out2 g1 g2), m5 a, M4 a (out1 g4)]
    · have hsp := split b _ (by omega : ds.getD c 0 ≤ htW l - 1)
      unfold Cost at q5 e5 ⊢; simp only [ExecCost.add, hc4b, Nat.zero_add, Nat.add_zero, Nat.mul_add] at q5 e5 ⊢; omega

end ShrincsGolfCandidate.S2769.Machine.TreeT
