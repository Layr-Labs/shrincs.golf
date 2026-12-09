import ShrincsGolfCandidate.S2795.Machine.HtSignLayer
import ShrincsGolfCandidate.S2795.Machine.HtSignOpen

/-! # Lane S3: the layers 0 to 2, and layer 3 -/

namespace ShrincsGolfCandidate.S2795.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

section
variable {seed : BitVec 128} {lv3 : List (List Node)} {gd : GoodDigest} {msg : Node × Node} {F l : Nat}

theorem digs_lt {ds : List Nat} (hl : l < 4) (h : WotsOK l ds) (c : Nat) : ds.getD c 0 < htW l := by
  rw [List.getD_eq_getElem?_getD]
  rcases lt_or_ge c ds.length with hc | hc
  · rw [List.getElem?_eq_getElem hc]; exact h.2.1 _ (List.getElem_mem hc)
  · rw [List.getElem?_eq_none hc]; interval_cases l <;> decide

theorem strip_lt (hl : l < 4) (nd : Node) : (auth0Strip l nd).2 < 2 ^ 64 := by
  have := cT_bd hl; have := Nat.mod_lt nd.toNat this.1; unfold auth0Strip; dsimp only; omega

/-- The sibling leaf of layers 0 to 2. -/
theorem sib_run {s t : MachineState} {H : Nat} {co : List Nat} (hF : Fr F) (hl3 : l < 3) (h : ST s t seed lv3 gd msg F l H) (hpc : t.pc = hsP 56) (hcs : CoefAt t ADDR_COEF_B co) :
    SimRun signImage t (htLeafM l (htTree l gd.pos.nat) (gd.pos.leafAt l ^^^ 1) co []) 46010 (fun u r c =>
      u.pc = hsP 66 ∧ ST s u seed lv3 gd msg F l H ∧ CoefAt u ADDR_COEF_B co ∧ NodeRegs u .x10 .x11 .x12 r.1 ∧ r.1.toNat < CARRY_RADIX ∧ Cost c 44010 1200) := by
  have hl : l < 4 := by omega
  have hR : RODATA_LO = 0xfffb20 := rfl
  have hhi := hF.hi
  have hlo := hF.lo
  have hf8 := hF.f8
  have hlfN := (pos_nums gd.pos hl).1
  have hlf : gd.pos.leafAt l < 1024 := lt_of_lt_of_le hlfN (by interval_cases l <;> decide)
  have hxN : gd.pos.leafAt l ^^^ 1 < htN l := by
    have : htN l % 2 = 0 := by interval_cases l <;> decide
    rw [xor1_eq]; split_ifs <;> omega
  have hB : htL l * (htW l - 1) + 6 + htLeafExtra l ≤ 1200 := by interval_cases l <;> decide
  obtain ⟨t1, s1, p1, v1, v10, v11, v12, v13, v14, v15, v16, r1, m1⟩ := b5_run hpc hl hlf h.lr.x20 h.lr.x21 h.lr.x22 h.lr.x27 (h.mt hl)
  have g1 := h.eq hF hl (r1.mono (by decide)) m1
  have x2 : (t1.getReg .x2).toNat = F := by rw [g1.lr.x2, bv_ofNat_toNat_of_lt (by omega)]
  have c1 := coefB_frame (rs := []) (fun a _ => m1 a) hcs (by simp)
  refine srun s1 ((htLeaf_spec treeAt_SG t1 p1 l _ _ co [] ADDR_COEF_B 0 hl hxN (Or.inr rfl) c1 (fun c => by simp; interval_cases l <;> decide) (Or.inl rfl)
    (by unfold StackOK MEMORY_BYTES; rw [x2]; omega) v10 v11 v12 v13 v14 v15 v16).conseq le_rfl ?_) (by omega)
  rintro u r c ⟨⟨pu, ru, mu⟩, hn, hr, _, hc⟩ _
  rw [v1, ret_hsP (by decide)] at pu
  simp only [if_true, stk, x2] at mu
  refine ⟨pu, g1.mono hF hl (ru.mono (by decide)) mu ?_ (by rng; omega), coefB_frame mu c1 (by rng; omega), hn, hr, cost_mono (cost_pre hc) (by omega) hB⟩
  intro a ha; rw [wl] at ha; rngat ha; omega

/-- The tree of layers 0 to 2, and the rest of the layer. -/
theorem tree_run {s t : MachineState} {co ds : List Nat} {sib : Node} {ctr rem : Nat} (hF : Fr F) (hl : l < 3) (h : ST s t seed lv3 gd msg F l 0x100000) (hpc : t.pc = hsP 158)
    (hcs : CoefAt t ADDR_COEF_B co) (hsib : NodeAt t ADDR_AUTH0 sib) (hr : sib.toNat < CARRY_RADIX) (wd : WDigs t ds (htL l)) (ok : WotsOK l ds)
    (hct : t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l)) = BitVec.ofNat 64 ctr) (hrem : W2At t (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1))) rem) :
    SimRun signImage t (htTreeM seed l (htTree l gd.pos.nat) (some ⟨gd.pos.leafAt l ^^^ 1, co, sib⟩) ds) 62000173 (fun u r c =>
      LPost s gd.pos l F 60000173 910000 u (some ⟨ctr, rem, r.2.getD (gd.pos.leafAt l) [], authPath r.1 l (gd.pos.leafAt l), topPair r.1 l⟩) c) := by
  have hl4 : l < 4 := by omega
  have hR : RODATA_LO = 0xfffb20 := rfl
  have hhi := hF.hi
  have hlo := hF.lo
  have hf8 := hF.f8
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := off_nums hl4
  have hlfN := (pos_nums gd.pos hl4).1
  have hlf : gd.pos.leafAt l < 1024 := lt_of_lt_of_le hlfN (by interval_cases l <;> decide)
  have hxN : gd.pos.leafAt l ^^^ 1 < htN l := by
    have : htN l % 2 = 0 := by interval_cases l <;> decide
    rw [xor1_eq]; split_ifs <;> omega
  have hne : gd.pos.leafAt l ^^^ 1 ≠ gd.pos.leafAt l := by rw [xor1_eq]; split_ifs <;> omega
  have hL : htL l ≤ 22 := by interval_cases l <;> decide
  have hH : 64 * 2 ^ htHeight l ≤ 0x10000 := by interval_cases l <;> decide
  have hH2 : 2 ≤ htHeight l := by interval_cases l <;> decide
  have eM : (BitVec.ofNat 64 (RODATA_LO + 128 * l)).toNat = RODATA_LO + 128 * l := bv_ofNat_toNat_of_lt (by omega)
  obtain ⟨t1, s1, p1, v1, v10, v11, v12, v13, v14, v15, r1, m1⟩ := b10_run hpc hlf h.lr.x22
  have g1 := h.eq hF hl4 (r1.mono (by decide)) m1
  have M1 : MemEqOutside [] t t1 := fun a _ => m1 a
  have x2 : (t1.getReg .x2).toNat = F := by rw [g1.lr.x2, bv_ofNat_toNat_of_lt (by omega)]
  refine srun s1 (SimRun.then_steps_var (M := 166) (htTree_spec treeAt_SG t1 p1 seed l _ (some ⟨gd.pos.leafAt l ^^^ 1, co, sib⟩) (some (gd.pos.leafAt l)) ds ADDR_HT_HEAP _ hl4 (Or.inr rfl)
    (meta_of_ro g1.env.ro hl4) (by rw [eM]; omega) (by rw [x2, eM]; omega) (by rw [eM]; unfold MEMORY_BYTES; omega) g1.env.seed
    (by rintro p ⟨⟩; exact ⟨hxN, hr, node_frame (a := 0x1360) M1 hsib (by decide) (by simp), coefB_frame M1 hcs (by simp)⟩)
    (by rintro x ⟨⟩; exact ⟨hlfN, by rintro p ⟨⟩; exact hne, wdigs_frame M1 wd hL (by simp)⟩)
    (digs_lt hl4 ok) (by unfold StackOK MEMORY_BYTES; rw [x2]; omega) (v10.trans h.lr.x20) (v11.trans h.lr.x21) (v12.trans h.lr.x25) v13 v14 (v15.trans h.lr.x27)) ?_) (by omega)
  rintro t2 r c ⟨⟨p2, r2, m2⟩, hh, hch, hc⟩ _
  rw [v1, ret_hsP (by decide)] at p2
  simp only [reduceCtorEq, if_false, stk, x2, show ADDR_HT_HEAP.toNat = 0x100000 from rfl] at m2
  have g2 := g1.mono hF hl4 (r2.mono (by decide)) m2 (by intro a ha; rw [wl] at ha; rngat ha; omega) (by rng; omega)
  have top : ∀ i < 2, NodeAt t2 (BitVec.ofNat 64 (0x100040 + 32 * i)) ((r.1.getD (htHeight l - 1) []).getD i 0) := fun i hi => by
    have e1 : htHeight l - (htHeight l - 1) = 1 := by omega
    have := hh.mem (htHeight l - 1) (by omega) i (by rw [hh.len _ (by omega) (by omega), e1]; exact hi)
    rw [e1, show ADDR_HT_HEAP = BitVec.ofNat 64 0x100000 from rfl, bv_ofNat_add] at this
    rwa [show 0x100040 + 32 * i = 0x100000 + 32 * (2 ^ 1 + i) by omega]
  obtain ⟨t3, s3, p3, fm3, r3, m3⟩ := b11_run p2 hf8 (by omega) (by omega) g2.lr.x2 g2.lr.x25 (top 0 (by decide)) (top 1 (by decide))
  have m3' : MemEqOutside (wl gd.pos l F) t2 t3 := m3.mono (by intro a ha; rw [wl] at ha; rngat ha; omega)
  have g3 : ST s t3 seed lv3 gd (topPair r.1 l) F l 0x100000 :=
    ⟨g2.lr.keep (r3.mono (by decide)), g2.env.frame m3' (wl_free gd.pos hl4 hF.lo hF.hi), fm3, g2.regs.trans r3 (fun _ h => h) (by decide), g2.mem.trans m3'⟩
  have got : Got t3 l ctr rem (r.2.getD (gd.pos.leafAt l) []) := by
    refine ⟨?_, ?_, fun c hc => ?_⟩
    · rw [← hct, ctr_addr, fr m3 (by omega) (by rng; omega), fr m2 (by omega) (by rng; omega), m1]
    · exact w2_frame hl4 m3 (w2_frame hl4 m2 (w2_frame hl4 M1 hrem (by simp)) (by rng; omega)) (by rng; omega)
    · have e : slotA (1 + htChainOff l + c) = slotA (1 + htChainOff l) + 32 * c := by unfold slotA; ring
      exact node_frame m3 (hch _ rfl c hc) (by omega) (by rng; omega)
  obtain ⟨u, k, hk, s4, q1, q2, q3, q4, q5, q6⟩ := finish_run hF hl4 (by decide) (by decide) le_rfl g3 p3 (heap_frame (by decide) hh m3 (by rng; omega)) got
  exact ⟨13 + k, 13 + k, u, by omega, s3.trans s4, q1, q2, ⟨q3, q4, q5 _, fun _ => q6⟩, cost_mono (cost_pre (cost_add hc (cost_st _ _))) (by omega) le_rfl⟩

/-- Layers 0 to 2. -/
theorem low_run {s : MachineState} (hF : Fr F) (hl : l < 3) (hpc : s.pc = hsP 21) (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h20 : s.getReg .x20 = BitVec.ofNat 64 l)
    (henv : Env s seed lv3 gd) (hfm : FM s F msg) :
    SimRun signImage s (signLayerM seed lv3 gd.pos l msg) (htMaxCtr l * 48 + 62300000) (LPost s gd.pos l F (htMaxCtr l * 62 + 60300000) (htMaxCtr l + 912000)) := by
  have hl4 : l < 4 := by omega
  have hl3 : ¬ l = 3 := by omega
  have hR : RODATA_LO = 0xfffb20 := rfl
  have hhi := hF.hi
  have hlo := hF.lo
  have eF : (BitVec.ofNat 64 F).toNat = F := bv_ofNat_toNat_of_lt (by omega)
  obtain ⟨t1, s1, p1, g1, _⟩ := start_run hF hl4 hpc h2 h20 henv hfm
  rw [if_neg (by omega)] at p1
  obtain ⟨t2, s2, p2, v1, r2, m2⟩ := b4_run p1
  have g2 := g1.eq hF hl4 (r2.mono (by decide)) m2
  rw [signLayerM]
  simp only [if_neg hl3]
  obtain ⟨N, hN⟩ : ∃ N, N = htMaxCtr l := ⟨_, rfl⟩
  rw [← hN]
  refine srun (s1.trans s2) (sbind (m₂ := N * 48 + 62260000) (coef_run (by decide) hF hl4 g2 p2 v1) ?_ (by clear eF hR hhi hlo; omega)) (m := N * 48 + 62299900) (by clear eF hR hhi hlo; omega)
  rintro t3 co c3 ⟨p3, g3, _, _, hco, k3⟩
  refine sbind (m₂ := N * 48 + 62200000) (sib_run hF hl g3 p3 hco) ?_ (by clear eF hR hhi hlo; omega)
  rintro t4 ⟨sib, mid⟩ c4 ⟨p4, g4, hco4, hn4, hr4, k4⟩
  obtain ⟨t5, k, cy, hk, hcy, s5, p5, g5, gi, v18, v26, n5, w5, m5⟩ := prep_run hF hl4 g4 p4 hn4 hr4
  have hco5 := coefB_frame m5 hco4 (by unfold preR; rng; omega)
  have hf := found_run hF hl4 (strip_lt hl4 sib) g5 p5 gi v18 v26
  rw [← hN] at hf
  clear hN
  refine srun s5 (m := N * 48 + 62195000) (sbind (m₂ := 62000173) hf ?_ (by clear eF hR hhi hlo; omega)) (by clear eF hR hhi hlo; omega)
  rintro t6 res c6 ⟨g6, m6, k6, hres⟩
  cases res with
  | none => exact sdone (Steps.refl _) ⟨g6.regs, g6.mem, hres, cost_mono (cost_add (cost_st _ _) (cost_add k3 (cost_add k4 (cost_add (cost_st _ _) (cost_add k6 (cost_st 0 0)))))) (by clear eF hR hhi hlo; omega) (by clear eF hR hhi hlo; omega)⟩ (by clear eF hR hhi hlo; omega)
  | some x =>
    obtain ⟨ctr, ds⟩ := x
    obtain ⟨p6, ct6, wd, ok⟩ := hres
    rw [if_neg (by omega)] at p6
    unfold gR at m6
    rw [eF] at m6
    refine SimRun.conseq (m₁ := 62000173 + 0) (sbind (tree_run hF hl g6 p6 (coefB_frame m6 hco5 (by rng; omega)) (node_frame (a := 0x1360) m6 n5 (by decide) (by rng; omega)) hr4 wd ok ct6
      (w2_frame hl4 m6 w5 (by rng; omega))) (Q := fun u a c => LPost s gd.pos l F 60000173 910000 u a c) ?_ le_rfl) le_rfl ?_
    · rintro u ⟨lv, mids⟩ c h
      refine sdone (Steps.refl _) ⟨h.1, h.2.1, h.2.2.1, cost_mono (cost_add h.2.2.2 (cost_st 0 0)) (by clear eF hR hhi hlo; omega) (by clear eF hR hhi hlo; omega)⟩ le_rfl
    · rintro u a c ⟨q1, q2, q3, q4⟩ _
      exact ⟨q1, q2, q3, cost_mono (cost_add (cost_st _ _) (cost_add k3 (cost_add k4 (cost_add (cost_st _ _) (cost_add k6 q4))))) (by clear eF hR hhi hlo; omega) (by clear eF hR hhi hlo; omega)⟩

/-- Layer 3. -/
theorem top_run {s : MachineState} (hF : Fr F) (hpc : s.pc = hsP 21) (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h20 : s.getReg .x20 = BitVec.ofNat 64 3)
    (henv : Env s seed lv3 gd) (hfm : FM s F msg) :
    SimRun signImage s (signLayerM seed lv3 gd.pos 3 msg) (htMaxCtr 3 * 48 + 300000) (LPost s gd.pos 3 F (htMaxCtr 3 * 62 + 300000) (htMaxCtr 3 + 1000)) := by
  have hl4 : 3 < 4 := by decide
  have hR : RODATA_LO = 0xfffb20 := rfl
  have hhi := hF.hi
  have hlo := hF.lo
  have hf8 := hF.f8
  have eF : (BitVec.ofNat 64 F).toNat = F := bv_ofNat_toNat_of_lt (by omega)
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := off_nums hl4
  obtain ⟨hlfN, hsh, _⟩ := pos_nums gd.pos hl4
  have ht0 : htTree 3 gd.pos.nat = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le gd.pos.nat_lt (by decide))
  obtain ⟨t1, s1, p1, g1, _⟩ := start_run hF hl4 hpc h2 h20 henv hfm
  rw [if_pos rfl] at p1
  have hh1 : HeapAt t1 (BitVec.ofNat 64 0x50000) 3 lv3 := g1.env.lv
  have hj : 0 < htHeight 3 - shallow 3 (gd.pos.leafAt 3) := by have : htHeight 3 = 9 := rfl; omega
  obtain ⟨n1, n2, n3, _⟩ := path_node hl4 hlfN hh1 hj
  rw [pow_zero, Nat.div_one] at n1 n3
  obtain ⟨t2, s2, p2, nr, v25, r2, m2⟩ := b3_run p1 n3 g1.lr.x23 n1
  have g2 : ST s t2 seed lv3 gd msg F 3 0x50000 := by
    have e := g1.lr
    refine ⟨⟨(r2 _ (by decide)).trans e.x2, (r2 _ (by decide)).trans e.x20, (r2 _ (by decide)).trans e.x21, (r2 _ (by decide)).trans e.x22, (r2 _ (by decide)).trans e.x23,
      (r2 _ (by decide)).trans e.x24, v25, (r2 _ (by decide)).trans e.x27⟩, g1.env.frame (rs := []) (fun a _ => m2 a) (by simp), g1.fm.frame (rs := []) (fun a _ => m2 a) (by omega) (by simp),
      g1.regs.trans r2 (fun _ h => h) (by decide), fun a ha => (m2 a).trans (g1.mem a ha)⟩
  obtain ⟨t5, k, cy, hk, hcy, s5, p5, g5, gi, v18, v26, _, w5, _⟩ := prep_run hF hl4 g2 p2 nr n2
  rw [signLayerM]
  simp only [if_true]
  obtain ⟨N, hN⟩ : ∃ N, N = htMaxCtr 3 := ⟨_, rfl⟩
  rw [← hN]
  have hf := found_run hF hl4 (strip_lt hl4 _) g5 p5 gi v18 v26
  rw [← hN] at hf
  clear hN
  refine srun ((s1.trans s2).trans s5) (m := N * 48 + 299000) (sbind (m₂ := 80000) hf ?_ (by clear eF hR hhi hlo hf8 o1 o2 o3 o4 o5 o6 hj hsh hlfN n2 n3 ht0; omega)) (by clear eF hR hhi hlo hf8 o1 o2 o3 o4 o5 o6 hj hsh hlfN n2 n3 ht0; omega)
  rintro t6 res c6 ⟨g6, m6, k6, hres⟩
  cases res with
  | none => exact sdone (Steps.refl _) ⟨g6.regs, g6.mem, hres, cost_mono (cost_add (cost_st _ _) (cost_add k6 (cost_st 0 0))) (by clear eF hR hhi hlo hf8 o1 o2 o3 o4 o5 o6 hj hsh hlfN n2 n3 ht0; omega) (by clear eF hR hhi hlo hf8 o1 o2 o3 o4 o5 o6 hj hsh hlfN n2 n3 ht0; omega)⟩ (by clear eF hR hhi hlo hf8 o1 o2 o3 o4 o5 o6 hj hsh hlfN n2 n3 ht0; omega)
  | some x =>
    obtain ⟨ctr, ds⟩ := x
    obtain ⟨p6, ct6, wd, ok⟩ := hres
    rw [if_pos rfl] at p6
    unfold gR at m6
    rw [eF] at m6
    have w6 := w2_frame hl4 m6 w5 (by rng; omega)
    obtain ⟨t7, s7, p7, v1, r7, m7⟩ := b12_run p6
    have g7 := g6.eq hF hl4 (r7.mono (by decide)) m7
    have M7 : MemEqOutside [] t6 t7 := fun a _ => m7 a
    have hco := coef_run (by decide) hF hl4 g7 p7 v1
    rw [ht0] at hco
    refine srun s7 (m := 79000) (sbind (m₂ := 43000) hco ?_ (by clear eF hR hhi hlo hf8 o1 o2 o3 o4 o5 o6 hj hsh hlfN n2 n3 ht0; omega)) (by clear eF hR hhi hlo hf8 o1 o2 o3 o4 o5 o6 hj hsh hlfN n2 n3 ht0; omega)
    rintro t8 co c8 ⟨p8, g8, _, m8, hco8, k8⟩
    unfold coR at m8
    obtain ⟨t9, s9, p9, v1, v10, v11, r9, m9⟩ := b13_run p8 g8.lr.x27 (g8.mt hl4)
    have g9 := g8.eq hF hl4 (r9.mono (by decide)) m9
    have M9 : MemEqOutside [] t8 t9 := fun a _ => m9 a
    have x2 : (t9.getReg .x2).toNat = F := by rw [g9.lr.x2, eF]
    have hop := open_run t9 p9 (gd.pos.leafAt 3) co ds hlfN (coefB_frame M9 hco8 (by simp)) (digs_lt hl4 ok)
      (wdigs_frame M9 (wdigs_frame m8 (wdigs_frame M7 wd (by decide) (by simp)) (by decide) (by rng; omega)) (by decide) (by simp))
      (by unfold StackOK MEMORY_BYTES; rw [x2]; omega) (v10.trans g8.lr.x22) v11
    refine srun s9 (m := 42200) (sbind (m₂ := 160) hop ?_ (by clear eF hR hhi hlo hf8 o1 o2 o3 o4 o5 o6 hj hsh hlfN n2 n3 ht0; omega)) (by clear eF hR hhi hlo hf8 o1 o2 o3 o4 o5 o6 hj hsh hlfN n2 n3 ht0; omega)
    rintro t10 ch c10 ⟨⟨p10, r10, m10⟩, hch, k10⟩
    rw [v1, ret_hsP (by decide)] at p10
    simp only [stk, x2, show slotA 133 = slotA (1 + htChainOff (3 + 1)) from rfl] at m10
    have g10 := g9.mono hF hl4 (r10.mono (by decide)) m10 (by intro a ha; rw [wl] at ha; rngat ha; omega) (by rng; omega)
    have got : Got t10 3 ctr (auth0Strip 3 ((authPath lv3 3 (gd.pos.leafAt 3)).getD 0 0)).1 ch := by
      refine ⟨?_, ?_, hch⟩
      · rw [← ct6, ctr_addr, fr m10 (by decide) (by rng; omega), m9, fr m8 (by decide) (by rng; omega), m7]
      · exact w2_frame hl4 m10 (w2_frame hl4 M9 (w2_frame hl4 m8 (w2_frame hl4 M7 w6 (by simp)) (by rng; omega)) (by simp)) (by rng; omega)
    obtain ⟨u, k', hk', s11, q1, q2, q3, q4, q5, q6⟩ := finish_run hF hl4 (by decide) (by decide) (by decide) g10 p10 g10.env.lv got
    refine sdone s11 ⟨q1, q2, ⟨q3, q4, q5 _, fun h => absurd h (by decide)⟩, ?_⟩ (by clear eF hR hhi hlo hf8 o1 o2 o3 o4 o5 o6 hj hsh hlfN n2 n3 ht0; omega)
    exact cost_mono (cost_add (cost_st _ _) (cost_add k6 (cost_add (cost_st _ _) (cost_add k8 (cost_add (cost_st _ _) (cost_add k10 (cost_st _ _))))))) (by clear eF hR hhi hlo hf8 o1 o2 o3 o4 o5 o6 hj hsh hlfN n2 n3 ht0; omega) (by clear eF hR hhi hlo hf8 o1 o2 o3 o4 o5 o6 hj hsh hlfN n2 n3 ht0; omega)

end
end ShrincsGolfCandidate.S2795.Machine.HtS
