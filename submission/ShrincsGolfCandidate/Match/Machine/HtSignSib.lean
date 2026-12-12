import ShrincsGolfCandidate.Match.Machine.Hash
import ShrincsGolfCandidate.Match.Machine.HtSignBlk
import ShrincsGolfCandidate.Match.Machine.TreeAllAt
import ShrincsGolfCandidate.Match.Machine.TreeLeaf

/-! # the sibling leaf of a layer, words 28 to 87 of `ht_sign` -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.VmHybrid

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-- Registers that a part of a round may change while `LR` holds. -/
def pClob : List Reg := callerClob ++ [.x8, .x9, .x18, .x19, .x26]

theorem LR.keep {s t : MachineState} {F l i H : Nat} {p : HTPos} (h : LR s F l i H p) (hr : RegsPreserved pClob s t) : LR t F l i H p :=
  ⟨(hr _ (by decide)).trans h.x2, (hr _ (by decide)).trans h.x20, (hr _ (by decide)).trans h.x21, (hr _ (by decide)).trans h.x22, (hr _ (by decide)).trans h.x23,
    (hr _ (by decide)).trans h.x25, (hr _ (by decide)).trans h.x27⟩

theorem leaf_lt (p : HTPos) {l : Nat} (hl : l < 4) : p.leafAt l < 1024 := lt_of_lt_of_le (pos_nums p hl).1 (by interval_cases l <;> decide)

theorem Env.same {s t : MachineState} {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest} (h : Env s seed t3 gd) (hm : ∀ a, t.getMem a = s.getMem a) : Env t seed t3 gd :=
  h.frame (rs := []) (fun a _ => hm a) (by simp)

theorem Env.mt {s : MachineState} {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest} (h : Env s seed t3 gd) {l : Nat} (hl : l < 4) :
    MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l := metaV hl (meta_of_ro h.ro hl)

section
variable {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest} {F l H : Nat}

/-- Words 28 to 53, with `leaf_pos`. -/
theorem start_run {s : MachineState} (hl : l < 4) (hpc : s.pc = hsP 15) (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64) (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) (henv : Env s seed t3 gd) :
    ∃ t, SafeSteps coldSignImage s 30 30 t ∧ t.pc = (if l = 3 then hsP 38 else hsP 131) ∧ LR t F l l 0x100000 gd.pos ∧ RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨hlf, hsh, _⟩ := pos_nums gd.pos hl
  obtain ⟨t1, s1, p1, v1, v10, v11, v21, v22, v27, r1, m1⟩ := b1_run hl hpc hgp htp h20 (henv.mt hl) henv.gd
  obtain ⟨t2, s2, v10', v11', p2, r2, m2⟩ := leafPos_spec_safe (codeAt_cold codeAt_SG_leaf_pos) t1 p1 l _ hl hlf v10 v11
  rw [v1, ret_hsP (by decide)] at p2
  have m2' : ∀ a, t2.getMem a = s.getMem a := fun a => (m2 a (by simp)).trans (m1 a)
  obtain ⟨t3, s3, p3, v23, v24, v25, r3, m3⟩ := b2_run hl p2 (by rw [r2 _ (by decide), r1 _ (by decide), h20]) ((r2 _ (by decide)).trans v27) ((henv.same m2').mt hl) hsh v10' v11'
  refine ⟨t3, (s1.trans s2).trans s3, p3, ⟨?_, ?_, ?_, ?_, v23, v25, ?_⟩, (r1.trans r2 (c := allClob) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide), fun a => (m3 a).trans (m2' a)⟩
  · rw [r3 _ (by decide), r2 _ (by decide), r1 _ (by decide), h2]
  · rw [r3 _ (by decide), r2 _ (by decide), r1 _ (by decide), h20]
  · rw [r3 _ (by decide), r2 _ (by decide), v21]
  · rw [r3 _ (by decide), r2 _ (by decide), v22]
  · rw [r3 _ (by decide), r2 _ (by decide), v27]

/-- `hs_coefs`: the coefficients of the group of the leaf, to `dst`. -/
def coR (F d : Nat) : List (Nat × Nat) := [(0x1000, 0x1040), (0x4000, 0x40a0), (d, d + 296), (F - 80, F)]

theorem coef_run {t : MachineState} {i : Nat} {dst : Word} (hi : i < 1000) (hF : Fr F) (hl : l < 4) (hd : CBuf dst) (h : LR t F l l H gd.pos) (henv : Env t seed t3 gd) (hpc : t.pc = SG_PC_hs_coefs)
    (hgp : t.getReg .x3 = 0x1000#64) (h1 : t.getReg .x1 = hsP i) (h14 : t.getReg .x14 = dst) :
    HybridSimRun t (coefsM seed l (htTree l gd.pos.nat) (gd.pos.leafAt l / 4)) 87200 (fun u cs c =>
      u.pc = hsP i ∧ RegsPreserved callerClob t u ∧ MemEqOutside (coR F dst.toNat) t u ∧ CoefAt u dst cs ∧ Cost c 96200 5) := by
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  have hf8 := hF.f8
  have hlfN := (pos_nums gd.pos hl).1
  obtain ⟨t1, s1, p1, v10, v11, v12, v13, r1, m1⟩ := b8_run hpc hl (leaf_lt gd.pos hl) h.x20 h.x21 h.x22 h.x27 (henv.mt hl)
  have x2 : (t1.getReg .x2).toNat = F := by rw [r1 _ (by decide), h.x2, bv_ofNat_toNat_of_lt (by omega)]
  refine srun s1 ((coefs_hybrid t1 p1 seed l _ _ dst hl (by unfold nGrps; omega) hd (by unfold MEMORY_BYTES; rw [x2]; omega) ((r1 .x3 (by decide)).trans hgp) (henv.same m1).seed
    v10 v11 v12 v13 ((r1 _ (by decide)).trans h14)).conseq le_rfl ?_) (by omega)
  rintro u cs c ⟨⟨pu, ru, mu⟩, hcs, hc⟩ _
  rw [r1 _ (by decide), h1, ret_hsP hi] at pu
  rw [stk, x2] at mu
  exact ⟨pu, r1.trans ru (by decide) (fun _ h => h), fun a ha => (mu a ha).trans (m1 a), hcs, cost_mono (cost_pre hc) (by omega) le_rfl⟩

/-- `hs_leaf` part 2 (`SG_PC_hs_leaf + 20`), with `ht_leaf`. -/
theorem leaf_run {t : MachineState} {co : List Nat} (hF : Fr F) (hl3 : l < 3) (h2 : t.getReg .x2 = BitVec.ofNat 64 (F - 16))
    (h20 : t.getReg .x20 = BitVec.ofNat 64 l) (h21 : t.getReg .x21 = BitVec.ofNat 64 (htTree l gd.pos.nat))
    (h22 : t.getReg .x22 = BitVec.ofNat 64 (gd.pos.leafAt l)) (h27 : t.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * l))
    (henv : Env t seed t3 gd) (hpc : t.pc = SG_PC_hs_leaf + 20#64) (hgp : t.getReg .x3 = 0x1000#64)
    (hra : t.getMem (BitVec.ofNat 64 (F - 16)) = hsP 59) (hcs : CoefAt t 0x4700#64 co) :
    HybridSimRun t (htLeafM l (htTree l gd.pos.nat) (gd.pos.leafAt l ^^^ 1) co []) 75500 (fun u r c =>
      u.pc = hsP 59 ∧ u.getReg .x2 = BitVec.ofNat 64 F ∧ RegsPreserved (.x2 :: callerClob) t u ∧
        MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (F - 160, F)] t u ∧ NodeRegs u .x10 .x11 .x12 r.1 ∧ InLeaf l r.1 ∧
        Cost c 82700 (htL l * (htW l - 1) + 2)) := by
  have hl : l < 4 := by omega
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  have hf8 := hF.f8
  have hxN : gd.pos.leafAt l ^^^ 1 < htN l := (sib_ok l (by omega) _ (pos_nums gd.pos hl).1).2.1
  obtain ⟨t1, s1, p1, v1, v2, v10, v11, v12, v13, v14, v15, v16, r1, m1⟩ :=
    hl2_run hpc hl (leaf_lt gd.pos hl) hf8 (by omega) (by omega) h2 h20 h21 h22 h27 (henv.mt hl) hra
  have x2 : (t1.getReg .x2).toNat = F := by rw [v2, bv_ofNat_toNat_of_lt (by omega)]
  refine srun s1 ((htLeaf_hybrid t1 p1 l _ _ co [] 0x4700#64 0 hl hxN (Or.inr (Or.inr rfl)) (coef_frame (a := 0x4700) (rs := []) (fun a _ => m1 a) hcs (by decide) (by simp))
    (fun c => by simp; interval_cases l <;> decide) (Or.inl rfl) (by unfold MEMORY_BYTES; rw [x2]; omega) ((r1 .x3 (by decide)).trans hgp) v10 v11 v12 v13 v14 v15 v16).conseq le_rfl ?_) (by omega)
  rintro u r c ⟨⟨pu, ru, mu⟩, hn, hr, _, hc⟩ _
  rw [v1, ret_hsP (by decide)] at pu
  simp only [if_true, stk, x2] at mu
  exact ⟨pu, (ru _ (by decide)).trans v2, r1.trans ru (by decide) (by decide), fun a ha => by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [mu a (by rng; omega), m1], hn, hr, cost_mono (cost_pre hc) (by omega) (by omega)⟩

theorem node_val {nd : Node} (h : InMerkle nd) : (nodeLo0 nd).toNat + (nodeLo1 nd).toNat * 2 ^ 64 = nd.toNat := by
  simp only [nodeLo0, nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  simp only [InMerkle, MERKLE_RADIX, HI_A] at h
  omega

theorem cT_bd (hl : l < 4) : 0 < htCarryT l ∧ htCarryT l < 2 ^ 63 := by interval_cases l <;> decide

/-- Words 75 to 87, with the division. -/
theorem carry_run {t : MachineState} {up : Pre} (hF : Fr F) (hl : l < 4) (h : LR t F l l (topH l) gd.pos) (henv : Env t seed t3 gd) (hpc : t.pc = hsP 59) (hgp : t.getReg .x3 = 0x1000#64) (hn : NodeRegs t .x10 .x11 .x12 up.nd)
    (hr : InLeaf l up.nd) (hlf : up.lf = gd.pos.leafAt l ^^^ 1) (hco : l < 3 → CoefAt t 0x4700#64 up.coefs) :
    HybridSimRun t (pure ()) 1100 (fun u _ c => u.pc = (if l = 0 then hsP 110 else hsP 70) ∧ Sib u gd.pos F l up ∧ u.getReg .x8 = BitVec.ofNat 64 (auth0Strip l up.nd).2 ∧
      RegsPreserved pClob t u ∧ MemEqOutside [(0x10a0 + 16 * l, 0x10a0 + 16 * l + 16), (F + 168, F + 192)] t u ∧ Cost c 1100 0) := by
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  obtain ⟨cT0, cT1⟩ := cT_bd hl
  obtain ⟨t1, s1, p1, n1, r1, m1⟩ := b6_run hpc hF.f8 (by dsimp only [VmSafe.VM_HI]; omega) (by omega) h.x2 hn
  have mv : MetaV t1 (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l := (henv.frame m1 (by
    have hR : RO_R0 = 0xffe4f0 ∨ True := Or.inr trivial
    rng; unfold Free; simp only; omega)).mt hl
  obtain ⟨t2, s2, p2, v1, v12, r2, m2⟩ := b6a_run p1 hl ((r1 _ (by decide)).trans h.x27) mv
  have hdiv := divmod_hybrid t2 p2 (nodeLo0 up.nd) (nodeLo1 up.nd) (htCarryT l) cT0 cT1
    (by rw [r2 _ (by decide), r1 _ (by decide), hn.1]) (by rw [r2 _ (by decide), r1 _ (by decide), hn.2.1]) v12
  refine srun (s1.trans s2) (m := 950) ((HybridSimRun.then_steps_var (M := 6) hdiv ?_).conseq (by omega) (fun _ _ _ h _ => h)) (by omega)
  rintro t3 _ c3 ⟨p3, v10, v11, w12, r3, m3, hc3⟩ _
  rw [v1, ret_hsP (by decide)] at p3
  rw [node_val hr.inMerkle] at v10 v11 w12
  have R3 : RegsPreserved pClob t t3 := (r1.trans r2 (c := pClob) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)
  obtain ⟨t4, s4, p4, v8, c0, c1, r4, m4⟩ := b7_run p3 ((R3 .x3 (by decide)).trans hgp) hl (h.keep R3).x20
  have R : RegsPreserved pClob t t4 := R3.trans r4 (fun _ h => h) (by decide)
  have M : MemEqOutside [(0x10a0 + 16 * l, 0x10a0 + 16 * l + 16), (F + 168, F + 192)] t t4 := fun a ha => by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m4 a (by rng; omega), m3, m2, m1 a (by rng; omega)]
  have e16 : ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1)) = BitVec.ofNat 64 (0x10a0 + 16 * l) := by
    rw [show ADDR_CARRY = BitVec.ofNat 64 0x1090 from rfl, bv_ofNat_add]; congr 1; omega
  refine ⟨6, 6, t4, le_rfl, s4, p4, ⟨h.keep R, hlf, hr, ?_, fun h3 => coef_frame (a := 0x4700) M (hco h3) (by decide) (by rng; omega), ⟨?_, ?_⟩⟩, ?_, R, M,
    cost_mono (cost_pre (cost_add hc3 (cost_st _ _))) (by omega) le_rfl⟩
  · exact node_frame m4 (node_frame (rs := []) (fun a _ => (m3 a).trans (m2 a)) n1 (by omega) (by simp)) (by omega) (by rng; omega)
  · rw [e16, c0, v10]
    apply BitVec.eq_of_toNat_eq; simp [auth0Strip]
  · rw [e16, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, c1, v11]; rfl
  · rw [v8, w12]; rfl
end

theorem sib_spec : SibSpec := by
  intro s seed t3 gd F l hF hl0 hl hpc hgp htp h2 h20 henv
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  have hlfN := (pos_nums gd.pos hl).1
  obtain ⟨hsb, hxN, hsx⟩ := sib_ok l hl _ hlfN
  obtain ⟨t1, s1, p1, lr1, r1, m1⟩ := start_run hl hpc hgp htp h2 h20 henv
  have E1 := henv.same m1
  have idp : ∀ r ∈ pClob, r ∈ allClob := by decide
  unfold sibM sibBl sibR
  by_cases h3 : l = 3
  · subst h3
    rw [if_pos rfl] at p1
    simp only [if_true]
    have hL := E1.top.leaves
    have n1 : NodeAt t1 (BitVec.ofNat 64 (0x50000 + 32 * (lfN 3 (gd.pos.leafAt 3) ^^^ 1))) (t3.nds.getD (gd.pos.leafAt 3 ^^^ 1) 0) := by
      have := hL.mem _ hxN
      rw [← hsx, BitVec.ofNat_add]; exact this
    have n2 : InLeaf 3 (t3.nds.getD (gd.pos.leafAt 3 ^^^ 1) 0) := by
      rw [List.getD_eq_getElem _ _ (by rw [hL.len]; exact hxN)]; exact hL.lt _ (List.getElem_mem _)
    have n3 : lfN 3 (gd.pos.leafAt 3) < 2048 := lt_of_lt_of_le (lfN_lt 3 hl _ hlfN).1 (by decide)
    have ha : (authPath 3 (gd.pos.leafAt 3) t3.nds t3.pair).1.getD 0 0 = t3.nds.getD (gd.pos.leafAt 3 ^^^ 1) 0 := by rw [authPath, hsb]; rfl
    rw [← ha] at n1 n2
    generalize (authPath 3 (gd.pos.leafAt 3) t3.nds t3.pair).1.getD 0 0 = nd at *
    obtain ⟨t2, s2, p2, nr, v25, r2, m2⟩ := b3_run p1 n3 lr1.x23 n1
    have lr2 : LR t2 F 3 3 (topH 3) gd.pos := ⟨(r2 _ (by decide)).trans lr1.x2, (r2 _ (by decide)).trans lr1.x20, (r2 _ (by decide)).trans lr1.x21, (r2 _ (by decide)).trans lr1.x22,
      (r2 _ (by decide)).trans lr1.x23, v25, (r2 _ (by decide)).trans lr1.x27⟩
    have hc := carry_run (up := ⟨gd.pos.leafAt 3 ^^^ 1, [], nd⟩) hF hl lr2 (E1.same m2) p2 ((r2 .x3 (by decide)).trans ((r1 .x3 (by decide)).trans hgp)) nr n2 rfl (fun h => absurd h (by decide))
    have hc' := hc.map (fun _ => (⟨gd.pos.leafAt 3 ^^^ 1, [], nd⟩ : Pre))
    rw [map_pure] at hc'
    refine srun (s1.trans s2) (hc'.conseq le_rfl ?_) (by decide)
    rintro u _ c ⟨_, ⟨p3, sb, v8, r3, m3, k3⟩, rfl⟩ _
    refine ⟨p3, sb, v8, fun _ => rfl, (r1.trans r2 (c := allClob) (fun _ h => h) (by decide)).trans r3 (fun _ h => h) idp, fun a ha => ?_, cost_mono (cost_pre k3) (by omega) le_rfl⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m3 a (by rng; omega), m2, m1]
  · have hl3 : l < 3 := by omega
    rw [if_neg h3] at p1
    simp only [if_neg h3]
    have eH : topH l = 0x100000 := if_neg h3
    obtain ⟨ta, sa, pa, rA, ma⟩ := bL_run p1 hl lr1.x20
    rw [if_neg (by omega)] at pa
    obtain ⟨tb, sb, pb, rJ, mb⟩ := bJ_run pa
    obtain ⟨t2a, s2a, p2a, v1a, r2a, m2a⟩ := b4_run pb
    obtain ⟨t2, s2b, p2, v1, v2, v14, hra2, r2b, m2b⟩ := hl1_run p2a hF.f8 (by omega) (by omega)
      ((r2a _ (by decide)).trans ((rJ _ (by simp)).trans ((rA _ (by simp)).trans lr1.x2)))
    rw [v1a] at hra2
    have r2 : RegsPreserved [.x1, .x2, .x14] t1 t2 := fun r hr =>
      (r2b r hr).trans ((r2a r (by revert hr; cases r <;> decide)).trans ((rJ r (by simp)).trans (rA r (by simp))))
    have m2 : MemEqOutside [(F - 16, F - 8)] t1 t2 := fun a ha => by
      rw [m2b a ha, m2a, mb, ma]
    have E2 := E1.frame m2 (by rng; unfold Free; simp only; omega)
    have gp2 : t2.getReg .x3 = 0x1000#64 := (r2 .x3 (by decide)).trans ((r1 .x3 (by decide)).trans hgp)
    have t2_20 : t2.getReg .x20 = BitVec.ofNat 64 l := (r2 _ (by decide)).trans lr1.x20
    have t2_21 : t2.getReg .x21 = BitVec.ofNat 64 (htTree l gd.pos.nat) := (r2 _ (by decide)).trans lr1.x21
    have t2_22 : t2.getReg .x22 = BitVec.ofNat 64 (gd.pos.leafAt l) := (r2 _ (by decide)).trans lr1.x22
    have t2_27 : t2.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * l) := (r2 _ (by decide)).trans lr1.x27
    obtain ⟨t3, s3, p3, c10, c11, c12, c13, r3, m3⟩ := b8_run p2 hl (leaf_lt gd.pos hl) t2_20 t2_21 t2_22 t2_27 (E2.mt hl)
    have hf8 := hF.f8
    have x2t3 : (t3.getReg .x2).toNat = F - 16 := by rw [r3 _ (by decide), v2, bv_ofNat_toNat_of_lt (by omega)]
    have C := coefs_hybrid t3 p3 seed l _ _ 0x4700#64 hl (by unfold nGrps; omega) (Or.inr (Or.inr rfl))
      (by unfold MEMORY_BYTES; rw [x2t3]; omega) ((r3 .x3 (by decide)).trans gp2) (E2.same m3).seed c10 c11 c12 c13 ((r3 _ (by decide)).trans v14)
    refine srun ((((s1.trans sa).trans sb).trans (s2a.trans s2b)).trans s3) (m := 180000) (sbind (m₂ := 85000) C ?_ (by decide)) (by decide)
    rintro t4 co c4 ⟨⟨p4, r4, m4⟩, hco, k4⟩
    rw [r3 _ (by decide), v1, show (SG_PC_hs_leaf + 20#64) &&& ~~~1#64 = SG_PC_hs_leaf + 20#64 by decide] at p4
    rw [stk, x2t3, show (0x4700#64 : Word).toNat = 0x4700 from rfl] at m4
    have E4 := (E2.same m3).frame m4 (by rng; unfold Free; simp only; omega)
    have r34 : RegsPreserved callerClob t2 t4 := r3.trans r4 (by decide) (fun _ h => h)
    have hra4 : t4.getMem (BitVec.ofNat 64 (F - 16)) = hsP 59 := by
      rw [m4 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; rng; omega), m3, hra2]
    refine sbind (m₂ := 1500) (leaf_run hF hl3 ((r34 _ (by decide)).trans v2) ((r34 _ (by decide)).trans t2_20)
      ((r34 _ (by decide)).trans t2_21) ((r34 _ (by decide)).trans t2_22) ((r34 _ (by decide)).trans t2_27) E4 p4
      ((r34 .x3 (by decide)).trans gp2) hra4 hco) ?_ (by decide)
    rintro t5 ⟨nd, mid⟩ c5 ⟨p5, t5_2, r5, m5, n5, q5, k5⟩
    have E5 := E4.frame m5 (by rng; unfold Free; simp only; omega)
    have lr5 : LR t5 F l l (topH l) gd.pos := by
      rw [eH]
      exact ⟨t5_2, (r5 _ (by decide)).trans ((r34 _ (by decide)).trans t2_20),
        (r5 _ (by decide)).trans ((r34 _ (by decide)).trans t2_21),
        (r5 _ (by decide)).trans ((r34 _ (by decide)).trans t2_22),
        (r5 _ (by decide)).trans ((r34 _ (by decide)).trans ((r2 _ (by decide)).trans lr1.x23)),
        (r5 _ (by decide)).trans ((r34 _ (by decide)).trans ((r2 _ (by decide)).trans lr1.x25)),
        (r5 _ (by decide)).trans ((r34 _ (by decide)).trans t2_27)⟩
    have hcar := carry_run (up := ⟨gd.pos.leafAt l ^^^ 1, co, nd⟩) hF hl lr5 E5 p5 ((r5 .x3 (by decide)).trans ((r34 .x3 (by decide)).trans gp2)) n5 q5 rfl
      (fun _ => coef_frame (a := 0x4700) m5 hco (by decide) (by rng; omega))
    have hcar' := hcar.map (fun _ => (⟨gd.pos.leafAt l ^^^ 1, co, nd⟩ : Pre))
    rw [map_pure] at hcar'
    refine hcar'.conseq (by decide) ?_
    rintro u _ c6 ⟨_, ⟨p6, sb, v8, r6, m6, k6⟩, rfl⟩ _
    have R : RegsPreserved allClob s u := by
      intro r hr
      by_cases h2r : r = .x2
      · subst h2r; rw [r6 .x2 (by decide), t5_2, h2.symm]
      · rw [r6 r (by revert hr; cases r <;> decide), r5 r (by revert hr h2r; cases r <;> decide),
          r34 r (by revert hr; cases r <;> decide), r2 r (by revert hr h2r; cases r <;> decide), r1 r hr]
    refine ⟨p6, sb, v8, fun h => absurd h h3, R, fun a ha => ?_, cost_mono (cost_add (cost_st _ _) (cost_add k4 (cost_add k5 k6))) (by omega) (by omega)⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m6 a (by rng; omega), m5 a (by rng; omega), m4 a (by rng; omega), m3, m2 a (by rng; omega), m1]

/-- **Round 0**: the sibling leaf of layer 0 is read from `ADDR_AUTH0`, where `hs_pre0` put it. -/
theorem sib0_spec : Sib0Spec := by
  intro s seed t3 gd F up hF hpc hgp htp h2 h20 henv hlf hmer hnd hco
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  obtain ⟨t1, s1, p1, lr1, r1, m1⟩ := start_run (l := 0) (by decide) hpc hgp htp h2 h20 henv
  rw [if_neg (by decide)] at p1
  obtain ⟨ta, sa, pa, ra, ma⟩ := bL_run p1 (by decide) lr1.x20
  rw [if_pos rfl] at pa
  have mA : ∀ a, ta.getMem a = s.getMem a := fun a => (ma a).trans (m1 a)
  obtain ⟨t2, s2, p2, nr, r2, m2⟩ := bA_run (nd := up.nd) pa ((ra .x3 (by decide)).trans ((r1 .x3 (by decide)).trans hgp)) (node_frame (a := 0x1360) (rs := []) (fun a _ => mA a) hnd (by decide) (by simp))
  have mB : ∀ a, t2.getMem a = s.getMem a := fun a => (m2 a).trans (mA a)
  have rB : RegsPreserved pClob t1 t2 := ra.trans r2 (by decide) (by decide)
  have lr2 : LR t2 F 0 0 (topH 0) gd.pos := lr1.keep rB
  have hc := carry_run hF (by decide) lr2 (henv.same mB) p2 ((rB .x3 (by decide)).trans ((r1 .x3 (by decide)).trans hgp)) nr hmer hlf
    (fun _ => coef_frame (a := 0x4700) (rs := []) (fun a _ => mB a) hco (by decide) (by simp))
  refine srun (s1.trans (sa.trans s2)) (hc.conseq le_rfl ?_) (by decide)
  rintro u _ c3 ⟨p3, sb, v8, r3, m3, k3⟩ _
  rw [if_pos rfl] at p3
  refine ⟨p3, sb, v8, r1.trans (rB.trans r3 (c := pClob) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (by decide), fun a ha => ?_, cost_mono (cost_pre k3) (by omega) le_rfl⟩
  unfold sib0R at ha
  rw [m3 a (by rngat ha; omega), mB]

end ShrincsGolfCandidate.S2769.Machine.HtS

section -- folded ShrincsGolfCandidate.Match.Machine.HtSignCtr
/-! # round 0 of `ht_sign` (2,760): the message call of the accepted pair once more, words 130 to 151 and 202 to 206 -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.VmHybrid

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

shrincs_block c1 := symRun {} (hsC 110 9) (hsP 110) 60
shrincs_block c2 := symRun {} (hsC 129 2) (hsP 129) 60
shrincs_block b9 := symRun {} (hsC 137 3) (hsP 137) 60

/-- Words 110 to 124 (via `hdr_go`): the input of the message call of layer 0, counter 0, and `hash64_go`. -/
theorem c1_run {s : MachineState} {tree lf F : Nat} {msg : Node × Node} (hpc : s.pc = hsP 110) (hgp : s.getReg .x3 = 0x1000#64) (hlf : lf < 1024) (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hF : F + 224 ≤ 2 ^ 24)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h20 : s.getReg .x20 = BitVec.ofNat 64 0) (h21 : s.getReg .x21 = BitVec.ofNat 64 tree) (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (hm : FM s F msg)
    (ka : InMerkle msg.1) (kb : InMerkle msg.2) :
    ∃ t, SafeSteps coldSignImage s 16 16 t ∧ t.pc = SG_PC_hash_merge_m + 40#64 ∧ t.getReg .x1 = hsP 129 ∧
      (∀ j < 6, t.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) = if j = 0 then BitVec.ofNat 64 (TAG_H_WOTS + (0 % 16) * 2 ^ 8 + (lf % 4096) * 2 ^ 12 + (0 % 2 ^ 24) * 2 ^ 24 +
          nodeHiBit msg.1 * 2 ^ 48 + nodeHiBit msg.2 * 2 ^ 49)
        else if j = 1 then BitVec.ofNat 64 tree else if j = 2 then nodeLo0 msg.1 else if j = 3 then nodeLo1 msg.1 else if j = 4 then nodeLo0 msg.2 else nodeLo1 msg.2) ∧
      RegsPreserved [.x1, .x6, .x7, .x29, .x30] s t ∧ MemEqOutside [(0x1000, 0x1030)] s t := by
  have ew : TAG_H_WOTS + (0 % 16) * 2 ^ 8 + (lf % 4096) * 2 ^ 12 + (0 % 2 ^ 24) * 2 ^ 24 + nodeHiBit msg.1 * 2 ^ 48 + nodeHiBit msg.2 * 2 ^ 49 = 4 + 0 * 2 ^ 8 + lf * 2 ^ 12 := by
    rw [merkle_hiBit_zero ka, merkle_hiBit_zero kb, Nat.mod_eq_of_lt (by omega : lf < 4096)]; unfold TAG_H_WOTS; omega
  have s1 : SafeSteps coldSignImage s 9 9 (c1.res.toState s) := hs_steps 110 9 c1 (by decide) s hpc (by
    ev [c1.res, hgp, h2]
    dsimp only [VM_HI] at hFlo
    exact ⟨by decide, by decide, by decide, by decide, accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩)
  have p1 : (c1.res.toState s).pc = SG_PC_hs_again + 44#64 := by simp only [Result.toState_pc, c1.res, E.eval]; decide
  have u1 : (c1.res.toState s).getReg .x1 = hsP 129 := by simp only [Result.toState_getReg, RegFile.get, c1.res, E.eval]; decide
  have r1 : RegsPreserved [.x1, .x6, .x7, .x29, .x30] s (c1.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : MemEqOutside [(0x1010, 0x1030)] s (c1.res.toState s) := memOne (by decide) fun x hx => by
    have k : ∀ n : Nat, 0x1010 ≤ n → n < 0x1030 → x ≠ BitVec.ofNat 64 n := hx
    ev [c1.res, hgp, h2]; simp [k]
  have w2 : (c1.res.toState s).getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * 2)) = nodeLo0 msg.1 := by ev [c1.res, hgp, h2, hm.a0, ADDR_HBUF]; simp
  have w3 : (c1.res.toState s).getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * 3)) = nodeLo1 msg.1 := by ev [c1.res, hgp, h2, hm.a1, ADDR_HBUF]; simp
  have w4 : (c1.res.toState s).getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * 4)) = nodeLo0 msg.2 := by ev [c1.res, hgp, h2, hm.b0, ADDR_HBUF]; simp
  have w5 : (c1.res.toState s).getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * 5)) = nodeLo1 msg.2 := by ev [c1.res, hgp, h2, hm.b1, ADDR_HBUF]; simp
  obtain ⟨t, s2, p2, o0, o1, r2, m2⟩ := hdrGo_run p1 ((r1 .x3 (by decide)).trans hgp) (by decide) hlf
    ((r1 _ (by decide)).trans h20) ((r1 _ (by decide)).trans h21) ((r1 _ (by decide)).trans h22)
  refine ⟨t, s1.trans s2, p2, (r2 _ (by decide)).trans u1, fun j hj => ?_, r1.trans r2 (fun _ h => h) (by decide), fun x hx => ?_⟩
  · rw [ew]
    interval_cases j
    · exact o0
    · exact o1
    · rw [m2 _ (by rng; decide)]; exact w2
    · rw [m2 _ (by rng; decide)]; exact w3
    · rw [m2 _ (by rng; decide)]; exact w4
    · rw [m2 _ (by rng; decide)]; exact w5
  · rngat hx; rw [m2 x (by rng; omega), m1 x (by rng; omega)]

theorem b9_run {s : MachineState} (hpc : s.pc = hsP 137) (hgp : s.getReg .x3 = 0x1000#64) (h20 : s.getReg .x20 = BitVec.ofNat 64 0) :
    ∃ t, SafeSteps coldSignImage s 3 3 t ∧ t.pc = hsP 140 ∧ t.getMem (BitVec.ofNat 64 0x1070) = s.getReg .x18 ∧ RegsPreserved [.x5, .x6] s t ∧ MemEqOutside [(0x1070, 0x1078)] s t := by
  have e4 := shlN (a := 0) (k := 3) (by decide) (by decide)
  refine ⟨_, hs_steps 137 3 b9 (by decide) s hpc ?_, by simp only [Result.toState_pc, b9.res, E.eval]; decide, ?_, SymState.regsPreserved rfl s _, memOne (by decide) fun a ha => ?_⟩
  all_goals ev [b9.res, hgp, h20, sh3, e4, Nat.zero_mul, Nat.zero_add]
  · exact accN0 (by decide) (by decide)
  · exact if_pos trivial
  · rw [if_neg (ha _ (by decide) (by decide))]

/-- **Round 0**: the call, then the counter 0 to `ADDR_CTRS`. -/
theorem ag0_spec : Ag0Spec := by
  intro s gd msg F up ds hF hpc hgp hfm ka kb sb hwd hlt
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  have hf8 := hF.f8
  have hlf := leaf_lt gd.pos (l := 0) (by decide)
  obtain ⟨u, s1, p1, u1, hw, r1, m1⟩ := c1_run hpc hgp hlf hf8 (by dsimp only [VM_HI]; omega) (by omega) sb.lr.x2 sb.lr.x20 sb.lr.x21 sb.lr.x22 hfm ka kb
  let w : Nat → Word := fun j => if j = 0 then BitVec.ofNat 64 (TAG_H_WOTS + (0 % 16) * 2 ^ 8 + (gd.pos.leafAt 0 % 4096) * 2 ^ 12 + (0 % 2 ^ 24) * 2 ^ 24 +
      nodeHiBit msg.1 * 2 ^ 48 + nodeHiBit msg.2 * 2 ^ 49)
    else if j = 1 then BitVec.ofNat 64 (htTree 0 gd.pos.nat) else if j = 2 then nodeLo0 msg.1 else if j = 3 then nodeLo1 msg.1 else if j = 4 then nodeLo0 msg.2 else if j = 5 then nodeLo1 msg.2 else 0
  have hh := hdrPadHash_hybrid u p1 ((r1 .x3 (by decide)).trans hgp) w (fun j hj => by
    rw [hw j hj]; dsimp only [w]; interval_cases j <;> rfl)
  have hq : mkQuery 1 le_rfl (fun j => if j < 6 then w j else 0) = wireHWots 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) 0 msg.1 msg.2 := by
    unfold wireHWots; congr 1; funext j
    by_cases hj : j < 6
    · rw [if_pos hj]
    · rw [if_neg hj, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rw [hq] at hh
  have q := hh.map fun _ => ()
  rw [map_eq_bind_pure_comp] at q
  unfold againS0
  refine srun (m := 190) s1 ?_ (by omega)
  refine (q.then_steps_var (M := 5) ?_).conseq (by omega) (fun _ _ _ h _ => h)
  rintro z _ _ ⟨ans, ⟨hzp, hzr, hwo, hzc⟩, rfl⟩ _
  rw [u1, ret_hsP (by decide)] at hzp
  have s2 : SafeSteps coldSignImage z 2 2 (c2.res.toState z) := hs_steps 129 2 c2 (by decide) z hzp (by simp [Result.obligsSafe, c2.res, Oblig.allSafe])
  have p2 : (c2.res.toState z).pc = hsP 137 := by simp only [Result.toState_pc, c2.res, E.eval]; decide
  have v18 : (c2.res.toState z).getReg .x18 = 0#64 := rfl
  have r2 : RegsPreserved [.x18] z (c2.res.toState z) := SymState.regsPreserved rfl z _
  have m2 : ∀ x, (c2.res.toState z).getMem x = z.getMem x := SymState.memEq_of_nil rfl z _
  generalize c2.res.toState z = w' at *
  have R1 : RegsPreserved pClob s w' := (r1.trans hzr (c := pClob) (by decide) (by decide)).trans r2 (fun _ h => h) (by decide)
  obtain ⟨t, s3, p3, c3, r3, m3⟩ := b9_run p2 ((R1 .x3 (by decide)).trans hgp) (sb.lr.keep R1).x20
  have R : RegsPreserved pClob s t := R1.trans r3 (fun _ h => h) (by decide)
  have M : MemEqOutside ag0R s t := fun x hx => by
    unfold ag0R at hx; rngat hx
    rw [m3 x (by rng; omega), m2, hwo x (by rng; omega), m1 x (by rng; omega)]
  refine ⟨5, 5, t, by omega, s2.trans s3, p3, sb.lr.keep R, ⟨?_, ?_, hlt⟩, R.mono (by decide), M, ?_⟩
  · rw [ctr_addr, show 0x1070 + 8 * 0 = 0x1070 from rfl, c3, v18]
  · exact wdigs_frame M hwd (by decide) (by unfold ag0R; rng; omega)
  · exact cost_mono (cost_pre (cost_add hzc (cost_st _ _))) (by omega) le_rfl

end ShrincsGolfCandidate.S2769.Machine.HtS
end -- folded ShrincsGolfCandidate.Match.Machine.HtSignCtr
