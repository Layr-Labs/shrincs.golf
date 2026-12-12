import ShrincsGolfCandidate.Match.Machine.FtsSignRound

/-! # `bgs_sign`: all owners of a round -/

namespace ShrincsGolfCandidate.S2769.Machine.FtsSignP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.VmHybrid

set_option maxRecDepth 8000

shrincs_block bO1 := symRun {} ((CODE_bgs_sign.drop 26).take 5) 0x33d8#64 40
shrincs_block bO2 := symRun {} ((CODE_bgs_sign.drop 31).take 4) 0x33ec#64 40
shrincs_block bO3 := symRun {} ((CODE_bgs_sign.drop 32).take 3) 0x33f0#64 40
shrincs_block bO4 := symRun {} ((CODE_bgs_sign.drop 35).take 2) 0x33fc#64 40

theorem dst_arith (i dst : Nat) (hi : i < 512) : BitVec.ofNat 64 dst + BitVec.ofNat 64 i <<< ((BitVec.ofNat 64 6).toNat % 64) = BitVec.ofNat 64 (dst + 64 * i) := by
  have e : BitVec.ofNat 64 i <<< ((BitVec.ofNat 64 6).toNat % 64) = BitVec.ofNat 64 (64 * i) :=
    (bv_shl_ofNat_eq i 6 (by decide) (by omega)).trans (congrArg _ (Nat.mul_comm _ _))
  rw [e, bv_ofNat_add]

/-- Arguments of `bgs_build_owner` for owner `i`. -/
theorem callOw {s : MachineState} {seed : BitVec 128} {gd : GoodDigest} {r src dst i : Nat} {tops : List (Node × Node)}
    (h : OwEnv s seed gd r src dst tops) (hr : r < 15) (hpc : s.pc = 0x33d8#64) (h20 : s.getReg .x20 = BitVec.ofNat 64 i)
    (hi : i < 512) : ∃ t k, k ≤ 9 ∧ SafeSteps coldSignImage s k k t ∧ t.pc = SG_PC_bgs_build_owner ∧ t.getReg .x1 = 0x33fc#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 r ∧ t.getReg .x11 = BitVec.ofNat 64 i ∧ t.getReg .x12 = BitVec.ofNat 64 src ∧
      t.getReg .x13 = (if decide (i = gd.owner r) then BitVec.ofNat 64 (gd.ch.leaf r) else -1) ∧
      t.getReg .x14 = BitVec.ofNat 64 (dst + 64 * i) ∧
      RegsPreserved callerClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hw : gd.owner r < 512 := lt_of_lt_of_le (owner_lt gd hr) ((nOwners_cap gd.pos r).1.trans (by unfold nCap; split_ifs <;> decide))
  have s1 := symRun_safe_sound bO1 (bsAt 26 5 (by decide)) s hpc trivial
  have r1 : RegsPreserved callerClob s (bO1.res.toState s) := SymState.regsPreserved rfl s _
  have p1 : (bO1.res.toState s).pc = if i = gd.owner r then 0x33ec#64 else 0x33f0#64 := by
    change (if s.getReg .x20 != s.getReg .x18 then 0x33f0#64 else 0x33ec#64) = _
    rw [h20, h.h18]
    by_cases c : i = gd.owner r
    · rw [if_pos c, c, if_neg (by simp)]
    · rw [if_neg c, if_pos]
      rw [bne_iff_ne]; intro e
      have := congrArg BitVec.toNat e
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact c this
  have a1 : (bO1.res.toState s).getReg .x10 = BitVec.ofNat 64 r ∧ (bO1.res.toState s).getReg .x11 = BitVec.ofNat 64 i ∧
    (bO1.res.toState s).getReg .x12 = BitVec.ofNat 64 src ∧ (bO1.res.toState s).getReg .x13 = -1 := ⟨h.h22, h20, h.h8, rfl⟩
  have m1 : ∀ a, (bO1.res.toState s).getMem a = s.getMem a := fun a => rfl
  generalize bO1.res.toState s = t at *
  obtain ⟨a10, a11, a12, a13⟩ := a1
  have hd := dst_arith i dst hi
  have q9 := (r1 .x9 (by decide)).trans h.h9
  have q20 := (r1 .x20 (by decide)).trans h20
  have q23 := (r1 .x23 (by decide)).trans h.h23
  have q19 := (r1 .x19 (by decide)).trans h.h19
  by_cases c : i = gd.owner r
  · rw [if_pos c] at p1
    refine ⟨_, 9, le_rfl, s1.trans (symRun_safe_sound bO2 (bsAt 31 4 (by decide)) t p1 trivial), rfl, rfl, a10, a11, a12, ?_, ?_,
      r1.trans (SymState.regsPreserved rfl t _) (fun _ h => h) (fun _ h => h), m1⟩
    · rw [if_pos (decide_eq_true c)]; exact q19
    · rw [← hd, ← q9, ← q20, ← q23]; rfl
  · rw [if_neg c] at p1
    refine ⟨_, 8, by decide, s1.trans (symRun_safe_sound bO3 (bsAt 32 3 (by decide)) t p1 trivial), rfl, rfl, a10, a11, a12, ?_, ?_,
      r1.trans (SymState.regsPreserved rfl t _) (fun _ h => h) (fun _ h => h), m1⟩
    · rw [if_neg (by simpa using c)]; exact a13
    · rw [← hd, ← q9, ← q20, ← q23]; rfl

/-- What one owner leaves for the later rounds and for the signature. -/
def OwnOut (t : MachineState) (gd : GoodDigest) (r dst i : Nat) (o : (Node × Node) × Node × List Node) : Prop :=
  NodeAt t (BitVec.ofNat 64 (dst + 64 * i)) o.1.1 ∧ NodeAt t (BitVec.ofNat 64 (dst + 64 * i + 32)) o.1.2 ∧
  (i = gd.owner r → (r = 14 → NodeAt t (BitVec.ofNat 64 (slotA 0)) o.2.1) ∧
    ∀ d < roundL r, NodeAt t (BitVec.ofNat 64 (slotA (1 + ftsEdgeOff r + d))) (o.2.2.getD d 0)) ∧ o.2.2.length = roundL r

theorem NodeAt.same {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) {a : Word} {nd : Node} (g : NodeAt s a nd) : NodeAt t a nd :=
  ⟨(h _).trans g.1, (h _).trans g.2.1, (h _).trans g.2.2⟩

theorem ownStep {F : Nat → Bool → Nat} {B : Nat → Nat} (hO : OwnerSpec F B) {s : MachineState} {seed : BitVec 128} {gd : GoodDigest} {r src dst i : Nat}
    {tops : List (Node × Node)} (h : OwEnv s seed gd r src dst tops) (hr : r < 15)
    (hbuf : src = 0xa0000 ∧ dst = 0xa8000 ∨ src = 0xa8000 ∧ dst = 0xa0000) (hpc : s.pc = 0x33d8#64)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 i) (hi : i < nOwners gd.pos.U r) :
    HybridSimRun s (ftsOwnerM seed gd.pos.nat r tops (gd.ch.leaf r) (gd.ch.digits r) i) (F r (decide (i = gd.owner r)) + 312) (fun t o c =>
      t.pc = (if i + 1 < nOwners gd.pos.U r then 0x33d8#64 else 0x3404#64) ∧ t.getReg .x20 = BitVec.ofNat 64 (i + 1) ∧
      RegsPreserved (.x20 :: callerClob) s t ∧ MemEqOutside (owR (decide (i = gd.owner r)) r (dst + 64 * i) (dst + 64 * (i + 1)) (s.getReg .x2).toNat) s t ∧
      OwnOut t gd r dst i o ∧ Cost c (F r (decide (i = gd.owner r)) + 312) (B r)) := by
  have hn : nOwners gd.pos.U r ≤ 512 := (nOwners_cap gd.pos r).1.trans (by unfold nCap; split_ifs <;> decide)
  obtain ⟨u, k, hk, su, pu, u1, u10, u11, u12, u13, u14, ru, mu⟩ := callOw h hr hpc h20 (by omega)
  have u2 := ru .x2 (by decide)
  have hsp_lo : 0xe10000 + 144 ≤ (u.getReg .x2).toNat := by rw [u2]; exact h.sp.2.1
  have hsp_hi : (u.getReg .x2).toNat ≤ MEMORY_BYTES := by rw [u2]; exact h.sp.2.2
  have h1 := hO u pu ((ru .x3 (by decide)).trans h.h3) ((ru .x4 (by decide)).trans h.h4) seed gd r i src dst tops (decide (i = gd.owner r)) hr hi
    (fun j hj => (mu _).trans (h.ro j hj))
    ⟨(mu _).trans h.dig.pos, fun l hl => (mu _).trans (h.dig.leaf l hl), (mu _).trans h.dig.own0, (mu _).trans h.dig.uLog,
     fun r' hr' => (mu _).trans (h.dig.leaves r' hr'), fun r' hr' => (mu _).trans (h.dig.owners r' hr'), fun r' => (mu _).trans (h.dig.words r')⟩
    ⟨(mu _).trans h.sd.1, (mu _).trans h.sd.2⟩
    (fun d hd => (mu _).trans (h.ds d hd))
    hbuf (h.tp.imp id fun ⟨a, b⟩ => ⟨a, fun j hj => ⟨NodeAt.same mu (b j hj).1, NodeAt.same mu (b j hj).2⟩⟩)
    ⟨by rw [u2]; exact h.sp.1, hsp_lo, hsp_hi⟩ (by rw [u2]; exact h.hi) u10 u11 u12 u13 u14
  have h2 := (HybridSimRun.steps_then su h1).map (normO r)
  rw [owner_norm] at h2
  refine HybridSimRun.conseq (m₁ := 28 * k + F r (decide (i = gd.owner r)) + 28 * 2) (HybridSimRun.then_steps_var (M := 2) h2 ?_) (by omega) (fun t a c h _ => h)
  rintro t o c ⟨o, ⟨c, ⟨⟨pt, rt, mt⟩, n1, n2, n3, hc⟩, _, rfl⟩, rfl⟩ _
  have pt' : t.pc = 0x33fc#64 := by rw [pt, u1]; rfl
  have t20 : t.getReg .x20 = BitVec.ofNat 64 i := by rw [rt _ (by decide), ru _ (by decide), h20]
  have t21 : t.getReg .x21 = BitVec.ofNat 64 (nOwners gd.pos.U r) := by rw [rt _ (by decide), ru _ (by decide), h.h21]
  have rst : RegsPreserved (.x20 :: callerClob) s t := ru.trans rt (by decide) (by decide)
  refine ⟨2, 2, _, le_rfl, symRun_safe_sound bO4 (bsAt 35 2 (by decide)) t pt' trivial, ?_, ?_, ?_, ?_, ⟨n1, n2, fun c => ?_, normL_length _ _⟩, ?_⟩
  · change (if (t.getReg .x20 + 1#64).ult (t.getReg .x21) then 0x33d8#64 else 0x3404#64) = _
    rw [t20, t21, bv_ofNat_add i 1, bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    simp only [decide_eq_true_eq]
  · change t.getReg .x20 + 1#64 = _
    rw [t20, bv_ofNat_add i 1]
  · exact rst.trans (SymState.regsPreserved (clob := .x20 :: callerClob) rfl t _) (fun _ h => h) (fun _ h => h)
  · refine fun a ha => (frame_sub mt (fun n hn => ?_) a ha).trans (mu a)
    simp only [owR, List.forall_mem_cons] at hn
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, _⟩ := hn
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact q1
      · exact q2
      · exact q3
      · exact q4
      · simp only [stk]; rw [u2]; exact q5
    · split_ifs at hx with c1
      · simp only [edgeRange, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · rw [wL, if_pos c1] at q6; exact q6
        · rw [wG, if_pos c1] at q7
          unfold gSlot at q7
          split_ifs at q7 ⊢ with c2
          · exact q7
          · exact Or.inr (Nat.zero_le _)
      · exact absurd hx List.not_mem_nil
  · obtain ⟨g1, g2⟩ := n3 (decide_eq_true c)
    exact ⟨g1, fun d hd => by simp only [normO]; rw [normL_getD _ hd]; exact g2 d hd⟩
  · exact cost_mono (cost_add (cost_add (cost_steps (K := 252) (by omega)) hc) (cost_steps (K := 56) (by decide))) (by omega) (by omega)

/-- Exact sum of owner costs over `m` consecutive owners starting at `i` (at most one matches `own`). -/
def owK (F : Nat → Bool → Nat) (r own : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, i => F r (decide (i = own)) + 312 + owK F r own m (i + 1)

theorem owK_false (F : Nat → Bool → Nat) (r own : Nat) :
    ∀ m i, own < i → owK F r own m i = m * (F r false + 312)
  | 0, _, _ => by simp [owK]
  | m + 1, i, hi => by
    simp only [owK, show decide (i = own) = false from decide_eq_false (by omega), owK_false F r own m (i + 1) (by omega), Nat.succ_mul]; omega

theorem owK_le (F : Nat → Bool → Nat) (r own : Nat) (hF : F r false ≤ F r true) :
    ∀ m i, owK F r own (m + 1) i ≤ m * (F r false + 312) + (F r true + 312)
  | 0, i => by simp only [owK, Nat.zero_mul, Nat.zero_add, Nat.add_zero]; cases decide (i = own) <;> omega
  | m + 1, i => by
    conv_lhs => unfold owK
    by_cases h : i = own
    · rw [decide_eq_true h, owK_false F r own (m + 1) (i + 1) (by omega)]; omega
    · rw [decide_eq_false h]
      have ih := owK_le F r own hF m (i + 1)
      rw [Nat.succ_mul]; omega

/-- The whole loop, from owner `i`. -/
theorem ownLoop {F : Nat → Bool → Nat} {B : Nat → Nat} (hO : OwnerSpec F B) {seed : BitVec 128} {gd : GoodDigest} {r src dst : Nat}
    {tops : List (Node × Node)} (hr : r < 15) (hbuf : src = 0xa0000 ∧ dst = 0xa8000 ∨ src = 0xa8000 ∧ dst = 0xa0000) :
    ∀ (m i : Nat) (s : MachineState), i + (m + 1) = nOwners gd.pos.U r → OwEnv s seed gd r src dst tops → s.pc = 0x33d8#64 →
    s.getReg .x20 = BitVec.ofNat 64 i →
    HybridSimRun s (seqM (ftsOwnerM seed gd.pos.nat r tops (gd.ch.leaf r) (gd.ch.digits r)) (m + 1) i) (owK F r (gd.owner r) (m + 1) i) (fun t os c =>
      t.pc = 0x3404#64 ∧ RegsPreserved (.x20 :: callerClob) s t ∧
      MemEqOutside (owR (decide (i ≤ gd.owner r)) r (dst + 64 * i) (dst + 64 * (i + (m + 1))) (s.getReg .x2).toNat) s t ∧ os.length = m + 1 ∧
      (∀ j < m + 1, OwnOut t gd r dst (i + j) (os.getD j ((0, 0), 0, []))) ∧ Cost c (owK F r (gd.owner r) (m + 1) i) ((m + 1) * B r)) := by
  have hn : nOwners gd.pos.U r ≤ 512 := (nOwners_cap gd.pos r).1.trans (by unfold nCap; split_ifs <;> decide)
  intro m
  induction m with
  | zero =>
    intro i s hi h hpc h20
    have h1 := (ownStep hO h hr hbuf hpc h20 (by omega)).map (fun o => [o])
    have e : seqM (ftsOwnerM seed gd.pos.nat r tops (gd.ch.leaf r) (gd.ch.digits r)) (0 + 1) i =
        (fun o => [o]) <$> ftsOwnerM seed gd.pos.nat r tops (gd.ch.leaf r) (gd.ch.digits r) i := by
      simp only [seqM, pure_bind, map_eq_bind_pure_comp]; rfl
    rw [e]
    refine h1.conseq (by simp only [owK]; omega) ?_
    rintro t os c ⟨o, ⟨p1, _, r1, m1, o1, c1⟩, rfl⟩ _
    rw [if_neg (by omega)] at p1
    have ho := owner_lt gd hr
    rw [show decide (i = gd.owner r) = decide (i ≤ gd.owner r) from decide_eq_decide.2 (by omega)] at m1
    refine ⟨p1, r1, m1, rfl, fun j hj => ?_, cost_mono c1 (by simp only [owK]; omega) (by omega)⟩
    obtain rfl : j = 0 := by omega
    exact o1
  | succ m ih =>
    intro i s hi h hpc h20
    have h1 := ownStep hO h hr hbuf hpc h20 (by omega)
    have e : seqM (ftsOwnerM seed gd.pos.nat r tops (gd.ch.leaf r) (gd.ch.digits r)) (m + 1 + 1) i =
        ftsOwnerM seed gd.pos.nat r tops (gd.ch.leaf r) (gd.ch.digits r) i >>= fun o =>
          (fun os => o :: os) <$> seqM (ftsOwnerM seed gd.pos.nat r tops (gd.ch.leaf r) (gd.ch.digits r)) (m + 1) (i + 1) := by
      rw [seqM]; simp only [map_eq_bind_pure_comp]; rfl
    rw [e]
    have h2 := h1.bind (ideal₂ := fun o => (fun os => o :: os) <$> seqM (ftsOwnerM seed gd.pos.nat r tops (gd.ch.leaf r) (gd.ch.digits r)) (m + 1) (i + 1))
      (m₂ := owK F r (gd.owner r) (m + 1) (i + 1)) (fun t o c ht _ => (ih (i + 1) t (by omega)
        (h.next hr hbuf (Nat.le_add_right _ _) (by omega) ht.2.2.1 ht.2.2.2.1)
        (ht.1.trans (if_pos (by omega))) ht.2.1).map (fun os => o :: os))
    refine h2.conseq (by simp only [owK]; omega) ?_
    rintro v l c ⟨t, o, c1, c2, ⟨_, _, r1, m1, o1, k1⟩, _, ⟨os, ⟨p2, r2, m2, l2, o2, k2⟩, rfl⟩, _, rfl⟩ _
    have g2 := r1 .x2 (by decide)
    obtain ⟨_, e2, e3⟩ := h.sp
    rw [g2] at m2
    have hio : i + 1 + (m + 1) = i + (m + 1 + 1) := by omega
    refine ⟨p2, r1.trans r2 (fun _ h => h) (fun _ h => h), ?_, by rw [List.length_cons, l2], fun j hj => ?_,
      cost_mono (cost_add k1 k2) (by simp only [owK]; omega) (by rw [Nat.succ_mul (m + 1)]; omega)⟩
    · have wide : ∀ (a : Bool) lo hi, (a = true → i ≤ gd.owner r) → dst + 64 * i ≤ lo → hi ≤ dst + 64 * (i + (m + 1 + 1)) → ∀ n : Nat,
          (∀ x ∈ owR (decide (i ≤ gd.owner r)) r (dst + 64 * i) (dst + 64 * (i + (m + 1 + 1))) (s.getReg .x2).toNat, n < x.1 ∨ x.2 ≤ n) →
          ∀ x ∈ owR a r lo hi (s.getReg .x2).toNat, n < x.1 ∨ x.2 ≤ n := fun a lo hi ha h1 h2 n hn => by
        simp only [owR, List.forall_mem_cons] at hn
        obtain ⟨q1, q2, q3, q4, q5, q6, q7, _⟩ := hn
        refine owR_out (w := 0) q1 q2 q3 (by omega) q5 ?_ ?_
        · cases a with
          | false => exact lt_or_ge _ _
          | true => rw [decide_eq_true (ha rfl)] at q6; exact q6
        · cases a with
          | false => exact lt_or_ge _ _
          | true => rw [decide_eq_true (ha rfl)] at q7; exact q7
      rw [hio] at m2
      exact (frame_sub m1 (wide _ _ _ (fun c => (of_decide_eq_true c).le) le_rfl (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _))).trans
        (frame_sub m2 (wide _ _ _ (fun c => Nat.le_of_succ_le (of_decide_eq_true c)) (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _) le_rfl))
    · rcases j with _ | j
      · obtain ⟨q1, q2, q3, q4⟩ := o1
        have ho := off_le r hr
        have hg := gSlot_le r
        have out : ∀ n, dst ≤ n → n + 16 < dst + 64 * (i + 1) → ∀ x ∈ owR (decide (i + 1 ≤ gd.owner r)) r (dst + 64 * (i + 1)) (dst + 64 * (i + 1 + (m + 1)))
            (s.getReg .x2).toNat, n + 16 < x.1 ∨ x.2 ≤ n := fun n a b => by
          have : dst + 64 * (i + 1) ≤ dst + 0x8000 := by omega
          exact owR_far hr (by omega) (by omega) (Or.inl b) (by omega)
        refine ⟨node_frame m2 ?_ (out _ ?_ ?_) q1, node_frame m2 ?_ (out _ ?_ ?_) q2, fun c => ?_, q4⟩
        any_goals omega
        rw [decide_eq_false (by omega)] at m2
        have slot : ∀ j < 47, ∀ x ∈ owR false r (dst + 64 * (i + 1)) (dst + 64 * (i + 1 + (m + 1))) (s.getReg .x2).toNat,
            slotA j + 16 < x.1 ∨ x.2 ≤ slotA j := fun j hj =>
          owR_out (by unfold slotA; omega) (by unfold slotA; omega) (by unfold slotA; omega) (Or.inl (by unfold slotA; omega))
            (by unfold slotA; omega) (by simp only [wL, slotA, Bool.false_eq_true, if_false]; omega) (by simp only [wG, slotA, Bool.false_eq_true, if_false]; omega)
        exact ⟨fun c' => node_frame m2 (by decide) (slot 0 (by decide)) ((q3 c).1 c'),
          fun d hd => node_frame m2 (by unfold slotA; omega) (slot _ (by omega)) ((q3 c).2 d hd)⟩
      · have := o2 j (by omega)
        rw [show i + (j + 1) = i + 1 + j by omega]; exact this

end ShrincsGolfCandidate.S2769.Machine.FtsSignP
