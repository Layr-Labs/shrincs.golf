import ShrincsGolfCandidate.Match.Machine.FtsOwner2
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

set_option maxRecDepth 8000

shrincs_block bO1 := symRun {} ((CODE_bgs_sign.drop 39).take 5) 0x2f4c#64 40
shrincs_block bO2 := symRun {} ((CODE_bgs_sign.drop 44).take 4) 0x2f60#64 40
shrincs_block bO3 := symRun {} ((CODE_bgs_sign.drop 45).take 3) 0x2f64#64 40
shrincs_block bO4 := symRun {} ((CODE_bgs_sign.drop 48).take 2) 0x2f70#64 40

theorem dst_arith (r i dst : Nat) : BitVec.ofNat 64 dst + BitVec.ofNat 64 i <<< ((BitVec.ofNat 64 (ownerShift r)).toNat % 64) = BitVec.ofNat 64 (ownerBase dst r i) := by
  have hb : (ownerShift r) < 64 := by unfold ownerShift; split <;> decide
  rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hb,FtsOwn.shl_nat,bv_ofNat_add]
  unfold ownerBase ownerShift ownerPairs
  split <;> congr 1 <;> omega

theorem owner_room_at {gd : GoodDigest} {i r dst : Nat} (hi : i ≤ nOwners gd.pos.U r) :
    ownerBase dst r i ≤ dst + 0x8000 := by
  have h := (nOwners_cap gd.pos r).1
  unfold ownerBase ownerPairs
  unfold nCap at h
  split_ifs at * <;> omega

theorem owner_mono (dst r : Nat) {i j : Nat} (h : i ≤ j) :
    ownerBase dst r i ≤ ownerBase dst r j :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _

/-- Arguments of `bgs_build_owner` for owner `i`. -/
theorem callOw {s : MachineState} {seed : List Node} {gd : GoodDigest} {r src dst i : Nat} {tops : List (Node × Node)} {mg : List (List Node)}
    (h : OwEnv s seed gd r src dst tops mg) (hr : r < 15) (hpc : s.pc = 0x2f4c#64) (h20 : s.getReg .x20 = BitVec.ofNat 64 i)
    (_hi : i < 512) : ∃ t k, k ≤ 9 ∧ Steps signImage s k k t ∧ t.pc = SG_PC_bgs_build_owner ∧ t.getReg .x1 = 0x2f70#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 r ∧ t.getReg .x11 = BitVec.ofNat 64 i ∧ t.getReg .x12 = BitVec.ofNat 64 src ∧
      t.getReg .x13 = (if decide (i = gd.owner r) then BitVec.ofNat 64 (gd.ch.leaf r) else -1) ∧
      t.getReg .x14 = BitVec.ofNat 64 (ownerBase dst r i) ∧
      RegsPreserved callerClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hw : gd.owner r < 512 := lt_of_lt_of_le (owner_lt gd hr) ((nOwners_cap gd.pos r).1.trans (by unfold nCap; split_ifs <;> decide))
  have s1 := symRun_sound bO1 (bsAt 39 5 (by decide)) s hpc trivial
  have r1 : RegsPreserved callerClob s (bO1.res.toState s) := SymState.regsPreserved rfl s _
  have p1 : (bO1.res.toState s).pc = if i = gd.owner r then 0x2f60#64 else 0x2f64#64 := by
    change (if s.getReg .x20 != s.getReg .x18 then 0x2f64#64 else 0x2f60#64) = _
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
  have hd := dst_arith r i dst
  have q9 := (r1 .x9 (by decide)).trans h.h9
  have q20 := (r1 .x20 (by decide)).trans h20
  have q23 := (r1 .x23 (by decide)).trans h.h23
  have q19 := (r1 .x19 (by decide)).trans h.h19
  by_cases c : i = gd.owner r
  · rw [if_pos c] at p1
    refine ⟨_, 9, le_rfl, s1.trans (symRun_sound bO2 (bsAt 44 4 (by decide)) t p1 trivial), rfl, rfl, a10, a11, a12, ?_, ?_,
      r1.trans (SymState.regsPreserved rfl t _) (fun _ h => h) (fun _ h => h), m1⟩
    · rw [if_pos (decide_eq_true c)]; exact q19
    · rw [← hd, ← q9, ← q20, ← q23]; rfl
  · rw [if_neg c] at p1
    refine ⟨_, 8, by decide, s1.trans (symRun_sound bO3 (bsAt 45 3 (by decide)) t p1 trivial), rfl, rfl, a10, a11, a12, ?_, ?_,
      r1.trans (SymState.regsPreserved rfl t _) (fun _ h => h) (fun _ h => h), m1⟩
    · rw [if_neg (by simpa using c)]; exact a13
    · rw [← hd, ← q9, ← q20, ← q23]; rfl

/-- What one owner leaves for the later rounds and for the signature. -/
def OwnOut (t : MachineState) (gd : GoodDigest) (r dst i : Nat) (o : List (Node × Node) × Node × List Node) : Prop :=
  o.1.length = ownerPairs r ∧ TopsAt t (ownerBase dst r i) o.1 ∧
  (i = gd.owner r → (r = 14 → NodeAt t (BitVec.ofNat 64 (slotA 0)) o.2.1) ∧
    ∀ d < edgeCount r (roundL r), NodeAt t (BitVec.ofNat 64 (slotA (1 + edgeStart r + d))) (o.2.2.getD d 0)) ∧ o.2.2.length = edgeCount r (roundL r)

theorem ownStep {F : Nat} {B : Nat → Nat} (hO : FtsOwn.OwnerSignSpec F B) {s : MachineState} {seed : List Node} {gd : GoodDigest} {r src dst i : Nat}
    {tops : List (Node × Node)} {mg : List (List Node)} (h : OwEnv s seed gd r src dst tops mg) (hr : r < 15)
    (hbuf : buffers r src dst) (hpc : s.pc = 0x2f4c#64)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 i) (hi : i < nOwners gd.pos.U r) :
    SimRun signImage s (ftsOwnerM seed gd.pos.nat r tops mg (gd.ch.leaf r) (gd.ch.digits r) i) (F + 11) (fun t o c =>
      t.pc = (if i + 1 < nOwners gd.pos.U r then 0x2f4c#64 else 0x2f78#64) ∧ t.getReg .x20 = BitVec.ofNat 64 (i + 1) ∧
      RegsPreserved (.x20 :: callerClob) s t ∧ MemEqOutside (owR (decide (i = gd.owner r)) r (ownerBase dst r i) (ownerBase dst r (i + 1)) (s.getReg .x2).toNat) s t ∧
      OwnOut t gd r dst i o ∧ Cost c 11011 (B r)) := by
  have hn : nOwners gd.pos.U r ≤ 512 := (nOwners_cap gd.pos r).1.trans (by unfold nCap; split_ifs <;> decide)
  obtain ⟨u, k, hk, su, pu, u1, u10, u11, u12, u13, u14, ru, mu⟩ := callOw h hr hpc h20 (by omega)
  have u2 := ru .x2 (by decide)
  have hlen : mg.length ≤ 1024 := by rw [h.len]; unfold smGroups nOwners; split_ifs <;> omega
  have h1 := hO u pu seed gd r i src dst tops mg (decide (i = gd.owner r)) hr hi (fun j hj => (mu _).trans (h.ro j hj))
    (dig_frame (frame_of_eq mu) (fun _ _ _ _ _ h => absurd h List.not_mem_nil) h.dig) (fun he j hj => by
      obtain ⟨⟨a,b⟩,hb⟩ := h.sd he j hj; exact ⟨⟨(mu _).trans a,(mu _).trans b⟩,hb⟩)
    (fun d hd => (mu _).trans (h.ds d hd)) hbuf
    (h.tp.imp id fun ⟨a, b⟩ => ⟨a, fun j hj => ⟨⟨(mu _).trans (b j hj).1.1, (mu _).trans (b j hj).1.2.1, (mu _).trans (b j hj).1.2.2⟩,
      ⟨(mu _).trans (b j hj).2.1, (mu _).trans (b j hj).2.2.1, (mu _).trans (b j hj).2.2.2⟩⟩⟩)
    h.len (fun l v i hi j hj => node_frame (frame_of_eq mu) (by omega) (by simp) (h.row l v i hi j hj))
    (by unfold StackMS; rw [u2]; exact h.sp) (by rw [u2]; exact h.hi) u10 u11 u12 u13 u14
  have h2 := (SimRun.steps_then su h1).map (normO r)
  rw [owner_norm] at h2
  refine SimRun.conseq (m₁ := k + F + 2) (SimRun.then_steps_var h2 ?_) (by omega) (fun t a c h _ => h)
  rintro t o c ⟨o, ⟨c, ⟨⟨pt, rt, mt⟩, n1, n2, n3, hc⟩, _, rfl⟩, rfl⟩ _
  have pt' : t.pc = 0x2f70#64 := by rw [pt, u1]; rfl
  have t20 : t.getReg .x20 = BitVec.ofNat 64 i := by rw [rt _ (by decide), ru _ (by decide), h20]
  have t21 : t.getReg .x21 = BitVec.ofNat 64 (nOwners gd.pos.U r) := by rw [rt _ (by decide), ru _ (by decide), h.h21]
  have rst : RegsPreserved (.x20 :: callerClob) s t := ru.trans rt (by decide) (by decide)
  refine ⟨2, 2, _, le_rfl, symRun_sound bO4 (bsAt 48 2 (by decide)) t pt' trivial, ?_, ?_, ?_, ?_, ⟨n1, n2, fun c => ?_, normL_length _ _⟩, ?_⟩
  · change (if (t.getReg .x20 + 1#64).ult (t.getReg .x21) then 0x2f4c#64 else 0x2f78#64) = _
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
        · rw [wL, if_pos c1, Nat.add_assoc, edgeCount_eq, ← Nat.add_assoc] at q6; exact q6
        · rw [wG, if_pos c1] at q7
          unfold gSlot at q7
          split_ifs at q7 ⊢ with c2
          · exact q7
          · exact Or.inr (Nat.zero_le _)
      · exact absurd hx List.not_mem_nil
  · obtain ⟨g1, g2⟩ := n3 (decide_eq_true c)
    exact ⟨g1, fun d hd => by simp only [normO]; rw [normL_getD _ hd]; exact g2 d hd⟩
  · exact cost_mono (cost_add (cost_add (cost_steps (K := 9) hk) hc) (cost_steps (K := 2) le_rfl)) (by omega) (by omega)

theorem NodeAt.same {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) {a : Word} {nd : Node} (g : NodeAt s a nd) : NodeAt t a nd :=
  ⟨(h _).trans g.1, (h _).trans g.2.1, (h _).trans g.2.2⟩

/-- The whole loop, from owner `i`. -/
theorem ownLoop {F : Nat} {B : Nat → Nat} (hO : FtsOwn.OwnerSignSpec F B) {seed : List Node} {gd : GoodDigest} {r src dst : Nat}
    {tops : List (Node × Node)} {mg : List (List Node)} (hr : r < 15) (hbuf : buffers r src dst) :
    ∀ (m i : Nat) (s : MachineState), i + (m + 1) = nOwners gd.pos.U r → OwEnv s seed gd r src dst tops mg → s.pc = 0x2f4c#64 →
    s.getReg .x20 = BitVec.ofNat 64 i →
    SimRun signImage s (seqM (ftsOwnerM seed gd.pos.nat r tops mg (gd.ch.leaf r) (gd.ch.digits r)) (m + 1) i) ((m + 1) * (F + 11)) (fun t os c =>
      t.pc = 0x2f78#64 ∧ RegsPreserved (.x20 :: callerClob) s t ∧
      MemEqOutside (owR (decide (i ≤ gd.owner r)) r (ownerBase dst r i) (ownerBase dst r (i + (m + 1))) (s.getReg .x2).toNat) s t ∧ os.length = m + 1 ∧
      (∀ j < m + 1, OwnOut t gd r dst (i + j) (os.getD j ([], 0, []))) ∧ Cost c ((m + 1) * 11011) ((m + 1) * B r)) := by
  have hn : nOwners gd.pos.U r ≤ 512 := (nOwners_cap gd.pos r).1.trans (by unfold nCap; split_ifs <;> decide)
  intro m
  induction m with
  | zero =>
    intro i s hi h hpc h20
    have h1 := (ownStep hO h hr hbuf hpc h20 (by omega)).map (fun o => [o])
    have e : seqM (ftsOwnerM seed gd.pos.nat r tops mg (gd.ch.leaf r) (gd.ch.digits r)) (0 + 1) i =
        (fun o => [o]) <$> ftsOwnerM seed gd.pos.nat r tops mg (gd.ch.leaf r) (gd.ch.digits r) i := by
      simp only [seqM, pure_bind, map_eq_bind_pure_comp]; rfl
    rw [e]
    refine h1.conseq (by omega) ?_
    rintro t os c ⟨o, ⟨p1, _, r1, m1, o1, c1⟩, rfl⟩ _
    rw [if_neg (by omega)] at p1
    have ho := owner_lt gd hr
    rw [show decide (i = gd.owner r) = decide (i ≤ gd.owner r) from decide_eq_decide.2 (by omega)] at m1
    refine ⟨p1, r1, m1, rfl, fun j hj => ?_, cost_mono c1 (by omega) (by omega)⟩
    obtain rfl : j = 0 := by omega
    exact o1
  | succ m ih =>
    intro i s hi h hpc h20
    have h1 := ownStep hO h hr hbuf hpc h20 (by omega)
    have e : seqM (ftsOwnerM seed gd.pos.nat r tops mg (gd.ch.leaf r) (gd.ch.digits r)) (m + 1 + 1) i =
        ftsOwnerM seed gd.pos.nat r tops mg (gd.ch.leaf r) (gd.ch.digits r) i >>= fun o =>
          (fun os => o :: os) <$> seqM (ftsOwnerM seed gd.pos.nat r tops mg (gd.ch.leaf r) (gd.ch.digits r)) (m + 1) (i + 1) := by
      rw [seqM]; simp only [map_eq_bind_pure_comp]; rfl
    rw [e]
    have h2 := h1.bind (ideal₂ := fun o => (fun os => o :: os) <$> seqM (ftsOwnerM seed gd.pos.nat r tops mg (gd.ch.leaf r) (gd.ch.digits r)) (m + 1) (i + 1))
      (m₂ := (m + 1) * (F + 11)) (fun t o c ht _ => (ih (i + 1) t (by omega)
        (h.next hr hbuf (Nat.le_add_right _ _) (owner_room_at (gd := gd) (by omega)) ht.2.2.1 ht.2.2.2.1)
        (ht.1.trans (if_pos (by omega))) ht.2.1).map (fun os => o :: os))
    refine h2.conseq (by rw [Nat.succ_mul (m + 1)]; omega) ?_
    rintro v l c ⟨t, o, c1, c2, ⟨_, _, r1, m1, o1, k1⟩, _, ⟨os, ⟨p2, r2, m2, l2, o2, k2⟩, rfl⟩, _, rfl⟩ _
    have g2 := r1 .x2 (by decide)
    obtain ⟨_, e2, e3⟩ := h.sp.ok
    have hdst : dst = 0xa0000 ∨ dst = 0xa8000 ∨ dst = 0xc0000 := by
      unfold buffers at hbuf; split_ifs at hbuf <;> omega
    have dlo : dst ≤ ownerBase dst r (i+1) := Nat.le_add_right _ _
    rw [g2] at m2
    have hio : i + 1 + (m + 1) = i + (m + 1 + 1) := by omega
    refine ⟨p2, r1.trans r2 (fun _ h => h) (fun _ h => h), ?_, by rw [List.length_cons, l2], fun j hj => ?_,
      cost_mono (cost_add k1 k2) (by omega) (by rw [Nat.succ_mul (m + 1)]; omega)⟩
    · have wide : ∀ (a : Bool) lo hi, (a = true → i ≤ gd.owner r) → ownerBase dst r i ≤ lo → hi ≤ ownerBase dst r (i + (m + 1 + 1)) → ∀ n : Nat,
          (∀ x ∈ owR (decide (i ≤ gd.owner r)) r (ownerBase dst r i) (ownerBase dst r (i + (m + 1 + 1))) (s.getReg .x2).toNat, n < x.1 ∨ x.2 ≤ n) →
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
        have out : ∀ n, dst ≤ n → n + 16 < ownerBase dst r (i + 1) → ∀ x ∈ owR (decide (i + 1 ≤ gd.owner r)) r (ownerBase dst r (i + 1)) (ownerBase dst r (i + 1 + (m + 1)))
            (s.getReg .x2).toNat, n + 16 < x.1 ∨ x.2 ≤ n := fun n a b => by
          have := owner_room_at (gd := gd) (dst := dst) (r := r) (i := i+1) (by omega)
          exact owR_far hr (by omega) (by omega) (Or.inl b) (by omega)
        rw [Nat.add_zero]
        refine ⟨q1,fun j hj => ?_,fun c => ?_,q4⟩
        · have hb := owner_room_at (gd := gd) (dst := dst) (r := r) (i := i+1) (by omega)
          have a : dst ≤ ownerBase dst r i := Nat.le_add_right _ _
          have b : ownerBase dst r (i+1) = ownerBase dst r i + 64 * ownerPairs r := by
            unfold ownerBase; rw [Nat.mul_succ,Nat.add_assoc]
          change j < o.1.length at hj
          have hj₀ := hj
          rw [q1] at hj
          refine ⟨node_frame m2 ?_ (out _ ?_ ?_) (q2 j hj₀).1,
            node_frame m2 ?_ (out _ ?_ ?_) (q2 j hj₀).2⟩ <;> omega
        have hcnt := edgeCount_eq r
        rw [decide_eq_false (by omega)] at m2
        have slot : ∀ j < 47, ∀ x ∈ owR false r (ownerBase dst r (i + 1)) (ownerBase dst r (i + 1 + (m + 1))) (s.getReg .x2).toNat,
            slotA j + 16 < x.1 ∨ x.2 ≤ slotA j := fun j hj =>
          owR_out (by unfold slotA; omega) (by unfold slotA; omega) (by unfold slotA; omega) (Or.inl (by unfold slotA; omega))
            (by unfold slotA; omega) (by simp only [wL, slotA, Bool.false_eq_true, if_false]; omega) (by simp only [wG, slotA, Bool.false_eq_true, if_false]; omega)
        exact ⟨fun c' => node_frame m2 (by decide) (slot 0 (by decide)) ((q3 c).1 c'),
          fun d hd => node_frame m2 (by unfold slotA; omega) (slot _ (by omega)) ((q3 c).2 d hd)⟩
      · have := o2 j (by omega)
        rw [show i + (j + 1) = i + 1 + j by omega]; exact this

/-! ### Hybrid VM (`ColdSteps` + `TopRun`) lift -/

section Hyb

open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe

theorem callOw_cold {s : MachineState} {seed : List Node} {gd : GoodDigest} {r src dst i : Nat} {tops : List (Node × Node)} {mg : List (List Node)}
    (h : OwEnv s seed gd r src dst tops mg) (hr : r < 15) (hpc : s.pc = 0x2f4c#64) (h20 : s.getReg .x20 = BitVec.ofNat 64 i)
    (_hi : i < 512) : ∃ t k, k ≤ 9 ∧ ColdSteps s k k t ∧ t.pc = SG_PC_bgs_build_owner ∧ t.getReg .x1 = 0x2f70#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 r ∧ t.getReg .x11 = BitVec.ofNat 64 i ∧ t.getReg .x12 = BitVec.ofNat 64 src ∧
      t.getReg .x13 = (if decide (i = gd.owner r) then BitVec.ofNat 64 (gd.ch.leaf r) else -1) ∧
      t.getReg .x14 = BitVec.ofNat 64 (ownerBase dst r i) ∧
      RegsPreserved callerClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hw : gd.owner r < 512 := lt_of_lt_of_le (owner_lt gd hr) ((nOwners_cap gd.pos r).1.trans (by unfold nCap; split_ifs <;> decide))
  have s1 := symRun_cold_sound bO1 (bsAt 39 5 (by decide)) s hpc trivial
  have r1 : RegsPreserved callerClob s (bO1.res.toState s) := SymState.regsPreserved rfl s _
  have p1 : (bO1.res.toState s).pc = if i = gd.owner r then 0x2f60#64 else 0x2f64#64 := by
    change (if s.getReg .x20 != s.getReg .x18 then 0x2f64#64 else 0x2f60#64) = _
    rw [h20, h.h18]
    by_cases c : i = gd.owner r
    · rw [if_pos c, c, if_neg (by simp)]
    · rw [if_neg c, if_pos]
      rw [bne_iff_ne]; intro e
      have := congrArg BitVec.toNat e
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact c this
  have a1 : (bO1.res.toState s).getReg .x10 = BitVec.ofNat 64 r ∧ (bO1.res.toState s).getReg .x11 = BitVec.ofNat 64 i ∧
    (bO1.res.toState s).getReg .x12 = BitVec.ofNat 64 src ∧ (bO1.res.toState s).getReg .x13 = -1 := ⟨h.h22, h20, h.h8, rfl⟩
  have m1 : ∀ a, (bO1.res.toState s).getMem a = s.getMem a := fun _ => rfl
  generalize bO1.res.toState s = t at *
  obtain ⟨a10, a11, a12, a13⟩ := a1
  have hd := dst_arith r i dst
  have q9 := (r1 .x9 (by decide)).trans h.h9
  have q20 := (r1 .x20 (by decide)).trans h20
  have q23 := (r1 .x23 (by decide)).trans h.h23
  have q19 := (r1 .x19 (by decide)).trans h.h19
  by_cases c : i = gd.owner r
  · rw [if_pos c] at p1
    refine ⟨_, 9, le_rfl, s1.trans (symRun_cold_sound bO2 (bsAt 44 4 (by decide)) t p1 trivial), rfl, rfl, a10, a11, a12, ?_, ?_,
      r1.trans (SymState.regsPreserved rfl t _) (fun _ h => h) (fun _ h => h), m1⟩
    · rw [if_pos (decide_eq_true c)]; exact q19
    · rw [← hd, ← q9, ← q20, ← q23]; rfl
  · rw [if_neg c] at p1
    refine ⟨_, 8, by decide, s1.trans (symRun_cold_sound bO3 (bsAt 45 3 (by decide)) t p1 trivial), rfl, rfl, a10, a11, a12, ?_, ?_,
      r1.trans (SymState.regsPreserved rfl t _) (fun _ h => h) (fun _ h => h), m1⟩
    · rw [if_neg (by simpa using c)]; exact a13
    · rw [← hd, ← q9, ← q20, ← q23]; rfl

theorem ownStep_hyb {F : Nat} {C : Nat → Bool → Nat} {B : Nat → Nat} (hO : OwnerSpecHyb F C B) {s : MachineState} {seed : List Node} {gd : GoodDigest} {r src dst i : Nat}
    {tops : List (Node × Node)} {mg : List (List Node)} (h : OwEnv s seed gd r src dst tops mg) (hsp : StackSignSafe s 144) (hr : r < 15)
    (hbuf : buffers r src dst) (hpc : s.pc = 0x2f4c#64)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 i) (hi : i < nOwners gd.pos.U r) :
    TopRun s (ftsOwnerM seed gd.pos.nat r tops mg (gd.ch.leaf r) (gd.ch.digits r) i) (F + 231) (fun t o c =>
      t.pc = (if i + 1 < nOwners gd.pos.U r then 0x2f4c#64 else 0x2f78#64) ∧ t.getReg .x20 = BitVec.ofNat 64 (i + 1) ∧
      RegsPreserved (.x20 :: callerClob) s t ∧ MemEqOutside (owR (decide (i = gd.owner r)) r (ownerBase dst r i) (ownerBase dst r (i + 1)) (s.getReg .x2).toNat) s t ∧
      OwnOut t gd r dst i o ∧ Cost c (C r (decide (i = gd.owner r)) + 231) (B r)) := by
  have hn : nOwners gd.pos.U r ≤ 512 := (nOwners_cap gd.pos r).1.trans (by unfold nCap; split_ifs <;> decide)
  obtain ⟨u, k, hk, su, pu, u1, u10, u11, u12, u13, u14, ru, mu⟩ := callOw_cold h hr hpc h20 (by omega)
  have u2 := ru .x2 (by decide)
  have hlen : mg.length ≤ 1024 := by rw [h.len]; unfold smGroups nOwners; split_ifs <;> omega
  have h1 := hO u pu seed gd r i src dst tops mg (decide (i = gd.owner r)) hr hi (fun j hj => (mu _).trans (h.ro j hj))
    (dig_frame (frame_of_eq mu) (fun _ _ _ _ _ h => absurd h List.not_mem_nil) h.dig) (fun he j hj => by
      obtain ⟨⟨a, b⟩, hb⟩ := h.sd he j hj; exact ⟨⟨(mu _).trans a, (mu _).trans b⟩, hb⟩)
    (fun d hd => (mu _).trans (h.ds d hd)) hbuf
    (h.tp.imp id fun ⟨a, b⟩ => ⟨a, fun j hj => ⟨⟨(mu _).trans (b j hj).1.1, (mu _).trans (b j hj).1.2.1, (mu _).trans (b j hj).1.2.2⟩,
      ⟨(mu _).trans (b j hj).2.1, (mu _).trans (b j hj).2.2.1, (mu _).trans (b j hj).2.2.2⟩⟩⟩)
    h.len (fun l v i hi j hj => node_frame (frame_of_eq mu) (by omega) (by simp) (h.row l v i hi j hj))
    (by unfold StackSignSafe StackSign StackMS; rw [u2]; exact hsp) (by rw [u2]; exact h.hi) u10 u11 u12 u13 u14
  have h2 := (TopRun.steps_then su h1).map (normO r)
  rw [owner_norm] at h2
  refine TopRun.conseq (m₁ := 21 * k + F + 21 * 2) (TopRun.then_steps_var (M := 2) h2 ?_) (by omega) (fun t a c h _ => h)
  rintro t _ c ⟨o, ⟨c0, c1, _, hc0c, hc0b, _, ⟨⟨pt, rt, mt⟩, n1, n2, n3, hc⟩, _, rfl⟩, rfl⟩ _
  have pt' : t.pc = 0x2f70#64 := by rw [pt, u1]; rfl
  have t20 : t.getReg .x20 = BitVec.ofNat 64 i := by rw [rt _ (by decide), ru _ (by decide), h20]
  have t21 : t.getReg .x21 = BitVec.ofNat 64 (nOwners gd.pos.U r) := by rw [rt _ (by decide), ru _ (by decide), h.h21]
  have rst : RegsPreserved (.x20 :: callerClob) s t := ru.trans rt (by decide) (by decide)
  refine ⟨2, 2, _, le_rfl, symRun_cold_sound bO4 (bsAt 48 2 (by decide)) t pt' trivial, fun hk4 hc4 _ h4c => ⟨?_, ?_, ?_, ?_, ⟨n1, n2, fun c => ?_, normL_length _ _⟩, ?_⟩⟩
  · change (if (t.getReg .x20 + 1#64).ult (t.getReg .x21) then 0x2f4c#64 else 0x2f78#64) = _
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
    · split_ifs at hx with c1'
      · simp only [edgeRange, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · rw [wL, if_pos c1', Nat.add_assoc, edgeCount_eq, ← Nat.add_assoc] at q6; exact q6
        · rw [wG, if_pos c1'] at q7
          unfold gSlot at q7
          split_ifs at q7 ⊢ with c2'
          · exact q7
          · exact Or.inr (Nat.zero_le _)
      · exact absurd hx List.not_mem_nil
  · obtain ⟨g1, g2⟩ := n3 (decide_eq_true c)
    exact ⟨g1, fun d hd => by simp only [normO]; rw [normL_getD _ hd]; exact g2 d hd⟩
  · have hc0 : Cost c0 189 0 := by simp only [Cost, hc0b]; omega
    exact cost_mono (cost_add (cost_add hc0 hc) (cost_steps (K := 42) (by omega))) (by omega) (by omega)

theorem ownLoop_hyb {F : Nat} {C : Nat → Bool → Nat} {B : Nat → Nat} (hO : OwnerSpecHyb F C B)
    (hC_le : ∀ r < 15, C r false ≤ C r true)
    {seed : List Node} {gd : GoodDigest} {r src dst : Nat}
    {tops : List (Node × Node)} {mg : List (List Node)} (hr : r < 15) (hbuf : buffers r src dst) :
    ∀ (m i : Nat) (s : MachineState), i + (m + 1) = nOwners gd.pos.U r → OwEnv s seed gd r src dst tops mg → StackSignSafe s 144 → s.pc = 0x2f4c#64 →
    s.getReg .x20 = BitVec.ofNat 64 i →
    TopRun s (seqM (ftsOwnerM seed gd.pos.nat r tops mg (gd.ch.leaf r) (gd.ch.digits r)) (m + 1) i) ((m + 1) * (F + 231)) (fun t os c =>
      t.pc = 0x2f78#64 ∧ RegsPreserved (.x20 :: callerClob) s t ∧
      MemEqOutside (owR (decide (i ≤ gd.owner r)) r (ownerBase dst r i) (ownerBase dst r (i + (m + 1))) (s.getReg .x2).toNat) s t ∧ os.length = m + 1 ∧
      (∀ j < m + 1, OwnOut t gd r dst (i + j) (os.getD j ([], 0, []))) ∧
      Cost c ((m + 1) * (C r false + 231) + if i ≤ gd.owner r then C r true - C r false else 0) ((m + 1) * B r)) := by
  have hn : nOwners gd.pos.U r ≤ 512 := (nOwners_cap gd.pos r).1.trans (by unfold nCap; split_ifs <;> decide)
  have hCle := hC_le r hr
  intro m
  induction m with
  | zero =>
    intro i s hi h hsp hpc h20
    have h1 := (ownStep_hyb hO h hsp hr hbuf hpc h20 (by omega)).map (fun o => [o])
    have e : seqM (ftsOwnerM seed gd.pos.nat r tops mg (gd.ch.leaf r) (gd.ch.digits r)) (0 + 1) i =
        (fun o => [o]) <$> ftsOwnerM seed gd.pos.nat r tops mg (gd.ch.leaf r) (gd.ch.digits r) i := by
      simp only [seqM, pure_bind, map_eq_bind_pure_comp]; rfl
    rw [e]
    refine h1.conseq (by omega) ?_
    rintro t os c ⟨o, ⟨p1, _, r1, m1, o1, c1⟩, rfl⟩ _
    rw [if_neg (by omega)] at p1
    have ho := owner_lt gd hr
    rw [show decide (i = gd.owner r) = decide (i ≤ gd.owner r) from decide_eq_decide.2 (by omega)] at m1
    have hCle := hC_le r hr
    refine ⟨p1, r1, m1, rfl, fun j hj => ?_, cost_mono c1 (by by_cases heq : i = gd.owner r <;> simp [heq] <;> (try split_ifs) <;> omega) (by omega)⟩
    obtain rfl : j = 0 := by omega
    exact o1
  | succ m ih =>
    intro i s hi h hsp hpc h20
    have h1 := ownStep_hyb hO h hsp hr hbuf hpc h20 (by omega)
    have e : seqM (ftsOwnerM seed gd.pos.nat r tops mg (gd.ch.leaf r) (gd.ch.digits r)) (m + 1 + 1) i =
        ftsOwnerM seed gd.pos.nat r tops mg (gd.ch.leaf r) (gd.ch.digits r) i >>= fun o =>
          (fun os => o :: os) <$> seqM (ftsOwnerM seed gd.pos.nat r tops mg (gd.ch.leaf r) (gd.ch.digits r)) (m + 1) (i + 1) := by
      rw [seqM]; simp only [map_eq_bind_pure_comp]; rfl
    rw [e]
    have h2 := h1.bind (ideal₂ := fun o => (fun os => o :: os) <$> seqM (ftsOwnerM seed gd.pos.nat r tops mg (gd.ch.leaf r) (gd.ch.digits r)) (m + 1) (i + 1))
      (m₂ := (m + 1) * (F + 231)) (fun t o c ht _ => (ih (i + 1) t (by omega)
        (h.next hr hbuf (Nat.le_add_right _ _) (owner_room_at (gd := gd) (by omega)) ht.2.2.1 ht.2.2.2.1)
        (by unfold StackSignSafe StackSign StackMS; rw [ht.2.2.1 .x2 (by decide)]; exact hsp)
        (ht.1.trans (if_pos (by omega))) ht.2.1).map (fun os => o :: os))
    refine h2.conseq (by rw [Nat.succ_mul (m + 1)]; omega) ?_
    rintro v l c ⟨t, o, c1, c2, ⟨_, _, r1, m1, o1, k1⟩, _, ⟨os, ⟨p2, r2, m2, l2, o2, k2⟩, rfl⟩, _, rfl⟩ _
    have g2 := r1 .x2 (by decide)
    obtain ⟨_, e2, e3⟩ := h.sp.ok
    have hdst : dst = 0xa0000 ∨ dst = 0xa8000 ∨ dst = 0xc0000 := by
      unfold buffers at hbuf; split_ifs at hbuf <;> omega
    have dlo : dst ≤ ownerBase dst r (i + 1) := Nat.le_add_right _ _
    rw [g2] at m2
    have hio : i + 1 + (m + 1) = i + (m + 1 + 1) := by omega
    have hCle := hC_le r hr
    refine ⟨p2, r1.trans r2 (fun _ h => h) (fun _ h => h), ?_, by rw [List.length_cons, l2], fun j hj => ?_,
      cost_mono (cost_add k1 k2) (by rw [Nat.succ_mul (m + 1)]; by_cases heq : i = gd.owner r <;> simp [heq] <;> (try split_ifs) <;> omega) (by rw [Nat.succ_mul (m + 1)]; omega)⟩
    · have wide : ∀ (a : Bool) lo hi, (a = true → i ≤ gd.owner r) → ownerBase dst r i ≤ lo → hi ≤ ownerBase dst r (i + (m + 1 + 1)) → ∀ n : Nat,
          (∀ x ∈ owR (decide (i ≤ gd.owner r)) r (ownerBase dst r i) (ownerBase dst r (i + (m + 1 + 1))) (s.getReg .x2).toNat, n < x.1 ∨ x.2 ≤ n) →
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
        have out : ∀ n, dst ≤ n → n + 16 < ownerBase dst r (i + 1) → ∀ x ∈ owR (decide (i + 1 ≤ gd.owner r)) r (ownerBase dst r (i + 1)) (ownerBase dst r (i + 1 + (m + 1)))
            (s.getReg .x2).toNat, n + 16 < x.1 ∨ x.2 ≤ n := fun n a b => by
          have := owner_room_at (gd := gd) (dst := dst) (r := r) (i := i + 1) (by omega)
          exact owR_far hr (by omega) (by omega) (Or.inl b) (by omega)
        rw [Nat.add_zero]
        refine ⟨q1, fun j hj => ?_, fun c => ?_, q4⟩
        · have hb := owner_room_at (gd := gd) (dst := dst) (r := r) (i := i + 1) (by omega)
          have a : dst ≤ ownerBase dst r i := Nat.le_add_right _ _
          have b : ownerBase dst r (i + 1) = ownerBase dst r i + 64 * ownerPairs r := by
            unfold ownerBase; rw [Nat.mul_succ, Nat.add_assoc]
          change j < o.1.length at hj
          have hj₀ := hj
          rw [q1] at hj
          refine ⟨node_frame m2 ?_ (out _ ?_ ?_) (q2 j hj₀).1,
            node_frame m2 ?_ (out _ ?_ ?_) (q2 j hj₀).2⟩ <;> omega
        have hcnt := edgeCount_eq r
        rw [decide_eq_false (by omega)] at m2
        have slot : ∀ j < 47, ∀ x ∈ owR false r (ownerBase dst r (i + 1)) (ownerBase dst r (i + 1 + (m + 1))) (s.getReg .x2).toNat,
            slotA j + 16 < x.1 ∨ x.2 ≤ slotA j := fun j hj =>
          owR_out (by unfold slotA; omega) (by unfold slotA; omega) (by unfold slotA; omega) (Or.inl (by unfold slotA; omega))
            (by unfold slotA; omega) (by simp only [wL, slotA, Bool.false_eq_true, if_false]; omega) (by simp only [wG, slotA, Bool.false_eq_true, if_false]; omega)
        exact ⟨fun c' => node_frame m2 (by decide) (slot 0 (by decide)) ((q3 c).1 c'),
          fun d hd => node_frame m2 (by unfold slotA; omega) (slot _ (by omega)) ((q3 c).2 d hd)⟩
      · have := o2 j (by omega)
        rw [show i + (j + 1) = i + 1 + j by omega]; exact this

theorem allOwners_hyb {F : Nat} {C : Nat → Bool → Nat} {B : Nat → Nat} (hO : OwnerSpecHyb F C B)
    (hC_le : ∀ r < 15, C r false ≤ C r true) {seed : List Node} {gd : GoodDigest} {r src dst : Nat}
    {tops : List (Node × Node)} {mg : List (List Node)} {s : MachineState} (hr : r < 15) (hbuf : buffers r src dst)
    (h : OwEnv s seed gd r src dst tops mg) (hsp : StackSignSafe s 144) (hpc : s.pc = 0x2f4c#64) (h20 : s.getReg .x20 = 0#64) :
    TopRun s (seqM (ftsOwnerM seed gd.pos.nat r tops mg (gd.ch.leaf r) (gd.ch.digits r)) (nOwners gd.pos.U r) 0) (nOwners gd.pos.U r * (F + 231)) (fun t os c =>
      t.pc = 0x2f78#64 ∧ RegsPreserved (.x20 :: callerClob) s t ∧
      MemEqOutside (owR true r (ownerBase dst r 0) (ownerBase dst r (nOwners gd.pos.U r)) (s.getReg .x2).toNat) s t ∧ os.length = nOwners gd.pos.U r ∧
      (∀ j < nOwners gd.pos.U r, OwnOut t gd r dst j (os.getD j ([], 0, []))) ∧ Cost c (nOwners gd.pos.U r * (C r false + 231) + (C r true - C r false)) (nOwners gd.pos.U r * B r)) := by
  obtain ⟨_, hc0⟩ := nOwners_cap gd.pos r
  obtain ⟨m, hm⟩ : ∃ m, nOwners gd.pos.U r = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hc0).symm⟩
  have h1 := ownLoop_hyb hO hC_le hr hbuf m 0 s (by omega) h hsp hpc h20
  rw [← hm, Nat.zero_add, decide_eq_true (Nat.zero_le _), if_pos (Nat.zero_le _)] at h1
  refine h1.conseq le_rfl fun t os c ⟨p1, r1, m1, l1, o1, c1⟩ _ =>
    ⟨p1, r1, m1, l1, fun j hj => by simpa only [Nat.zero_add] using o1 j hj, c1⟩

end Hyb

end ShrincsGolfCandidate.S2769.Machine.FtsSignP
