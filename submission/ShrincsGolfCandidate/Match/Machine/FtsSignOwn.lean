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

shrincs_block bO1 := symRun {} ((CODE_bgs_sign.drop 26).take 5) 0x3478#64 40
shrincs_block bO2 := symRun {} ((CODE_bgs_sign.drop 31).take 4) 0x348c#64 40
shrincs_block bO3 := symRun {} ((CODE_bgs_sign.drop 32).take 3) 0x3490#64 40
shrincs_block bO4 := symRun {} ((CODE_bgs_sign.drop 35).take 2) 0x349c#64 40

theorem dst_arith (i dst : Nat) (hi : i < 512) : BitVec.ofNat 64 dst + BitVec.ofNat 64 i <<< ((BitVec.ofNat 64 6).toNat % 64) = BitVec.ofNat 64 (dst + 64 * i) := by
  have e : BitVec.ofNat 64 i <<< ((BitVec.ofNat 64 6).toNat % 64) = BitVec.ofNat 64 (64 * i) :=
    (bv_shl_ofNat_eq i 6 (by decide) (by omega)).trans (congrArg _ (Nat.mul_comm _ _))
  rw [e, bv_ofNat_add]

/-- Arguments of `bgs_build_owner` for owner `i`. -/
theorem callOw {s : MachineState} {seed : BitVec 128} {gd : GoodDigest} {r src dst i : Nat} {tops : List (Node × Node)}
    (h : OwEnv s seed gd r src dst tops) (hr : r < 15) (hpc : s.pc = 0x3478#64) (h20 : s.getReg .x20 = BitVec.ofNat 64 i)
    (hi : i < 512) : ∃ t k, k ≤ 9 ∧ SafeSteps coldSignImage s k k t ∧ t.pc = SG_PC_bgs_build_owner ∧ t.getReg .x1 = 0x349c#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 r ∧ t.getReg .x11 = BitVec.ofNat 64 i ∧ t.getReg .x12 = BitVec.ofNat 64 src ∧
      t.getReg .x13 = (if decide (i = gd.owner r) then BitVec.ofNat 64 (gd.ch.leaf r) else -1) ∧
      t.getReg .x14 = BitVec.ofNat 64 (dst + 64 * i) ∧
      RegsPreserved callerClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hw : gd.owner r < 512 := lt_of_lt_of_le (owner_lt gd hr) ((nOwners_cap gd.pos r).1.trans (by unfold nCap; split_ifs <;> decide))
  have s1 := symRun_safe_sound bO1 (bsAt 26 5 (by decide)) s hpc trivial
  have r1 : RegsPreserved callerClob s (bO1.res.toState s) := SymState.regsPreserved rfl s _
  have p1 : (bO1.res.toState s).pc = if i = gd.owner r then 0x348c#64 else 0x3490#64 := by
    change (if s.getReg .x20 != s.getReg .x18 then 0x3490#64 else 0x348c#64) = _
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

theorem ownStep {F : Nat} {B : Nat → Nat} (hO : OwnerSpec F B) {s : MachineState} {seed : BitVec 128} {gd : GoodDigest} {r src dst i : Nat}
    {tops : List (Node × Node)} (h : OwEnv s seed gd r src dst tops) (hr : r < 15)
    (hbuf : src = 0xa0000 ∧ dst = 0xa8000 ∨ src = 0xa8000 ∧ dst = 0xa0000) (hpc : s.pc = 0x3478#64)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 i) (hi : i < nOwners gd.pos.U r) :
    HybridSimRun s (ftsOwnerM seed gd.pos.nat r tops (gd.ch.leaf r) (gd.ch.digits r) i) (F + 360) (fun t o c =>
      t.pc = (if i + 1 < nOwners gd.pos.U r then 0x3478#64 else 0x34a4#64) ∧ t.getReg .x20 = BitVec.ofNat 64 (i + 1) ∧
      RegsPreserved (.x20 :: callerClob) s t ∧ MemEqOutside (owR (decide (i = gd.owner r)) r (dst + 64 * i) (dst + 64 * (i + 1)) (s.getReg .x2).toNat) s t ∧
      OwnOut t gd r dst i o ∧ Cost c 12360 (B r)) := by
  have hn : nOwners gd.pos.U r ≤ 512 := (nOwners_cap gd.pos r).1.trans (by unfold nCap; split_ifs <;> decide)
  obtain ⟨u, k, hk, su, pu, u1, u10, u11, u12, u13, u14, ru, mu⟩ := callOw h hr hpc h20 (by omega)
  have u2 := ru .x2 (by decide)
  have hsp_lo : 0xe10000 + 144 ≤ (u.getReg .x2).toNat := by rw [u2]; exact h.sp.2.1
  have hsp_hi : (u.getReg .x2).toNat ≤ MEMORY_BYTES := by rw [u2]; exact h.sp.2.2
  have h1 : HybridSimRun u (ftsOwnerM seed gd.pos.nat r tops (gd.ch.leaf r) (gd.ch.digits r) i) (F + 24) (fun t o c =>
      Ret u t callerClob ([(0x1000, 0x1060), (0x4500, 0x4540), (0x5c200, 0x5c600), (dst + 64 * i, dst + 64 * (i + 1)), stk u 144] ++
        if decide (i = gd.owner r) then edgeRange r else []) ∧
      NodeAt t (BitVec.ofNat 64 (dst + 64 * i)) o.1.1 ∧ NodeAt t (BitVec.ofNat 64 (dst + 64 * i + 32)) o.1.2 ∧
      (decide (i = gd.owner r) = true → (r = 14 → NodeAt t (BitVec.ofNat 64 (slotA 0)) o.2.1) ∧
        ∀ d < roundL r, NodeAt t (BitVec.ofNat 64 (slotA (1 + ftsEdgeOff r + d))) (o.2.2.getD d 0)) ∧
      Cost c 12024 (B r)) := by
    refine HybridSimRun.of_native (pu ▸ (by decide : SG_PC_bgs_build_owner.toNat < SG_PC_COLD_BASE.toNat)) fun h_nat hp_n h1_n h2_n h3_n h4_n hin_n hmem_n => ?_
    have hro_n : RodataAt h_nat := fun j hj =>
      (hmem_n _ (by dsimp only [SafeWord, VM_HI, RODATA_LO]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans ((mu _).trans (h.ro j hj))
    have hdig_n : DigestInMem h_nat gd := by
      have hm_d : ∀ n : Nat, 0x10e0 ≤ n → n < 0x1578 → h_nat.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n h1 h2 =>
        (hmem_n _ (by dsimp only [SafeWord, VM_LO]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (mu _)
      refine ⟨(hm_d 0x10e0 (by decide) (by decide)).trans h.dig.pos, fun l hl => ?_,
        (hm_d 0x1110 (by decide) (by decide)).trans h.dig.own0, (hm_d 0x1118 (by decide) (by decide)).trans h.dig.uLog,
        fun r' hr' => ?_, fun r' hr' => ?_, fun r' => ?_⟩
      · rw [← h.dig.leaf l hl, bv_ofNat_add 0x10e0]; exact hm_d _ (by omega) (by omega)
      · rw [← h.dig.leaves r' hr', bv_ofNat_add 0x1400]; exact hm_d _ (by omega) (by omega)
      · rw [← h.dig.owners r' hr', bv_ofNat_add 0x1480]; exact hm_d _ (by omega) (by omega)
      · have := r'.isLt; rw [← h.dig.words r', bv_ofNat_add 0x1500]; exact hm_d _ (by omega) (by omega)
    have hsd_n : SkSeedInMem h_nat seed :=
      ⟨(hmem_n _ (by dsimp only [SafeWord, VM_LO]; decide)).trans ((mu _).trans h.sd.1), (hmem_n _ (by dsimp only [SafeWord, VM_LO]; decide)).trans ((mu _).trans h.sd.2)⟩
    have hds_n : FDigs h_nat r (gd.ch.digits r) := fun d hd => by
      have h4 : (S2795.caps r).length ≤ 4 := by unfold S2795.caps; split_ifs <;> decide
      rw [← h.ds d hd, show ADDR_BGS_DIGS = BitVec.ofNat 64 0x1240 from rfl, bv_ofNat_add]
      exact (hmem_n _ (by dsimp only [SafeWord, VM_LO]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (mu _)
    have htp_n : r = 14 ∨ tops.length = nOwners gd.pos.U (r + 1) ∧ TopsAt h_nat src tops := h.tp.imp id fun ⟨a, b⟩ => ⟨a, fun j hj => by
      have hlen : tops.length ≤ 512 := by rw [a]; exact (nOwners_cap gd.pos (r + 1)).1.trans (by unfold nCap; split_ifs <;> decide)
      have hsrc_bd : src + 64 * j + 56 < VM_LO := by dsimp only [VM_LO]; omega
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
      all_goals
        rw [hmem_n _ (by dsimp only [SafeWord, VM_LO] at hsrc_bd ⊢; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (8#64 : Word).toNat = 8 from rfl, show (16#64 : Word).toNat = 16 from rfl]; omega), mu]
        first | exact (b j hj).1.1 | exact (b j hj).1.2.1 | exact (b j hj).1.2.2 | exact (b j hj).2.1 | exact (b j hj).2.2.1 | exact (b j hj).2.2.2⟩
    have hrun := hO h_nat (hp_n.trans pu) (h3_n.trans ((ru .x3 (by decide)).trans h.h3)) (h4_n.trans ((ru .x4 (by decide)).trans h.h4)) seed gd r i src dst tops (decide (i = gd.owner r)) hr hi
      hro_n hdig_n hsd_n hds_n hbuf htp_n
      ⟨by rw [h2_n, u2]; exact h.sp.1, by rw [h2_n]; omega, by rw [h2_n]; omega⟩ (by rw [h2_n, u2]; exact h.hi)
      ((hin_n .x10 (by decide)).trans u10) ((hin_n .x11 (by decide)).trans u11) ((hin_n .x12 (by decide)).trans u12)
      ((hin_n .x13 (by decide)).trans u13) ((hin_n .x14 (by decide)).trans u14)
    refine hrun.conseq le_rfl ?_
    rintro t_nat o c ⟨⟨q1, q2, q3⟩, q4, q5, q6, q7⟩ _
    have hvm : ∀ a : Word, ¬SafeWord a → t_nat.getMem a = h_nat.getMem a := by
      refine memEqOutside_preserves_vm q3 fun rng hrng => ?_
      rcases List.mem_append.1 hrng with hrng | hrng
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
        rcases hrng with rfl | rfl | rfl | rfl | rfl
        · left; dsimp only [VM_LO]; omega
        · left; dsimp only [VM_LO]; omega
        · left; dsimp only [VM_LO]; omega
        · left; dsimp only [VM_LO]; omega
        · right; rw [stk, h2_n]; dsimp only [VM_HI]; omega
      · split_ifs at hrng with hc
        · simp only [edgeRange, List.mem_cons, List.not_mem_nil, or_false] at hrng
          have hoff := off_le r hr
          rcases hrng with rfl | rfl
          · left; dsimp only [VM_LO, slotA]; omega
          · left; dsimp only [VM_LO, slotA]; split_ifs <;> omega
        · cases hrng
    have hdst_bd : dst + 64 * i + 56 < VM_LO := by dsimp only [VM_LO]; omega
    have hoff := off_le r hr
    refine ⟨by rw [q1, h1_n]; decide, q2, hvm, guestAfterNative_ret u h_nat t_nat callerClob _ nativeOutRegs_sub_callerClob hmem_n (by simpa [stk, h2_n] using q3),
      ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun hc => ?_, ⟨by have := q7.1; dsimp only; omega, q7.2⟩⟩
    · rw [guestAfterNative_getMem_safe u t_nat (by dsimp only [SafeWord, VM_LO] at hdst_bd ⊢; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; exact q4.1
    · rw [guestAfterNative_getMem_safe u t_nat (by dsimp only [SafeWord, VM_LO] at hdst_bd ⊢; rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), show (8#64 : Word).toNat = 8 from rfl]; omega)]; exact q4.2.1
    · rw [guestAfterNative_getMem_safe u t_nat (by dsimp only [SafeWord, VM_LO] at hdst_bd ⊢; rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), show (16#64 : Word).toNat = 16 from rfl]; omega)]; exact q4.2.2
    · rw [guestAfterNative_getMem_safe u t_nat (by dsimp only [SafeWord, VM_LO] at hdst_bd ⊢; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; exact q5.1
    · rw [guestAfterNative_getMem_safe u t_nat (by dsimp only [SafeWord, VM_LO] at hdst_bd ⊢; rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), show (8#64 : Word).toNat = 8 from rfl]; omega)]; exact q5.2.1
    · rw [guestAfterNative_getMem_safe u t_nat (by dsimp only [SafeWord, VM_LO] at hdst_bd ⊢; rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), show (16#64 : Word).toNat = 16 from rfl]; omega)]; exact q5.2.2
    · obtain ⟨g1, g2⟩ := q6 hc
      refine ⟨fun h14 => ⟨?_, ?_, ?_⟩, fun d hd => ⟨?_, ?_, ?_⟩⟩
      · rw [guestAfterNative_getMem_safe u t_nat (by dsimp only [SafeWord, VM_LO, slotA]; decide)]; exact (g1 h14).1
      · rw [guestAfterNative_getMem_safe u t_nat (by dsimp only [SafeWord, VM_LO, slotA]; decide)]; exact (g1 h14).2.1
      · rw [guestAfterNative_getMem_safe u t_nat (by dsimp only [SafeWord, VM_LO, slotA]; decide)]; exact (g1 h14).2.2
      · rw [guestAfterNative_getMem_safe u t_nat (by dsimp only [SafeWord, VM_LO, slotA]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; exact (g2 d hd).1
      · rw [guestAfterNative_getMem_safe u t_nat (by dsimp only [SafeWord, VM_LO, slotA]; rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), show (8#64 : Word).toNat = 8 from rfl]; omega)]; exact (g2 d hd).2.1
      · rw [guestAfterNative_getMem_safe u t_nat (by dsimp only [SafeWord, VM_LO, slotA]; rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), show (16#64 : Word).toNat = 16 from rfl]; omega)]; exact (g2 d hd).2.2
  have h2 := (HybridSimRun.steps_then su h1).map (normO r)
  rw [owner_norm] at h2
  refine HybridSimRun.conseq (m₁ := 30 * k + (F + 24) + 30 * 2) (HybridSimRun.then_steps_var (M := 2) h2 ?_) (by omega) (fun t a c h _ => h)
  rintro t o c ⟨o, ⟨c, ⟨⟨pt, rt, mt⟩, n1, n2, n3, hc⟩, _, rfl⟩, rfl⟩ _
  have pt' : t.pc = 0x349c#64 := by rw [pt, u1]; rfl
  have t20 : t.getReg .x20 = BitVec.ofNat 64 i := by rw [rt _ (by decide), ru _ (by decide), h20]
  have t21 : t.getReg .x21 = BitVec.ofNat 64 (nOwners gd.pos.U r) := by rw [rt _ (by decide), ru _ (by decide), h.h21]
  have rst : RegsPreserved (.x20 :: callerClob) s t := ru.trans rt (by decide) (by decide)
  refine ⟨2, 2, _, le_rfl, symRun_safe_sound bO4 (bsAt 35 2 (by decide)) t pt' trivial, ?_, ?_, ?_, ?_, ⟨n1, n2, fun c => ?_, normL_length _ _⟩, ?_⟩
  · change (if (t.getReg .x20 + 1#64).ult (t.getReg .x21) then 0x3478#64 else 0x34a4#64) = _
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
  · exact cost_mono (cost_add (cost_add (cost_steps (K := 270) (by omega)) hc) (cost_steps (K := 60) (by decide))) (by omega) (by omega)

theorem NodeAt.same {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) {a : Word} {nd : Node} (g : NodeAt s a nd) : NodeAt t a nd :=
  ⟨(h _).trans g.1, (h _).trans g.2.1, (h _).trans g.2.2⟩

/-- The whole loop, from owner `i`. -/
theorem ownLoop {F : Nat} {B : Nat → Nat} (hO : OwnerSpec F B) {seed : BitVec 128} {gd : GoodDigest} {r src dst : Nat}
    {tops : List (Node × Node)} (hr : r < 15) (hbuf : src = 0xa0000 ∧ dst = 0xa8000 ∨ src = 0xa8000 ∧ dst = 0xa0000) :
    ∀ (m i : Nat) (s : MachineState), i + (m + 1) = nOwners gd.pos.U r → OwEnv s seed gd r src dst tops → s.pc = 0x3478#64 →
    s.getReg .x20 = BitVec.ofNat 64 i →
    HybridSimRun s (seqM (ftsOwnerM seed gd.pos.nat r tops (gd.ch.leaf r) (gd.ch.digits r)) (m + 1) i) ((m + 1) * (F + 360)) (fun t os c =>
      t.pc = 0x34a4#64 ∧ RegsPreserved (.x20 :: callerClob) s t ∧
      MemEqOutside (owR (decide (i ≤ gd.owner r)) r (dst + 64 * i) (dst + 64 * (i + (m + 1))) (s.getReg .x2).toNat) s t ∧ os.length = m + 1 ∧
      (∀ j < m + 1, OwnOut t gd r dst (i + j) (os.getD j ((0, 0), 0, []))) ∧ Cost c ((m + 1) * 12360) ((m + 1) * B r)) := by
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
    have e : seqM (ftsOwnerM seed gd.pos.nat r tops (gd.ch.leaf r) (gd.ch.digits r)) (m + 1 + 1) i =
        ftsOwnerM seed gd.pos.nat r tops (gd.ch.leaf r) (gd.ch.digits r) i >>= fun o =>
          (fun os => o :: os) <$> seqM (ftsOwnerM seed gd.pos.nat r tops (gd.ch.leaf r) (gd.ch.digits r)) (m + 1) (i + 1) := by
      rw [seqM]; simp only [map_eq_bind_pure_comp]; rfl
    rw [e]
    have h2 := h1.bind (ideal₂ := fun o => (fun os => o :: os) <$> seqM (ftsOwnerM seed gd.pos.nat r tops (gd.ch.leaf r) (gd.ch.digits r)) (m + 1) (i + 1))
      (m₂ := (m + 1) * (F + 360)) (fun t o c ht _ => (ih (i + 1) t (by omega)
        (h.next hr hbuf (Nat.le_add_right _ _) (by omega) ht.2.2.1 ht.2.2.2.1)
        (ht.1.trans (if_pos (by omega))) ht.2.1).map (fun os => o :: os))
    refine h2.conseq (by rw [Nat.succ_mul (m + 1)]; omega) ?_
    rintro v l c ⟨t, o, c1, c2, ⟨_, _, r1, m1, o1, k1⟩, _, ⟨os, ⟨p2, r2, m2, l2, o2, k2⟩, rfl⟩, _, rfl⟩ _
    have g2 := r1 .x2 (by decide)
    obtain ⟨_, e2, e3⟩ := h.sp
    rw [g2] at m2
    have hio : i + 1 + (m + 1) = i + (m + 1 + 1) := by omega
    refine ⟨p2, r1.trans r2 (fun _ h => h) (fun _ h => h), ?_, by rw [List.length_cons, l2], fun j hj => ?_,
      cost_mono (cost_add k1 k2) (by omega) (by rw [Nat.succ_mul (m + 1)]; omega)⟩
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
