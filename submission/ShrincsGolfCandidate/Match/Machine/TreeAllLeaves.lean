import ShrincsGolfCandidate.Match.Machine.TreeAllOne

/-! # Lane T2: the leaf loop of `ht_tree` -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000


section
variable {image : Image} {T : TreeEnt} (hT : TreeAt image T) {s : MachineState} {F l tree H M : Nat} {pr op : Word} {seed : BitVec 128} {pre : Option Pre}
  {opn : Option Nat} {ds : List Nat} (C : TreeCtx s F l tree H M pr op seed pre opn ds)
include C hT

/-- Leaf `i`, from `tr_have` to the next round. -/
theorem leaf_step (co : List Nat) (cb : Word) (hcb : cb = ADDR_COEF_A ∨ cb = ADDR_COEF_B) (i : Nat) (xs : List (Node × List Node)) (t : MachineState)
    (hi : i < htN l) (I : LeavesInv F l tree H M pr op opn s i xs t) (hpc : t.pc = T.ht_tree + 0x84#64) (h23 : t.getReg .x23 = cb) (hco : CoefAt t cb co) :
    SimRun image t (leaf1M l tree pre ds co i) 41138 (fun u a c => u.pc = T.ht_tree + (if i + 1 < htN l then 0x50#64 else 0x110#64) ∧
      LeavesInv F l tree H M pr op opn s (i + 1) (xs ++ [a]) u ∧ u.getReg .x23 = cb ∧ CoefAt u cb co ∧ Cost c 48538 (htL l * (htW l - 1) + 2 + dblN l)) := by
  have hN := htN_bd C.hl
  have hb := leafSlot_bd C.hl hi
  have hoR := opR_bd C.hl opn
  have hF := C.Flo; have hMl := C.Mlo; have hMh := C.Mhi; have hH := C.hH; have hF8 := C.F8
  have hmb : MEMORY_BYTES = 16777216 := rfl
  rw [hmb] at hMh
  have hhb : htHeight l ≤ 10 := by rcases layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
  refine (SimRun.then_steps_var (M := 26) (getLeaf_spec hT C co cb hcb i xs t hi I hpc h23 hco) ?_).conseq le_rfl (fun _ _ _ h _ => h)
  rintro t1 a c ⟨p1, v1, r1, m1, lt1, o1, c1⟩ _
  have hiR : (if opn = some i then opR l opn else (0, 0)) = (0, 0) ∨ 0x2000 ≤ (if opn = some i then opR l opn else (0, 0)).1 ∧
      (if opn = some i then opR l opn else (0, 0)).2 ≤ 0x30a0 ∧ (if opn = some i then opR l opn else (0, 0)) = opR l opn ∧ opn = some i := by
    by_cases ho : opn = some i
    · rw [if_pos ho]
      rcases hoR with ⟨e, _⟩ | ⟨e1, e2, _⟩
      · rw [ho] at e; exact absurd e (by simp)
      · exact Or.inr ⟨e1, e2, rfl, ho⟩
    · exact Or.inl (if_neg ho)
  generalize (if opn = some i then opR l opn else (0, 0)) = iR at m1 hiR
  have kR : ∀ r ∈ [Reg.x2, .x3, .x8, .x9, .x18, .x19, .x20, .x21, .x22], r ∉ callerClob := by decide
  have mem1 : MemEqOutside (treeW F l H opn) s t1 := fun b hb => by
    rw [m1 b, I.mem b hb]
    simp only [treeW] at hb; rngs at hb ⊢
    refine ⟨hb.1, hb.2.1, hb.2.2.1, ?_, by omega⟩
    rcases hiR with e | ⟨_, _, e, _⟩
    · rw [e]; exact Or.inr (Nat.zero_le _)
    · rw [e]; exact hb.2.2.2.2.2.1
  have R1 := I.regs.keep r1 kR
  obtain ⟨t2, a2, p2, r2, m2, x10, x11, x13, x14, x15⟩ := trR_spec hT t1 p1 R1 (C.still mem1).1 C.M8 C.Mhi
  obtain ⟨t3, a3, p3, ra3, r3, m3⟩ := call_step hT.ht_tree_c2 t2 p2
  obtain ⟨t4, a4, y10, y11, p4, r4, m4⟩ := leafPos_spec hT.leaf_pos t3 p3 l i C.hl hi ((r3 _ (by decide)).trans x10) ((r3 _ (by decide)).trans x11)
  have M4 : ∀ b, t4.getMem b = t1.getMem b := fun b => (m4 b (by simp)).trans ((m3 b).trans (m2 b))
  have R4 : RegsPreserved callerClob t1 t4 := (r2.trans r3 (c := callerClob) (by decide) (by decide)).trans r4 (fun _ h => h) (by decide)
  obtain ⟨t5, a5, p5, r5, m5, z22, g0, g8, g16⟩ := trS_spec hT t4 (by rw [p4, ra3, BitVec.add_assoc]; rfl) (R1.keep R4 kR)
    (C.still (fun b hb => (M4 b).trans (mem1 b hb))).1 C.M8 (by omega) C.Mhi (by omega) (by omega) hb.2.2.1 hhb hb.2.2.2 (by omega) hN y10 y11
  have k4 : ∀ r ∈ [Reg.x13, .x14, .x15], t4.getReg r = t2.getReg r := by
    intro r hr
    have h1 : ∀ r ∈ [Reg.x13, .x14, .x15], r ∉ [Reg.x5, .x10, .x11] ∧ r ∉ [Reg.x1] := by decide
    exact (r4 r (h1 r hr).1).trans (r3 r (h1 r hr).2)
  have R5 : RegsPreserved (.x22 :: callerClob) t t5 :=
    ((r1.trans R4 (fun _ h => h) (fun _ h => h)).trans r5 (c := .x22 :: callerClob) (fun _ h => List.mem_cons_of_mem _ h) (by decide))
  have M5 : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), iR, (F - 160, F), (H + 32 * leafSlot l i, H + 32 * leafSlot l i + 32)] t t5 := fun b hb => by
    rngs at hb
    rw [m5 b (by rngs; exact hb.2.2.2.2.2), M4, m1 b (by rngs; exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1⟩)]
  have hlen := I.len
  have hiR' : iR = (0, 0) ∨ 0x2000 ≤ iR.1 ∧ iR.2 ≤ 0x30a0 := hiR.imp id fun h => ⟨h.1, h.2.1⟩
  -- addresses that this round leaves alone
  have K : ∀ b : Word, (0x1780 ≤ b.toNat ∧ b.toNat < 0x2000 ∨ 0x30a0 ≤ b.toNat ∧ b.toNat < 0x3600 ∨ 0x38d0 ≤ b.toNat) → (b.toNat < F - 160 ∨ F ≤ b.toNat) →
      (b.toNat < H + 32 * leafSlot l i ∨ H + 32 * leafSlot l i + 32 ≤ b.toNat) → t5.getMem b = t.getMem b := fun b h1 h2 h3 => M5 b (by
    rngs
    refine ⟨by omega, by omega, by omega, ?_, h2, h3⟩
    rcases hiR' with e | e
    · rw [e]; exact Or.inr (Nat.zero_le _)
    · omega)
  refine ⟨26, 26, t5, le_rfl, Steps.of_eq (((a2.trans a3).trans a4).trans a5) rfl rfl, p5, ?_, (R5 _ (by decide)).trans h23, ?_,
    cost_mono (cost_add c1 (cost_steps _ _)) (by omega) (by omega)⟩
  · have S := I.regs
    refine ⟨⟨(R5 _ (by decide)).trans S.r2, (R5 _ (by decide)).trans S.r3, (R5 _ (by decide)).trans S.r8, (R5 _ (by decide)).trans S.r9, (R5 _ (by decide)).trans S.r18,
      (R5 _ (by decide)).trans S.r19, (R5 _ (by decide)).trans S.r20, (R5 _ (by decide)).trans S.r21, z22⟩,
      I.keep.trans R5 (fun _ h => h) (by decide), fun b hb' => ?_, fun p hp => ?_, ?_, by simp [hlen], ?_, fun j hj => ?_, fun lf hlf hj c hc => ?_⟩
    · have hb'' := hb'
      simp only [treeW] at hb''; rngs at hb''
      rw [m5 b (by rngs; omega), M4, mem1 b hb']
    · have h104 : p.2 ≤ 80 := by revert p; decide
      rw [K _ (by natw; omega) (by natw; omega) (by natw; omega)]
      exact I.saved p hp
    · rw [K _ (by natw; omega) (by natw; omega) (by natw; omega)]
      exact I.tab
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact I.lt x h
      · rw [List.mem_singleton.mp h]; exact lt1
    · rw [getD_snoc _ _ _ _ (by omega), hlen]
      split_ifs with h
      · have hne := leafSlot_inj C.hl (by omega : j < htN l) hi (by omega)
        have hbj := leafSlot_bd C.hl (by omega : j < htN l)
        obtain ⟨e0, e8, e16⟩ := I.nodes j h
        refine ⟨?_, ?_, ?_⟩ <;> rw [K _ (by natw; omega) (by natw; omega) (by natw; omega)] <;> assumption
      · obtain rfl : j = i := by omega
        exact ⟨g0.trans ((k4 _ (by decide)).trans (x13.trans v1.1)), g8.trans ((k4 _ (by decide)).trans (x14.trans v1.2.1)),
          g16.trans ((k4 _ (by decide)).trans (x15.trans v1.2.2))⟩
    · have hso : htChainOff l + htL l ≤ 132 := by rcases layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
      have hsl : slotA (1 + htChainOff l + c) = 0x2000 + 32 * (1 + htChainOff l + c) := rfl
      rw [getD_snoc _ _ _ _ (by omega), hlen]
      split_ifs with h
      · have e : iR = (0, 0) := by
          rcases hiR with e | ⟨_, _, _, e⟩
          · exact e
          · rw [hlf] at e; exact absurd (Option.some.inj e) (by omega)
        refine (I.opened lf hlf h c hc).of_memEqOutside M5 ?_ ?_ ?_ <;> rw [hsl, e] <;> rngs <;> natw <;> omega
      · obtain rfl : lf = i := by omega
        refine (o1 hlf c hc).of_memEqOutside (fun b hb => (m5 b hb).trans (M4 b)) ?_ ?_ ?_ <;> rw [hsl] <;> rngs <;> natw <;> omega
  · have hcl := hco.len
    have hbn : cb.toNat = 0x4100 ∨ cb.toNat = 0x4300 := by rcases hcb with rfl | rfl <;> decide
    refine coef_keep M5 hco (cbuf hcb) ?_
    rngs
    refine ⟨by omega, by omega, by omega, ?_, by omega, by omega⟩
    rcases hiR' with e | e
    · rw [e]; exact Or.inr (Nat.zero_le _)
    · omega

/-- Coefficients of a group: the known ones, or a call of `coefs`. -/
def coM (seed : BitVec 128) (l tree : Nat) (pre : Option Pre) (g : Nat) : OracleComp HashSpec (List Nat) :=
  match pre with
  | some p => if p.lf / 4 = g then pure p.coefs else coefsM seed l tree g
  | none => coefsM seed l tree g

theorem group_head (g : Nat) (xs : List (Node × List Node)) (t : MachineState) (hg : 4 * g < htN l) (I : LeavesInv F l tree H M pr op opn s (4 * g) xs t)
    (hpc : t.pc = T.ht_tree + 0x50#64) :
    SimRun image t (coM seed l tree pre g) 32013 (fun u co c => u.pc = T.ht_tree + 0x84#64 ∧ LeavesInv F l tree H M pr op opn s (4 * g) xs u ∧
      (∃ cb, (cb = ADDR_COEF_A ∨ cb = ADDR_COEF_B) ∧ u.getReg .x23 = cb ∧ CoefAt u cb co) ∧ Cost c 32013 5) := by
  have hN := htN_bd C.hl
  have hF := C.Flo; have hMl := C.Mlo; have hFh := C.Fhi; have hH := C.hH; have hF8 := C.F8
  have hmb : MEMORY_BYTES = 16777216 := rfl
  -- the invariant only needs registers and untouched memory
  have keepI : ∀ u : MachineState, RegsPreserved (.x23 :: callerClob) t u →
      MemEqOutside [(0x1000, 0x1040), (0x4000, 0x40a0), (0x4100, 0x4228), (F - 160, F)] t u → LeavesInv F l tree H M pr op opn s (4 * g) xs u := by
    intro u hr hm
    have K : ∀ b : Word, (0x1780 ≤ b.toNat ∧ b.toNat < 0x3600 ∨ 0x38d0 ≤ b.toNat ∧ b.toNat < 0x4000 ∨ 0x4228 ≤ b.toNat) → (b.toNat < F - 160 ∨ F ≤ b.toNat) → u.getMem b = t.getMem b :=
      fun b h1 h2 => hm b (by rngs; omega)
    refine ⟨I.regs.keep hr (by decide), I.keep.trans hr (fun _ h => h) (by decide), fun b hb => ?_, fun p hp => ?_, ?_, I.len, I.lt, fun j hj => ?_, fun lf hlf hj c hc => ?_⟩
    · have hb'' := hb
      simp only [treeW] at hb''; rngs at hb''
      rw [hm b (by rngs; omega), I.mem b hb]
    · have h104 : p.2 ≤ 80 := by revert p; decide
      rw [K _ (by natw; omega) (by natw; omega)]
      exact I.saved p hp
    · rw [K _ (by natw; omega) (by natw; omega)]
      exact I.tab
    · have hbj := leafSlot_bd C.hl (by omega : j < htN l)
      obtain ⟨e0, e8, e16⟩ := I.nodes j hj
      refine ⟨?_, ?_, ?_⟩ <;> rw [K _ (by natw; omega) (by natw; omega)] <;> assumption
    · have hso : htChainOff l + htL l ≤ 132 := by rcases layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
      have hsl : slotA (1 + htChainOff l + c) = 0x2000 + 32 * (1 + htChainOff l + c) := rfl
      have e := I.opened lf hlf hj c hc
      rw [hsl] at e ⊢
      obtain ⟨e0, e8, e16⟩ := e
      refine ⟨?_, ?_, ?_⟩ <;> rw [K _ (by natw; omega) (by natw; omega)] <;> assumption
  obtain ⟨t1, a1, p1, r1, m1⟩ := trA_spec hT t hpc I.regs
  rw [if_pos (by omega)] at p1
  have R1 := I.regs.keep r1 (by decide)
  obtain ⟨t2, a2, p2, r2, m2, x12, x23⟩ := trB_spec hT t1 p1 R1 (by omega)
  rw [Nat.mul_div_cancel_left _ (by decide)] at p2 x12
  have R12 : RegsPreserved (.x23 :: callerClob) t t2 := r1.trans r2 (by decide) (by decide)
  have M2 : ∀ b, t2.getMem b = t.getMem b := fun b => (m2 b).trans (m1 b)
  have I2 := keepI t2 R12 (fun b _ => M2 b)
  by_cases hp : ∃ p, pre = some p ∧ p.lf / 4 = g
  · rw [if_pos ((C.hprg g (by omega)).mpr hp)] at p2
    obtain ⟨p, hp, hpg⟩ := hp
    rw [show coM seed l tree pre g = pure p.coefs by rw [hp]; exact if_pos hpg]
    refine (SimRun.of_steps_val _ (a1.trans a2)).conseq (by decide) ?_
    rintro u a c ⟨rfl, rfl, rfl⟩ _
    exact ⟨p2, I2, ⟨_, Or.inr rfl, x23, ((C.still I2.mem).2.2.1 p hp).2⟩, cost_mono (cost_steps _ _) (by decide) (Nat.zero_le _)⟩
  · rw [if_neg (fun h => hp ((C.hprg g (by omega)).mp h))] at p2
    have hM : coM seed l tree pre g = coefsM seed l tree g := by
      unfold coM
      cases pre with
      | none => rfl
      | some p => exact if_neg fun h => hp ⟨p, rfl, h⟩
    rw [hM]
    obtain ⟨t3, a3, p3, r3, m3, x10, x11, x13, x14, y23⟩ := trC_spec hT t2 p2 I2.regs (C.still I2.mem).1 C.M8 C.Mhi x23
    obtain ⟨t4, a4, p4, ra4, r4, m4⟩ := call_step hT.ht_tree_c0 t3 p3
    have k4 : ∀ r ≠ Reg.x1, t4.getReg r = t3.getReg r := fun r hr => r4 r (by simpa using hr)
    have R4 : RegsPreserved (.x23 :: callerClob) t t4 := (R12.trans r3 (fun _ h => h) (by decide)).trans r4 (fun _ h => h) (by decide)
    have M4 : ∀ b, t4.getMem b = t.getMem b := fun b => (m4 b).trans ((m3 b).trans (M2 b))
    have I4 := keepI t4 R4 (fun b _ => M4 b)
    have sp4 : (t4.getReg .x2).toNat = F := by rw [I4.regs.r2, BitVec.toNat_ofNat]; omega
    have run := coefs_spec hT.field t4 p4 seed l tree g ADDR_COEF_A C.hl (by unfold nGrps; omega) (Or.inl rfl)
      ⟨by rw [sp4]; exact hF8, by rw [sp4]; omega, by rw [sp4]; omega⟩ I4.regs.r3 (C.still I4.mem).2.1 ((k4 _ (by decide)).trans x10) ((k4 _ (by decide)).trans x11)
      ((k4 _ (by decide)).trans ((r3 _ (by decide)).trans x12)) ((k4 _ (by decide)).trans x13) ((k4 _ (by decide)).trans x14)
    refine steps_run (((a1.trans a2).trans a3).trans a4) (run.conseq (m₂ := 32000) le_rfl ?_) (by decide)
    rintro u co c ⟨⟨q1, q2, q3⟩, q4, _, q6⟩ _
    refine ⟨by rw [q1, ra4, BitVec.add_assoc]; rfl, keepI u (R4.trans q2 (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h)) (fun b hb => ?_),
      ⟨_, Or.inl rfl, (q2 _ (by decide)).trans ((k4 _ (by decide)).trans y23), q4⟩, cost_mono (cost_add (cost_steps _ _) q6) (by decide) (by decide)⟩
    rw [q3 b, M4]
    rngs at hb ⊢
    rw [stk, sp4, show ADDR_COEF_A.toNat = 0x4100 from rfl]
    omega

/-- One group of up to four leaves. -/
theorem group_step (g : Nat) (xs : List (Node × List Node)) (t : MachineState) (hg : 4 * g < htN l) (I : LeavesInv F l tree H M pr op opn s (4 * g) xs t)
    (hpc : t.pc = T.ht_tree + 0x50#64) :
    SimRun image t (coM seed l tree pre g >>= fun co => seqM (fun j => leaf1M l tree pre ds co (4 * g + j)) (grpLeaves l g) 0) 196573 (fun u ys c =>
      u.pc = T.ht_tree + (if 4 * g + grpLeaves l g < htN l then 0x50#64 else 0x110#64) ∧ LeavesInv F l tree H M pr op opn s (4 * g + grpLeaves l g) (xs ++ ys) u ∧
      Cost c 226173 (4 * (htL l * (htW l - 1) + 2 + dblN l) + 5)) := by
  have hgl : grpLeaves l g = min 4 (htN l - 4 * g) := rfl
  refine (VfCommonHelpers.SimRun.bind_flat (m₂ := 4 * 41140) (group_head hT C g xs t hg I hpc) ?_).conseq (by decide) (fun _ _ _ h _ => h)
  rintro t1 co c1 ⟨p1, I1, ⟨cb, hcb, h23, hco⟩, hc1⟩ _
  have loop := seqM_run (image := image) (f := fun j => leaf1M l tree pre ds co (4 * g + j)) (n := grpLeaves l g) (m := 41140) (K := 48540) (B := htL l * (htW l - 1) + 2 + dblN l)
    (I := fun j ys u => u.pc = T.ht_tree + (if j < grpLeaves l g then 0x84#64 else if 4 * g + j < htN l then 0x50#64 else 0x110#64) ∧
      LeavesInv F l tree H M pr op opn s (4 * g + j) (xs ++ ys) u ∧ u.getReg .x23 = cb ∧ CoefAt u cb co) ?_
    (grpLeaves l g) 0 [] t1 (by omega) ⟨by rw [p1, if_pos (by omega)], by rwa [List.append_nil], h23, hco⟩
  · have hb1 : grpLeaves l g * 41140 ≤ 4 * 41140 := Nat.mul_le_mul_right _ (by omega)
    refine loop.conseq hb1 ?_
    rintro u ys c ⟨⟨q1, q2, _, _⟩, hc⟩ _
    rw [if_neg (by omega)] at q1
    have hb2 : grpLeaves l g * 48540 ≤ 4 * 48540 := Nat.mul_le_mul_right _ (by omega)
    have hb3 : grpLeaves l g * (htL l * (htW l - 1) + 2 + dblN l) ≤ 4 * (htL l * (htW l - 1) + 2 + dblN l) := Nat.mul_le_mul_right _ (by omega)
    exact ⟨q1, by simpa using q2, cost_mono (cost_add hc1 hc) (by omega) (by omega)⟩
  · rintro j ys u hj ⟨q1, q2, q3, q4⟩
    rw [if_pos hj] at q1
    refine (SimRun.then_steps_var (M := 2) (leaf_step hT C co cb hcb (4 * g + j) (xs ++ ys) u (by omega) q2 q1 q3 q4) ?_).conseq le_rfl (fun _ _ _ h _ => h)
    rintro v a c ⟨e1, e2, e3, e4, e5⟩ _
    rw [List.append_assoc] at e2
    by_cases hj' : j + 1 < grpLeaves l g
    · rw [if_pos (by omega)] at e1
      obtain ⟨w, b1, b2, b3, b4⟩ := trA_spec hT v e1 e2.regs
      rw [if_neg (by omega)] at b2
      refine ⟨2, 2, w, le_rfl, b1, ⟨by rw [b2, if_pos hj'], ?_, (b3 _ (by decide)).trans e3, coef_keep (rs := []) (fun a _ => b4 a) e4 (cbuf hcb) (by simp)⟩,
        cost_mono (cost_add e5 (cost_steps _ _)) (by omega) (by omega)⟩
      have nk : ∀ {a : Word} {nd : Node}, NodeAt v a nd → NodeAt w a nd := fun h => ⟨(b4 _).trans h.1, (b4 _).trans h.2.1, (b4 _).trans h.2.2⟩
      exact ⟨e2.regs.keep b3 (by decide), e2.keep.trans b3 (fun _ h => h) (by decide), fun b hb => (b4 b).trans (e2.mem b hb), fun p hp => (b4 _).trans (e2.saved p hp), (b4 _).trans e2.tab,
        e2.len, e2.lt, fun j hj => nk (e2.nodes j hj), fun lf h1 h2 c hc => nk (e2.opened lf h1 h2 c hc)⟩
    · exact ⟨0, 0, v, by decide, Steps.refl _, ⟨by rw [e1, if_neg hj']; rfl, e2, e3, e4⟩, cost_mono (cost_add e5 (cost_steps _ _)) (by omega) (by omega)⟩

theorem leaves_run (t : MachineState) (I : LeavesInv F l tree H M pr op opn s 0 [] t) (hpc : t.pc = T.ht_tree + 0x50#64) :
    SimRun image t (htLeavesM seed l tree pre ds) (nGrps l * 196573) (fun u xs c => u.pc = T.ht_tree + 0x110#64 ∧
      LeavesInv F l tree H M pr op opn s (htN l) xs u ∧ Cost c (nGrps l * 226173) (nGrps l * (4 * (htL l * (htW l - 1) + 2 + dblN l) + 5))) := by
  have e : htLeavesM seed l tree pre ds = List.flatten <$> seqM (fun g => coM seed l tree pre g >>= fun co =>
      seqM (fun j => leaf1M l tree pre ds co (4 * g + j)) (grpLeaves l g) 0) (nGrps l) 0 := by
    rw [map_eq_bind_pure_comp]
    cases pre with
    | none => rfl
    | some p =>
      unfold htLeavesM
      refine congrArg (fun f => seqM f (nGrps l) 0 >>= pure ∘ List.flatten) (funext fun g => ?_)
      simp only [coM, leaf1M]
      split_ifs <;> rfl
  have hN0 : 0 < htN l := by rcases layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
  have hgn : nGrps l = (htN l + 3) / 4 := rfl
  have loop := seqM_run (image := image) (n := nGrps l) (m := 196573) (K := 226173) (B := 4 * (htL l * (htW l - 1) + 2 + dblN l) + 5)
    (f := fun g => coM seed l tree pre g >>= fun co => seqM (fun j => leaf1M l tree pre ds co (4 * g + j)) (grpLeaves l g) 0)
    (I := fun g xss u => u.pc = T.ht_tree + (if 4 * g < htN l then 0x50#64 else 0x110#64) ∧ LeavesInv F l tree H M pr op opn s (min (4 * g) (htN l)) xss.flatten u) ?_
    (nGrps l) 0 [] t (by omega) ⟨by rw [hpc, if_pos (by omega)], by rw [Nat.mul_zero, Nat.zero_min]; exact I⟩
  · rw [e]
    refine (loop.map List.flatten).conseq le_rfl ?_
    rintro u ys c ⟨xss, ⟨⟨q1, q2⟩, q3⟩, rfl⟩ _
    rw [if_neg (by omega)] at q1
    rw [Nat.min_eq_right (by omega), List.nil_append] at q2
    exact ⟨q1, q2, q3⟩
  · rintro g xss u hg ⟨q1, q2⟩
    have hgl : grpLeaves l g = min 4 (htN l - 4 * g) := rfl
    rw [if_pos (by omega)] at q1
    rw [Nat.min_eq_left (by omega)] at q2
    refine (group_step hT C g _ u (by omega) q2 q1).conseq le_rfl ?_
    rintro v ys c ⟨e1, e2, e3⟩ _
    refine ⟨⟨?_, ?_⟩, e3⟩
    · rw [e1]
      by_cases h : 4 * g + grpLeaves l g < htN l
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]
    · rw [List.flatten_append, List.flatten_singleton, show min (4 * (g + 1)) (htN l) = 4 * g + grpLeaves l g by omega]
      exact e2

end


section HybTreeLeaves

open ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.HybridSafe
open ShrincsGolfCandidate.S2769.Machine.SgNat
open ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.SgNatWrap

def grpStepsHyb (l : Nat) : Nat := 108900 + 4 * (leafStepsHyb l 0 + 1300)
def grpCycHyb (l : Nat) : Nat := 108900 + 4 * (leafCycHyb l 0 + 1300)

def oneBonus (target : Option Nat) (i k D : Nat) : Nat :=
  match target with | some tg => if i ≤ tg ∧ tg < i + k then D else 0 | none => 0

/-- `seqM` loop under `HybRun` where at most one index `target` incurs an extra `D` steps & cycles. -/
theorem hyb_seqM_run_one {α : Type} {f : Nat → OracleComp HashSpec α} {n m K B D : Nat} {target : Option Nat}
    {I : Nat → List α → MachineState → Prop}
    (step : ∀ i xs t, i < n → I i xs t → HybRun t (f i) (m + if target = some i then D else 0)
      (fun u a c => I (i + 1) (xs ++ [a]) u ∧ Cost c (K + if target = some i then D else 0) B)) :
    ∀ k i xs t, i + k ≤ n → I i xs t →
      HybRun t (seqM f k i) (k * m + oneBonus target i k D)
        (fun u ys c => I (i + k) (xs ++ ys) u ∧ Cost c (k * K + oneBonus target i k D) (k * B))
  | 0, i, xs, t, _, hI => by
    have hbon : oneBonus target i 0 D = 0 := by
      cases target with | none => rfl | some tg => simp only [oneBonus]; exact if_neg (by omega)
    rw [seqM, Nat.zero_mul, hbon, Nat.add_zero]
    refine (HybRun.of_cold_steps_val (PSteps.refl t) []).conseq (by omega) ?_
    rintro u ys c ⟨rfl, rfl, _, hc0, hb0, _⟩ _
    refine ⟨by simpa using hI, ⟨by omega, by omega⟩⟩
  | k + 1, i, xs, t, hik, hI => by
    rw [seqM]
    have hS := step i xs t (by omega) hI
    have hSplit : ∀ {M : Nat}, (M + if target = some i then D else 0) + (k * M + oneBonus target (i + 1) k D) =
        (k + 1) * M + oneBonus target i (k + 1) D := by
      intro M
      cases target with
      | none => simp only [oneBonus, reduceCtorEq, ite_false, Nat.add_zero]; ring
      | some tg =>
        simp only [oneBonus, Option.some.injEq]
        by_cases h1 : tg = i
        · subst h1; simp only [ite_true, show ¬(tg + 1 ≤ tg ∧ tg < tg + 1 + k) by omega, show tg ≤ tg ∧ tg < tg + (k + 1) by omega, and_self, ite_false, Nat.add_zero]; ring
        · simp only [h1, ite_false, Nat.add_zero]
          have heq : (i + 1 ≤ tg ∧ tg < i + 1 + k) ↔ (i ≤ tg ∧ tg < i + (k + 1)) := by omega
          by_cases h2 : i + 1 ≤ tg ∧ tg < i + 1 + k
          · rw [if_pos h2, if_pos (heq.mp h2)]; ring
          · rw [if_neg h2, if_neg (fun h => h2 (heq.mpr h))]; ring
    have hB := hS.bind (ideal₂ := fun a => seqM f k (i + 1) >>= fun ys => pure (a :: ys))
      (m₂ := k * m + oneBonus target (i + 1) k D)
      (P₂ := fun _ _ c1 u ys c2 => I (i + (k + 1)) (xs ++ ys) u ∧
        Cost (c1.add c2) ((k + 1) * K + oneBonus target i (k + 1) D) ((k + 1) * B)) (by
      rintro t1 a c1 ⟨hI1, hc1⟩ _
      have hT := (hyb_seqM_run_one step k (i + 1) (xs ++ [a]) t1 (by omega) hI1).map (a :: ·)
      rw [map_eq_bind_pure_comp] at hT
      refine hT.conseq le_rfl ?_
      rintro u ys c2 ⟨zs, ⟨hI2, hc2⟩, rfl⟩ _
      refine ⟨by simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm 1 k] using hI2, ?_⟩
      have hK := hSplit (M := K)
      obtain ⟨hc1a, hc1b⟩ := hc1; obtain ⟨hc2a, hc2b⟩ := hc2
      refine ⟨by simp only [ExecCost.add] at *; have hmul : ORACLE_QUERY_RISCV_CYCLES * (c1.blocks + c2.blocks) = ORACLE_QUERY_RISCV_CYCLES * c1.blocks + ORACLE_QUERY_RISCV_CYCLES * c2.blocks := Nat.mul_add _ _ _; omega,
        by simp only [ExecCost.add] at *; rw [Nat.succ_mul]; omega⟩)
    exact hB.conseq (by have := hSplit (M := m); omega) (by rintro u ys c ⟨_, _, _, _, _, _, h, _, rfl⟩ _; exact h)

theorem leaf_step_hyb {s : MachineState} {F l tree H M : Nat} {pr op : Word} {seed : BitVec 128} {pre : Option Pre}
    {opn : Option Nat} {ds : List Nat} (C : TreeCtx s F l tree H M pr op seed pre opn ds)
    (co : List Nat) (cb : Word) (hcb : cb = ADDR_COEF_A ∨ cb = ADDR_COEF_B) (i : Nat) (xs : List (Node × List Node)) (t : MachineState)
    (hi : i < htN l) (I : LeavesInv F l tree H M pr op opn s i xs t) (hpc : t.pc = entSG.ht_tree + 0x84#64) (h23 : t.getReg .x23 = cb) (hco : CoefAt t cb co) :
    HybRun t (leaf1M l tree pre ds co i) (leafStepsHyb l 0 + 1200 + if opn = some i then 16000 else 0) (fun u a c =>
      u.pc = entSG.ht_tree + (if i + 1 < htN l then 0x50#64 else 0x110#64) ∧
      LeavesInv F l tree H M pr op opn s (i + 1) (xs ++ [a]) u ∧ u.getReg .x23 = cb ∧ CoefAt u cb co ∧
      Cost c (leafCycHyb l 0 + 1200 + if opn = some i then 16000 else 0) (htL l * (htW l - 1) + 2 + dblN l)) := by
  have hN := htN_bd C.hl
  have hb := leafSlot_bd C.hl hi
  have hoR := opR_bd C.hl opn
  have hF := C.Flo; have hMl := C.Mlo; have hMh := C.Mhi; have hH := C.hH; have hF8 := C.F8
  have hmb : MEMORY_BYTES = 16777216 := rfl
  rw [hmb] at hMh
  have hhb : htHeight l ≤ 10 := by rcases layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
  have hG := getLeaf_hyb C co cb hcb i xs t hi I hpc h23 hco
  have hBind := hG.bind (ideal₂ := fun a => pure a) (m₂ := 800)
    (P₂ := fun _ a c1 u a' c2 => a' = a ∧
      u.pc = entSG.ht_tree + (if i + 1 < htN l then 0x50#64 else 0x110#64) ∧
      LeavesInv F l tree H M pr op opn s (i + 1) (xs ++ [a]) u ∧ u.getReg .x23 = cb ∧ CoefAt u cb co ∧
      Cost (c1.add c2) (leafCycHyb l 0 + 1200 + if opn = some i then 16000 else 0) (htL l * (htW l - 1) + 2 + dblN l)) (by
    rintro t1 a c1 ⟨p1, v1, r1, m1, lt1, o1, hc1⟩ _
    have hiR : (if opn = some i then opR l opn else (0, 0)) = (0, 0) ∨ 0x2000 ≤ (if opn = some i then opR l opn else (0, 0)).1 ∧
        (if opn = some i then opR l opn else (0, 0)).2 ≤ 0x30a0 ∧ (if opn = some i then opR l opn else (0, 0)) = opR l opn ∧ opn = some i := by
      by_cases ho : opn = some i
      · rw [if_pos ho]
        rcases hoR with ⟨e, _⟩ | ⟨e1, e2, _⟩
        · rw [ho] at e; exact absurd e (by simp)
        · exact Or.inr ⟨e1, e2, rfl, ho⟩
      · exact Or.inl (if_neg ho)
    generalize (if opn = some i then opR l opn else (0, 0)) = iR at m1 hiR
    have kR : ∀ r ∈ [Reg.x2, .x3, .x8, .x9, .x18, .x19, .x20, .x21, .x22], r ∉ callerClob := by decide
    have mem1 : MemEqOutside (treeW F l H opn) s t1 := fun b hb => by
      rw [m1 b, I.mem b hb]
      simp only [treeW] at hb; rngs at hb ⊢
      refine ⟨hb.1, hb.2.1, hb.2.2.1, ?_, by omega⟩
      rcases hiR with e | ⟨_, _, e, _⟩
      · rw [e]; exact Or.inr (Nat.zero_le _)
      · rw [e]; exact hb.2.2.2.2.2.1
    have R1 := I.regs.keep r1 kR
    obtain ⟨t2, a2, p2, r2, m2, x10, x11, x13, x14, x15⟩ := trR_cold t1 p1 R1 (C.still mem1).1 C.M8 (by omega) C.Mhi
    obtain ⟨t3, a3, p3, ra3, r3, m3⟩ := call_step_cold treeAt_SG.ht_tree_c2 (by show coldPCBool _ = true; decide) t2 p2
    have hLP := hyb_leaf_pos t3 p3 l i C.hl hi ((r3 _ (by decide)).trans x10) ((r3 _ (by decide)).trans x11)
    have hLP' := hLP.bind (ideal₂ := fun _ => pure a) (m₂ := 377)
      (P₂ := fun _ _ ca u a' cb' => a' = a ∧
        u.pc = entSG.ht_tree + (if i + 1 < htN l then 0x50#64 else 0x110#64) ∧
        LeavesInv F l tree H M pr op opn s (i + 1) (xs ++ [a]) u ∧ u.getReg .x23 = cb ∧ CoefAt u cb co ∧
        (ca.add cb').cycles ≤ 600 ∧ (ca.add cb').blocks = 0) (by
      rintro t4 _ ca ⟨hca_c, hca_b, _, y10, y11, p4, r4, m4⟩ _
      have M4 : ∀ b, t4.getMem b = t1.getMem b := fun b => (m4 b (by simp)).trans ((m3 b).trans (m2 b))
      have R4 : RegsPreserved callerClob t1 t4 := (r2.trans r3 (c := callerClob) (by decide) (by decide)).trans r4 (fun _ h => h) (by decide)
      obtain ⟨t5, a5, p5, r5, m5, z22, g0, g8, g16⟩ := trS_cold t4 (by rw [p4, ra3, BitVec.add_assoc]; rfl) (R1.keep R4 kR)
        (C.still (fun b hb => (M4 b).trans (mem1 b hb))).1 C.M8 (by omega) C.Mhi (by omega) (by omega) hb.2.2.1 hhb hb.2.2.2 (by omega) hN y10 y11
      have k4 : ∀ r ∈ [Reg.x13, .x14, .x15], t4.getReg r = t2.getReg r := by
        intro r hr
        have h1 : ∀ r ∈ [Reg.x13, .x14, .x15], r ∉ [Reg.x5, .x10, .x11] ∧ r ∉ [Reg.x1] := by decide
        exact (r4 r (h1 r hr).1).trans (r3 r (h1 r hr).2)
      have R5 : RegsPreserved (.x22 :: callerClob) t t5 :=
        ((r1.trans R4 (fun _ h => h) (fun _ h => h)).trans r5 (c := .x22 :: callerClob) (fun _ h => List.mem_cons_of_mem _ h) (by decide))
      have M5 : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), iR, (F - 160, F), (H + 32 * leafSlot l i, H + 32 * leafSlot l i + 32)] t t5 := fun b hb => by
        rngs at hb
        rw [m5 b (by rngs; exact hb.2.2.2.2.2), M4, m1 b (by rngs; exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1⟩)]
      have hK5 : ∀ b : Word, (0x38d0 ≤ b.toNat ∧ b.toNat < 0x50000 ∨ F ≤ b.toNat) → t5.getMem b = t.getMem b := fun b h =>
        M5 b (by rngs; refine ⟨by omega, by omega, by omega, ?_, by omega, by omega⟩; rcases hiR with e | ⟨_, _, _, _⟩ <;> (try rw [e]) <;> omega)
      have hso : htChainOff l + htL l ≤ 132 := by rcases layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
      have hI5 : LeavesInv F l tree H M pr op opn s (i + 1) (xs ++ [a]) t5 := by
        refine ⟨⟨(R5 _ (by decide)).trans I.regs.r2, (R5 _ (by decide)).trans I.regs.r3, (R5 _ (by decide)).trans I.regs.r8, (R5 _ (by decide)).trans I.regs.r9,
            (R5 _ (by decide)).trans I.regs.r18, (R5 _ (by decide)).trans I.regs.r19, (R5 _ (by decide)).trans I.regs.r20, (R5 _ (by decide)).trans I.regs.r21, z22⟩,
          I.keep.trans R5 (fun _ h => h) (by decide), fun b hb => ?_, fun p hp => ?_, ?_, by rw [List.length_append, I.len]; rfl, ?_, fun j hj => ?_, fun lf hlf hj c hc => ?_⟩
        · have hb' := hb
          simp only [treeW] at hb'; rngs at hb'
          rw [M5 b (by
            rngs; refine ⟨hb'.1, hb'.2.1, hb'.2.2.1, ?_, by omega, by omega⟩
            rcases hiR with e | ⟨_, _, e, _⟩
            · rw [e]; exact Or.inr (Nat.zero_le _)
            · rw [e]; exact hb'.2.2.2.2.2.1), I.mem b hb]
        · have h104 : p.2 ≤ 80 := by revert p; decide
          rw [hK5 _ (Or.inr (by natw; omega))]
          exact I.saved p hp
        · rw [hK5 _ (Or.inr (by natw; omega))]
          exact I.tab
        · intro x hx
          rcases List.mem_append.mp hx with h | h
          · exact I.lt x h
          · rw [List.mem_singleton.mp h]; exact lt1
        · have hlen := I.len; rw [getD_snoc _ _ _ _ (by omega), hlen]
          split_ifs with hji
          · have hne := leafSlot_inj C.hl (by omega : j < htN l) hi (by omega)
            have hbj := leafSlot_bd C.hl (by omega : j < htN l)
            refine (I.nodes j hji).of_memEqOutside M5 ?_ ?_ ?_ <;> (rngs; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try natw) <;> try omega)
            all_goals (rcases hiR with e | ⟨_, _, _, _⟩ <;> (try rw [e]) <;> omega)
          · obtain rfl : j = i := by omega
            exact ⟨g0.trans ((k4 _ (by decide)).trans (x13.trans v1.1)), g8.trans ((k4 _ (by decide)).trans (x14.trans v1.2.1)),
              g16.trans ((k4 _ (by decide)).trans (x15.trans v1.2.2))⟩
        · have hsl : slotA (1 + htChainOff l + c) = 0x2000 + 32 * (1 + htChainOff l + c) := rfl
          have hlen := I.len; rw [getD_snoc _ _ _ _ (by omega), hlen]
          split_ifs with hli
          · have e : iR = (0, 0) := by
              rcases hiR with e | ⟨_, _, _, e⟩
              · exact e
              · rw [hlf] at e; exact absurd (Option.some.inj e) (by omega)
            refine (I.opened lf hlf hli c hc).of_memEqOutside M5 ?_ ?_ ?_ <;> rw [hsl, e] <;> rngs <;> natw <;> omega
          · obtain rfl : lf = i := by omega
            refine (o1 hlf c hc).of_memEqOutside (fun b hb => (m5 b hb).trans (M4 b)) ?_ ?_ ?_ <;> rw [hsl] <;> rngs <;> natw <;> omega
      refine (HybRun.of_cold_steps_val a5 a).conseq (by decide) ?_
      rintro u a' cb' ⟨rfl, rfl, _, hcb_c, hcb_b, _⟩ _
      have hbn : cb.toNat = 0x4100 ∨ cb.toNat = 0x4300 := by rcases hcb with rfl | rfl <;> decide
      have hco5 : CoefAt u cb co := coef_keep M5 hco (cbuf hcb) (by
        rngs
        refine ⟨by omega, by omega, by omega, ?_, by omega, by omega⟩
        rcases hiR with e | ⟨_, _, _, _⟩ <;> (try rw [e]) <;> omega)
      refine ⟨rfl, p5, hI5, (R5 _ (by decide)).trans h23, hco5,
        by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩)
    have hPre : ColdSteps t1 6 6 t3 := a2.trans a3
    have hStep := HybRun.steps_then hPre hLP'
    refine hStep.conseq (by omega) ?_
    rintro u a' c2 ⟨c0, c2', _, hc0c, hc0b, _, ⟨ca, cb', _, _, _, _, ⟨haeq, hp5, hI5, h23', hco', hcab_c, hcab_b⟩, _, rfl⟩, _, rfl⟩ _
    refine ⟨haeq, hp5, hI5, h23', hco', ?_⟩
    obtain ⟨hc1a, hc1b⟩ := hc1
    refine ⟨by simp only [ExecCost.add] at *; rw [hc0b, hcab_b, Nat.zero_add, Nat.add_zero] at *; omega,
      by simp only [ExecCost.add] at *; omega⟩)
  have hEq : (leaf1M l tree pre ds co i >>= pure) = leaf1M l tree pre ds co i := bind_pure _
  rw [hEq] at hBind
  exact hBind.conseq (by omega) (by rintro u a c ⟨_, _, _, _, _, _, ⟨rfl, h1, h2, h3, h4, h5⟩, _, rfl⟩ _; exact ⟨h1, h2, h3, h4, h5⟩)

theorem group_head_hyb {s : MachineState} {F l tree H M : Nat} {pr op : Word} {seed : BitVec 128} {pre : Option Pre}
    {opn : Option Nat} {ds : List Nat} (C : TreeCtx s F l tree H M pr op seed pre opn ds)
    (g : Nat) (xs : List (Node × List Node)) (t : MachineState) (hg : 4 * g < htN l) (I : LeavesInv F l tree H M pr op opn s (4 * g) xs t)
    (hpc : t.pc = entSG.ht_tree + 0x50#64) :
    HybRun t (coM seed l tree pre g) 108900 (fun u co c => u.pc = entSG.ht_tree + 0x84#64 ∧ LeavesInv F l tree H M pr op opn s (4 * g) xs u ∧
      (∃ cb, (cb = ADDR_COEF_A ∨ cb = ADDR_COEF_B) ∧ u.getReg .x23 = cb ∧ CoefAt u cb co) ∧ Cost c 108900 5) := by
  have hN := htN_bd C.hl
  have hF := C.Flo; have hMl := C.Mlo; have hFh := C.Fhi; have hH := C.hH; have hF8 := C.F8
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have keepI : ∀ u : MachineState, RegsPreserved (.x23 :: callerClob) t u →
      MemEqOutside [(0x1000, 0x1040), (0x4000, 0x40a0), (0x4100, 0x4228), (F - 160, F)] t u → LeavesInv F l tree H M pr op opn s (4 * g) xs u := by
    intro u hr hm
    have K : ∀ b : Word, (0x1780 ≤ b.toNat ∧ b.toNat < 0x3600 ∨ 0x38d0 ≤ b.toNat ∧ b.toNat < 0x4000 ∨ 0x4228 ≤ b.toNat) → (b.toNat < F - 160 ∨ F ≤ b.toNat) → u.getMem b = t.getMem b :=
      fun b h1 h2 => hm b (by rngs; omega)
    refine ⟨I.regs.keep hr (by decide), I.keep.trans hr (fun _ h => h) (by decide), fun b hb => ?_, fun p hp => ?_, ?_, I.len, I.lt, fun j hj => ?_, fun lf hlf hj c hc => ?_⟩
    · have hb'' := hb
      simp only [treeW] at hb''; rngs at hb''
      rw [hm b (by rngs; omega), I.mem b hb]
    · have h104 : p.2 ≤ 80 := by revert p; decide
      rw [K _ (by natw; omega) (by natw; omega)]
      exact I.saved p hp
    · rw [K _ (by natw; omega) (by natw; omega)]
      exact I.tab
    · have hbj := leafSlot_bd C.hl (by omega : j < htN l)
      obtain ⟨e0, e8, e16⟩ := I.nodes j hj
      refine ⟨?_, ?_, ?_⟩ <;> rw [K _ (by natw; omega) (by natw; omega)] <;> assumption
    · have hso : htChainOff l + htL l ≤ 132 := by rcases layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
      have hsl : slotA (1 + htChainOff l + c) = 0x2000 + 32 * (1 + htChainOff l + c) := rfl
      have e := I.opened lf hlf hj c hc
      rw [hsl] at e ⊢
      obtain ⟨e0, e8, e16⟩ := e
      refine ⟨?_, ?_, ?_⟩ <;> rw [K _ (by natw; omega) (by natw; omega)] <;> assumption
  obtain ⟨t1, a1, p1, r1, m1⟩ := trA_cold t hpc I.regs
  rw [if_pos (by omega)] at p1
  have R1 := I.regs.keep r1 (by decide)
  obtain ⟨t2, a2, p2, r2, m2, x12, x23⟩ := trB_cold t1 p1 R1 (by omega)
  rw [Nat.mul_div_cancel_left _ (by decide)] at p2 x12
  have R12 : RegsPreserved (.x23 :: callerClob) t t2 := r1.trans r2 (by decide) (by decide)
  have M2 : ∀ b, t2.getMem b = t.getMem b := fun b => (m2 b).trans (m1 b)
  have I2 := keepI t2 R12 (fun b _ => M2 b)
  by_cases hp : ∃ p, pre = some p ∧ p.lf / 4 = g
  · rw [if_pos ((C.hprg g (by omega)).mpr hp)] at p2
    obtain ⟨p, hp, hpg⟩ := hp
    rw [show coM seed l tree pre g = pure p.coefs by rw [hp]; exact if_pos hpg]
    refine (HybRun.of_cold_steps_val (a1.trans a2) p.coefs).conseq (by decide) ?_
    rintro u a c ⟨rfl, rfl, _, hc0, hb0, _⟩ _
    exact ⟨p2, I2, ⟨_, Or.inr rfl, x23, ((C.still I2.mem).2.2.1 p hp).2⟩, ⟨by omega, by omega⟩⟩
  · rw [if_neg (fun h => hp ((C.hprg g (by omega)).mp h))] at p2
    have hM : coM seed l tree pre g = coefsM seed l tree g := by
      unfold coM
      cases pre with
      | none => rfl
      | some p => exact if_neg fun h => hp ⟨p, rfl, h⟩
    rw [hM]
    obtain ⟨t3, a3, p3, r3, m3, x10, x11, x13, x14, y23⟩ := trC_cold t2 p2 I2.regs (C.still I2.mem).1 C.M8 (by omega) C.Mhi x23
    obtain ⟨t4, a4, p4, ra4, r4, m4⟩ := call_step_cold treeAt_SG.ht_tree_c0 (by show coldPCBool _ = true; decide) t3 p3
    have k4 : ∀ r ≠ Reg.x1, t4.getReg r = t3.getReg r := fun r hr => r4 r (by simpa using hr)
    have R4 : RegsPreserved (.x23 :: callerClob) t t4 := (R12.trans r3 (fun _ h => h) (by decide)).trans r4 (fun _ h => h) (by decide)
    have M4 : ∀ b, t4.getMem b = t.getMem b := fun b => (m4 b).trans ((m3 b).trans (M2 b))
    have I4 := keepI t4 R4 (fun b _ => M4 b)
    have sp4 : (t4.getReg .x2).toNat = F := by rw [I4.regs.r2, BitVec.toNat_ofNat]; omega
    have run := coefs_spec_hyb t4 p4 seed l tree g ADDR_COEF_A C.hl (by unfold nGrps; omega) (Or.inl rfl)
      ⟨by rw [sp4]; exact hF8, by rw [sp4]; omega, by rw [sp4]; omega⟩ I4.regs.r3 (C.still I4.mem).2.1 ((k4 _ (by decide)).trans x10) ((k4 _ (by decide)).trans x11)
      ((k4 _ (by decide)).trans ((r3 _ (by decide)).trans x12)) ((k4 _ (by decide)).trans x13) ((k4 _ (by decide)).trans x14)
    have hPre : ColdSteps t 13 13 t4 := ((a1.trans a2).trans a3).trans a4
    refine (HybRun.steps_then hPre run).conseq (by decide) ?_
    rintro u co c ⟨c0, c', _, hc0c, hc0b, _, ⟨⟨q1, q2, q3⟩, q4, _, q6⟩, _, rfl⟩ _
    refine ⟨by rw [q1, ra4, BitVec.add_assoc]; rfl, keepI u (R4.trans q2 (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h)) (fun b hb => ?_),
      ⟨_, Or.inl rfl, (q2 _ (by decide)).trans ((k4 _ (by decide)).trans y23), q4⟩, ?_⟩
    · rw [q3 b, M4]
      rngs at hb ⊢
      rw [stk, sp4, show ADDR_COEF_A.toNat = 0x4100 from rfl]
      omega
    · obtain ⟨q6a, q6b⟩ := q6
      refine ⟨by simp only [ExecCost.add] at *; rw [hc0b, Nat.zero_add] at *; omega, by simp only [ExecCost.add] at *; omega⟩

theorem group_step_hyb {s : MachineState} {F l tree H M : Nat} {pr op : Word} {seed : BitVec 128} {pre : Option Pre}
    {opn : Option Nat} {ds : List Nat} (C : TreeCtx s F l tree H M pr op seed pre opn ds)
    (g : Nat) (xs : List (Node × List Node)) (t : MachineState) (hg : 4 * g < htN l) (I : LeavesInv F l tree H M pr op opn s (4 * g) xs t)
    (hpc : t.pc = entSG.ht_tree + 0x50#64) :
    HybRun t (coM seed l tree pre g >>= fun co => seqM (fun j => leaf1M l tree pre ds co (4 * g + j)) (grpLeaves l g) 0)
      (grpStepsHyb l + if opn.map (· / 4) = some g then 16000 else 0) (fun u ys c =>
      u.pc = entSG.ht_tree + (if 4 * g + grpLeaves l g < htN l then 0x50#64 else 0x110#64) ∧ LeavesInv F l tree H M pr op opn s (4 * g + grpLeaves l g) (xs ++ ys) u ∧
      Cost c (grpCycHyb l + if opn.map (· / 4) = some g then 16000 else 0) (4 * (htL l * (htW l - 1) + 2 + dblN l) + 5)) := by
  have hgl : grpLeaves l g = min 4 (htN l - 4 * g) := rfl
  let tg : Option Nat := match opn with | some i => if i / 4 = g then some (i % 4) else none | none => none
  have htg_eq : ∀ j < 4, (tg = some j) ↔ (opn = some (4 * g + j)) := by
    intro j hj
    cases opn with
    | none => simp [tg]
    | some i =>
      simp only [tg]
      by_cases hd : i / 4 = g
      · rw [if_pos hd]; simp only [Option.some.injEq]; omega
      · rw [if_neg hd]; simp only [reduceCtorEq, Option.some.injEq, false_iff]; omega
  have htg_bd : oneBonus tg 0 (grpLeaves l g) 16000 ≤ (if opn.map (· / 4) = some g then 16000 else 0) := by
    cases opn with
    | none => simp [tg, oneBonus]
    | some i =>
      simp only [tg, oneBonus, Option.map_some, Option.some.injEq]
      by_cases hd : i / 4 = g
      · rw [if_pos hd, if_pos hd]; dsimp only; split_ifs <;> omega
      · rw [if_neg hd, if_neg hd]
  have hH := group_head_hyb C g xs t hg I hpc
  have hB := hH.bind (ideal₂ := fun co => seqM (fun j => leaf1M l tree pre ds co (4 * g + j)) (grpLeaves l g) 0)
    (m₂ := 4 * (leafStepsHyb l 0 + 1300) + if opn.map (· / 4) = some g then 16000 else 0)
    (P₂ := fun _ _ c1 u ys c2 => u.pc = entSG.ht_tree + (if 4 * g + grpLeaves l g < htN l then 0x50#64 else 0x110#64) ∧
      LeavesInv F l tree H M pr op opn s (4 * g + grpLeaves l g) (xs ++ ys) u ∧
      Cost (c1.add c2) (grpCycHyb l + if opn.map (· / 4) = some g then 16000 else 0) (4 * (htL l * (htW l - 1) + 2 + dblN l) + 5)) (by
    rintro t1 co c1 ⟨p1, I1, ⟨cb, hcb, h23, hco⟩, hc1⟩ _
    have loop := hyb_seqM_run_one (f := fun j => leaf1M l tree pre ds co (4 * g + j)) (n := grpLeaves l g)
      (m := leafStepsHyb l 0 + 1300) (K := leafCycHyb l 0 + 1300) (B := htL l * (htW l - 1) + 2 + dblN l) (D := 16000) (target := tg)
      (I := fun j ys u => u.pc = entSG.ht_tree + (if j < grpLeaves l g then 0x84#64 else if 4 * g + j < htN l then 0x50#64 else 0x110#64) ∧
        LeavesInv F l tree H M pr op opn s (4 * g + j) (xs ++ ys) u ∧ u.getReg .x23 = cb ∧ CoefAt u cb co) (by
        rintro j ys u hj ⟨q1, q2, q3, q4⟩
        rw [if_pos hj] at q1
        have hstep := leaf_step_hyb C co cb hcb (4 * g + j) (xs ++ ys) u (by omega) q2 q1 q3 q4
        have hEqIf : (if opn = some (4 * g + j) then 16000 else 0) = (if tg = some j then 16000 else 0) := by
          by_cases h : tg = some j
          · rw [if_pos h, if_pos ((htg_eq j (by omega)).mp h)]
          · rw [if_neg h, if_neg (fun h' => h ((htg_eq j (by omega)).mpr h'))]
        rw [hEqIf] at hstep
        have hPost := hstep.bind (ideal₂ := fun a => pure a) (m₂ := 60)
          (P₂ := fun _ a ca v a' cb' => a' = a ∧
            (v.pc = entSG.ht_tree + (if j + 1 < grpLeaves l g then 0x84#64 else if 4 * g + (j + 1) < htN l then 0x50#64 else 0x110#64) ∧
              LeavesInv F l tree H M pr op opn s (4 * g + (j + 1)) (xs ++ (ys ++ [a])) v ∧ v.getReg .x23 = cb ∧ CoefAt v cb co) ∧
            Cost (ca.add cb') (leafCycHyb l 0 + 1300 + if tg = some j then 16000 else 0) (htL l * (htW l - 1) + 2 + dblN l)) (by
          rintro v a ca ⟨e1, e2, e3, e4, e5⟩ _
          rw [List.append_assoc] at e2
          by_cases hj' : j + 1 < grpLeaves l g
          · rw [if_pos (by omega)] at e1
            obtain ⟨w, b1, b2, b3, b4⟩ := trA_cold v e1 e2.regs
            rw [if_neg (by omega)] at b2
            have nk : ∀ {a : Word} {nd : Node}, NodeAt v a nd → NodeAt w a nd := fun h => ⟨(b4 _).trans h.1, (b4 _).trans h.2.1, (b4 _).trans h.2.2⟩
            refine (HybRun.of_cold_steps_val b1 a).conseq (by decide) ?_
            rintro w' a' cb' ⟨rfl, rfl, _, hcbc, hcbb, _⟩ _
            refine ⟨rfl, ⟨by rw [b2, if_pos hj'],
              ⟨e2.regs.keep b3 (by decide), e2.keep.trans b3 (fun _ h => h) (by decide), fun b hb => (b4 b).trans (e2.mem b hb),
               fun p hp => (b4 _).trans (e2.saved p hp), (b4 _).trans e2.tab, e2.len, e2.lt,
               fun j hj => nk (e2.nodes j hj), fun lf h1 h2 c hc => nk (e2.opened lf h1 h2 c hc)⟩,
              (b3 _ (by decide)).trans e3, coef_keep (rs := []) (fun a _ => b4 a) e4 (cbuf hcb) (by simp)⟩, ?_⟩
            obtain ⟨e5a, e5b⟩ := e5
            refine ⟨by simp only [ExecCost.add] at *; rw [hcbb, Nat.add_zero] at *; omega, by simp only [ExecCost.add] at *; omega⟩
          · refine (HybRun.of_cold_steps_val (PSteps.refl v) a).conseq (by decide) ?_
            rintro w' a' cb' ⟨rfl, rfl, _, hcbc, hcbb, _⟩ _
            refine ⟨rfl, ⟨by rw [e1, if_neg hj']; rfl, e2, e3, e4⟩, ?_⟩
            obtain ⟨e5a, e5b⟩ := e5
            refine ⟨by simp only [ExecCost.add] at *; rw [hcbb, Nat.add_zero] at *; omega, by simp only [ExecCost.add] at *; omega⟩)
        rw [bind_pure] at hPost
        exact hPost.conseq (by omega) (by rintro v a c ⟨_, _, _, _, _, _, ⟨rfl, h1, h2⟩, _, rfl⟩ _; exact ⟨h1, h2⟩))
      (grpLeaves l g) 0 [] t1 (by omega) ⟨by rw [p1, if_pos (by omega)], by rwa [List.append_nil], h23, hco⟩
    have hb1 : grpLeaves l g * (leafStepsHyb l 0 + 1300) ≤ 4 * (leafStepsHyb l 0 + 1300) := Nat.mul_le_mul_right _ (by omega)
    refine loop.conseq (by omega) ?_
    rintro u ys c2 ⟨⟨q1, q2, _, _⟩, hc2⟩ _
    rw [Nat.zero_add, if_neg (by omega)] at q1
    have hb2 : grpLeaves l g * (leafCycHyb l 0 + 1300) ≤ 4 * (leafCycHyb l 0 + 1300) := Nat.mul_le_mul_right _ (by omega)
    have hb3 : grpLeaves l g * (htL l * (htW l - 1) + 2 + dblN l) ≤ 4 * (htL l * (htW l - 1) + 2 + dblN l) := Nat.mul_le_mul_right _ (by omega)
    refine ⟨q1, by simpa using q2, ?_⟩
    obtain ⟨hc1a, hc1b⟩ := hc1; obtain ⟨hc2a, hc2b⟩ := hc2
    unfold grpCycHyb
    refine ⟨by simp only [ExecCost.add] at *; have hmul : ORACLE_QUERY_RISCV_CYCLES * (c1.blocks + c2.blocks) = ORACLE_QUERY_RISCV_CYCLES * c1.blocks + ORACLE_QUERY_RISCV_CYCLES * c2.blocks := Nat.mul_add _ _ _; omega,
      by simp only [ExecCost.add] at *; omega⟩)
  exact hB.conseq (by unfold grpStepsHyb; omega) (by rintro u ys c ⟨_, _, _, _, _, _, h, _, rfl⟩ _; exact h)

theorem leaves_run_hyb {s : MachineState} {F l tree H M : Nat} {pr op : Word} {seed : BitVec 128} {pre : Option Pre}
    {opn : Option Nat} {ds : List Nat} (C : TreeCtx s F l tree H M pr op seed pre opn ds)
    (t : MachineState) (I : LeavesInv F l tree H M pr op opn s 0 [] t) (hpc : t.pc = entSG.ht_tree + 0x50#64) :
    HybRun t (htLeavesM seed l tree pre ds) (nGrps l * grpStepsHyb l + 16000) (fun u xs c => u.pc = entSG.ht_tree + 0x110#64 ∧
      LeavesInv F l tree H M pr op opn s (htN l) xs u ∧ Cost c (nGrps l * grpCycHyb l + 16000) (nGrps l * (4 * (htL l * (htW l - 1) + 2 + dblN l) + 5))) := by
  have e : htLeavesM seed l tree pre ds = List.flatten <$> seqM (fun g => coM seed l tree pre g >>= fun co =>
      seqM (fun j => leaf1M l tree pre ds co (4 * g + j)) (grpLeaves l g) 0) (nGrps l) 0 := by
    rw [map_eq_bind_pure_comp]
    cases pre with
    | none => rfl
    | some p =>
      unfold htLeavesM
      refine congrArg (fun f => seqM f (nGrps l) 0 >>= pure ∘ List.flatten) (funext fun g => ?_)
      simp only [coM, leaf1M]
      split_ifs <;> rfl
  have hN0 : 0 < htN l := by rcases layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
  have hgn : nGrps l = (htN l + 3) / 4 := rfl
  have hbon_le : oneBonus (opn.map (· / 4)) 0 (nGrps l) 16000 ≤ 16000 := by
    cases opn with | none => simp [oneBonus] | some i => simp only [Option.map_some, oneBonus]; split_ifs <;> omega
  have loop := hyb_seqM_run_one (n := nGrps l) (m := grpStepsHyb l) (K := grpCycHyb l) (B := 4 * (htL l * (htW l - 1) + 2 + dblN l) + 5)
    (D := 16000) (target := opn.map (· / 4))
    (f := fun g => coM seed l tree pre g >>= fun co => seqM (fun j => leaf1M l tree pre ds co (4 * g + j)) (grpLeaves l g) 0)
    (I := fun g xss u => u.pc = entSG.ht_tree + (if 4 * g < htN l then 0x50#64 else 0x110#64) ∧ LeavesInv F l tree H M pr op opn s (min (4 * g) (htN l)) xss.flatten u) (by
      rintro g xss u hg ⟨q1, q2⟩
      have hgl : grpLeaves l g = min 4 (htN l - 4 * g) := rfl
      rw [if_pos (by omega)] at q1
      rw [Nat.min_eq_left (by omega)] at q2
      refine (group_step_hyb C g _ u (by omega) q2 q1).conseq le_rfl ?_
      rintro v ys c ⟨e1, e2, e3⟩ _
      refine ⟨⟨?_, ?_⟩, e3⟩
      · rw [e1]
        by_cases h : 4 * g + grpLeaves l g < htN l
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]
      · rw [List.flatten_append, List.flatten_singleton, show min (4 * (g + 1)) (htN l) = 4 * g + grpLeaves l g by omega]
        exact e2)
    (nGrps l) 0 [] t (by omega) ⟨by rw [hpc, if_pos (by omega)], by rw [Nat.mul_zero, Nat.zero_min]; exact I⟩
  rw [e]
  refine (loop.map List.flatten).conseq (by omega) ?_
  rintro u ys c ⟨xss, ⟨⟨q1, q2⟩, q3⟩, rfl⟩ _
  rw [if_neg (by omega)] at q1
  rw [Nat.min_eq_right (by omega), List.nil_append] at q2
  exact ⟨q1, q2, cost_mono q3 (by omega) le_rfl⟩

end HybTreeLeaves

end ShrincsGolfCandidate.S2769.Machine.TreeT
