/-
M.Tree.OtsKeyLoop (KEYGEN-M). OTSKEY's chain loop: one chain from the loop head (`chain_body`), the loop
(`Reaches.loop`), and the contract.
-/
import ShrincsGolfCandidate.BigRung.M.Tree.OtsKey

namespace ShrincsGolfCandidate.BigRung.M.Tree.OTSKEY

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (Reaches Routine RegsPreserved MemPreserved Region CB NB PB SIG TAIL
  read128 tailBit tailDw lo64 hi64)
open ShrincsGolfCandidate.BigRung.M.Lib (cbWords cbWords_eq W SlotAddr)

set_option maxRecDepth 8192

theorem S8_lit (i : Fin LAYERS) (s : MachineState) (hq : q s < 2 ^ 40) :
    (S8 i s ||| 1).toNat = wordAH 1 i 0 (q s) ∧ (S8 i s ||| 2).toNat = wordAH 2 i 0 (q s) ∧
      (S8 i s ||| 3).toNat = wordAH 3 i 0 (q s) :=
  ⟨S8_tag i s hq 1 (by norm_num), S8_tag i s hq 2 (by norm_num), S8_tag i s hq 3 (by norm_num)⟩

theorem not_wr_lit (i : Fin LAYERS) (s : MachineState) (a : ℕ) (ha : a < 128 ∨ (192 ≤ a ∧ a < 832) ∨
    (1232 ≤ a ∧ a < 2048) ∨ (5360 ≤ a ∧ a < 2 ^ 64)) : ¬ Wr i s (BitVec.ofNat 64 a) := by
  have := (layer_facts i).2.1
  have hx : a < 2 ^ 64 := by omega
  have := (layer_facts i).2.2.2.2.1; have := (layer_facts i).2.2.2.2.2.1
  simp only [Wr, contains_ofNat _ hx, CB, PB, TAIL, Region.sub, not_or, not_and, toNat_ofNat_lt hx]
  omega

/-- From the loop head to the state after SEED and `CB[0] := AH(2,i,0,q)` (+0x48): the seed input,
the chain buffer in step format at position 0. -/
theorem seg_seed {image : Image} (B : Blocks image) (H : Hash) (i : Fin LAYERS) (s : MachineState)
    (hpre : Pre i s) (c : ℕ) (hc : c < nl i) (t : MachineState) (hpc : t.pc = B.entry + 0x30)
    (I : Inv H i s c t) :
    ∃ u, Reaches H image t u 28 157 [seedQ i s c] ∧ u.pc = B.entry + 0x48 ∧
      cbWords u = stepW (S8 i s ||| 2) c 0 (v0 H i s c) ∧ u.getReg .x17 = 0 ∧
      RegsPreserved t u [.x10, .x11, .x30, .x5, .x6, .x10, .x11, .x12, .x31, .x6, .x17] ∧
      (∀ a, ¬ CB.contains a → u.getMem a = t.getMem a) := by
  have hl24 := (layer_facts i).2.1
  obtain ⟨t1, st1, pc1, a10, a11, a30, rg1, mm1⟩ := B.callSeed t hpc
  obtain ⟨t2, r2, pc2, P2⟩ := (M.Lib.SEED.contract B.seed H).call (Reaches.of_steps (H := H) st1) pc1
    (show (t1.getReg .x30).toNat % 2 = 0 by rw [a30]; exact B.even3c)
  rw [a30] at pc2
  have R1 : RegsPreserved t t1 [.x10, .x11, .x30] := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; exact rg1 r hr.1 hr.2.1 hr.2.2
  have R2 := R1.trans P2.regs
  have hq1 : M.Lib.SEED.query t1 = seedQ i s c := by
    have e := query_seed s (S8 i s ||| 1) c (by omega)
    rw [(S8_lit i s hpre.q).1] at e
    unfold M.Lib.SEED.query M.Lib.SEED.seedWords seedQ
    have m1 : t.getMem 32 = s.getMem 32 := I.mem _ (not_wr_lit i s 32 (by omega))
    have m2 : t.getMem 40 = s.getMem 40 := I.mem _ (not_wr_lit i s 40 (by omega))
    have m3 : t.getMem 48 = s.getMem 48 := I.mem _ (not_wr_lit i s 48 (by omega))
    have m4 : t.getMem 56 = s.getMem 56 := I.mem _ (not_wr_lit i s 56 (by omega))
    rw [a10, a11, I.x24, I.x25, mm1, mm1, mm1, mm1, mm1, mm1, I.cb48, I.cb56]
    rw [m1, m2, m3, m4]
    exact e
  obtain ⟨t3, st3, pc3, b6, b17, rg3, mm3⟩ := B.afterSeed t2 pc2
  have R3 : RegsPreserved t t3 [.x10, .x11, .x30, .x5, .x6, .x10, .x11, .x12, .x31, .x6, .x17] :=
    R2.trans (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; exact rg3 r hr.1 hr.2)
  refine ⟨t3, (r2.trans (Reaches.of_steps st3)).of_eq rfl rfl (by rw [hq1]; rfl), pc3, ?_, b17, R3, ?_⟩
  · have e := P2.cb
    rw [cbWords_eq] at e
    simp only [List.cons.injEq] at e
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := e
    rw [show v0 H i s c = T129 (H (seedQ i s c)) from rfl, stepW_T129, cbWords_eq, mm3, mm3, mm3, mm3, mm3, mm3, mm3, mm3]
    have hx24 : t2.getReg .x24 = S8 i s := by rw [R2 .x24 (by decide), I.x24]
    simp only [if_true, show ¬ ((0x88 : Word) = 128) from by decide, show ¬ ((0x90 : Word) = 128) from by decide,
      show ¬ ((0x98 : Word) = 128) from by decide, show ¬ ((0xa0 : Word) = 128) from by decide,
      show ¬ ((0xa8 : Word) = 128) from by decide, show ¬ ((0xb0 : Word) = 128) from by decide,
      show ¬ ((0xb8 : Word) = 128) from by decide, if_false, show (0x80 : Word) = 128 from rfl, hx24,
      e1, e2, e3, e4, e5, e6, e7, a11, I.x25, mm1, I.cb48, I.cb56]
    rw [hq1]
  · intro a ha
    rw [mm3, if_neg (fun h => ha (by subst h; decide)), P2.frame a ha, mm1]

/-- REC on the tail, bit by bit: only bit `b` may change, to `old || x`. -/
theorem tailBit_rec (t u : MachineState) (b : ℕ) (hb : b < 256) (x : Bool)
    (hdw : tailDw u (b / 64) = tailDw t (b / 64) ||| (W x <<< (b % 64)))
    (hfr : ∀ k, k < 4 → k ≠ b / 64 → tailDw u k = tailDw t k) (j : ℕ) (hj : j < 256) :
    tailBit u j = (tailBit t j || (decide (j = b) && x)) := by
  unfold tailBit
  by_cases h : j / 64 = b / 64
  · rw [h, hdw, BitVec.getLsbD_or]
    congr 1
    have hjm : j % 64 < 64 := Nat.mod_lt _ (by norm_num)
    simp only [BitVec.getLsbD_shiftLeft, W, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBool, hjm,
      decide_true, Bool.true_and]
    by_cases e : j = b
    · subst e; simp
    · have : j % 64 ≠ b % 64 := fun h' => e (by omega)
      by_cases hlt : j % 64 < b % 64
      · simp [hlt, e]
      · simp [hlt, e]; omega
  · rw [hfr _ (by omega) h]
    have : j ≠ b := fun e => h (by rw [e])
    simp [this]

/-- From +0x48 (buffer at position 0) to +0x70: the digit, the two STEPS runs and (recording) REC. -/
theorem seg_mid {image : Image} (B : Blocks image) (H : Hash) (i : Fin LAYERS) (s : MachineState)
    (hpre : Pre i s) (hok : s.getReg .x16 ≠ 0 → B.recOk) (c : ℕ) (hc : c < nl i) (t : MachineState) (hpc : t.pc = B.entry + 0x48)
    (hcb : cbWords t = stepW (S8 i s ||| 2) c 0 (v0 H i s c))
    (h16 : t.getReg .x16 = s.getReg .x16) (h17 : t.getReg .x17 = 0) (h21 : t.getReg .x21 = s.getReg .x21)
    (h25 : t.getReg .x25 = BitVec.ofNat 64 c) (h14 : t.getReg .x14 = BitVec.ofNat 64 (slot0 i + 16 * c))
    (h15 : t.getReg .x15 = BitVec.ofNat 64 (bit0 i + c)) (hl : EntryAt i (s.getReg .x21) t)
    (hxd : t.getByte (BitVec.ofNat 64 (1352 + c)) = s.getByte (BitVec.ofNat 64 (1352 + c))) :
    ∃ u, Reaches H image t u (15 * (nw i - 1) + 16 + fx s) (144 * (nw i - 1) + 16 + fx s)
        (qtrace H (walk (wordAH 2 i 0 (q s)) c 0 (v0 H i s c) (n1 i s c)) ++
          qtrace H (walk (wordAH 2 i 0 (q s)) c (n1 i s c) (rv H i s c) (xx s c))) ∧
      u.pc = B.entry + 0x70 ∧ cbWords u = stepW (S8 i s ||| 2) c (nw i - 1) (ev H i s c) ∧
      RegsPreserved t u [.x17, .x13, .x30, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x31, .x6, .x7, .x28, .x29,
        .x31, .x13, .x30, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x31] ∧
      (∀ a, ¬ CB.contains a → ¬ (s.getReg .x16 ≠ 0 ∧ SIG.contains a) → u.getMem a = t.getMem a) ∧
      (∀ a, ¬ CB.contains a → a ≠ BitVec.ofNat 64 (slot0 i + 16 * c) →
        a ≠ BitVec.ofNat 64 (slot0 i + 16 * c) + 8 → ¬ TAIL.contains a → u.getMem a = t.getMem a) ∧
      (s.getReg .x16 ≠ 0 → read128 u (BitVec.ofNat 64 (slot0 i + 16 * c)) = lo (rv H i s c) ∧
        ∀ b < 256, tailBit u b = (tailBit t b || (decide (b = bit0 i + c) && xbit (rv H i s c)))) := by
  obtain ⟨hl1, hl24, hw2, hw255, hs0, hs1, hs8, hb0, -⟩ := layer_facts i
  have hq := hpre.q
  have hx : xx s c ≤ nw i - 1 := by
    unfold xx; split
    · omega
    · have := hpre.digits (by assumption) c hc; omega
  -- digit
  obtain ⟨t4, r4, pc4, d17, rg4, mm4⟩ := seg_digit B H t hpc (fun _ => by
    rw [h25, lbu_addr c (by omega)]
    simp only [accessValid, rangeValid, MEMORY_BYTES, toNat_ofNat_lt (show 1352 + c < 2 ^ 64 by omega)]
    simp; omega)
  have x17 : t4.getReg .x17 = BitVec.ofNat 64 (xx s c) := by
    rw [d17, h16, h25, lbu_addr c (by omega), hxd]
    unfold xx xd
    split
    · exact h17
    · apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]
  -- STEPS (w - 1 - x)
  have hl4 : EntryAt i (s.getReg .x21) t4 := EntryAt.frame (fun _ => True) (fun a _ => mm4 a) (fun _ _ => trivial) hl
  obtain ⟨t5, st5, pc5, c13, c30, rg5, mm5⟩ := B.callSteps1 t4 pc4 (by
    exact entry_obl (by rw [rg4 _ (by decide), h21]; exact hl4) 6 (by decide) (by decide))
  have hw : Rv.hw (t4.getMem (t4.getReg .x21)) 3 = BitVec.ofNat 64 (nw i) := by
    rw [rg4 _ (by decide), mm4]; exact entry_w i t h21 hl
  obtain ⟨t6, r6, pc6, P6⟩ := (M.Lib.STEPS.contract B.steps H).call (r4.trans (Reaches.of_steps st5)) pc5
    (show (t5.getReg .x30).toNat % 2 = 0 by rw [c30]; exact B.even60)
  rw [c30] at pc6
  have cnt5 : M.Lib.STEPS.count t5 = n1 i s c := by
    unfold M.Lib.STEPS.count n1
    rw [c13, hw, x17, sub_word _ _ (by omega) hx (by omega), toNat_ofNat_lt (by omega)]
  have cb5 : cbWords t5 = stepW (S8 i s ||| 2) c 0 (v0 H i s c) := by
    rw [← hcb]; simp only [cbWords_eq, mm5, mm4]
  have hw2 := (S8_lit i s hq).2.1
  obtain ⟨wk1, wq1⟩ := walk_stepW H (S8 i s ||| 2) c (by omega) (n1 i s c) 0 (v0 H i s c) (by unfold n1; omega)
  rw [hw2] at wk1 wq1
  have cb6 : cbWords t6 = stepW (S8 i s ||| 2) c (n1 i s c) (rv H i s c) := by
    rw [P6.cb, cnt5, cb5, wk1, Nat.zero_add]; rfl
  have R6 : RegsPreserved t t6 [.x17, .x13, .x30, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x31] := by
    have R4 : RegsPreserved t t4 [.x17] := fun r hr => rg4 r (by simpa using hr)
    have R5 : RegsPreserved t4 t5 [.x13, .x30] := fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; exact rg5 r hr.1 hr.2
    exact (R4.trans R5).trans P6.regs
  have M6 : ∀ a, ¬ CB.contains a → t6.getMem a = t.getMem a := fun a ha => by
    rw [P6.frame a ha, mm5, mm4]
  -- REC (recording only)
  obtain ⟨t7, r7, pc7, R7, hz7, hnz7⟩ := seg_rec B H t6 pc6 (fun hf => by
    rw [R6 .x14 (by decide), R6 .x15 (by decide), h14, h15]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> rw [toNat_ofNat_lt (by omega)] <;> omega)
    (fun hf => hok (by rwa [R6 .x16 (by decide), h16] at hf))
  have M7 : ∀ a, ¬ (s.getReg .x16 ≠ 0 ∧ SIG.contains a) → t7.getMem a = t6.getMem a := by
    intro a ha
    by_cases hf : t6.getReg .x16 = 0
    · exact hz7 hf a
    · obtain ⟨t', rg', mm', P⟩ := hnz7 hf
      have hf' : s.getReg .x16 ≠ 0 := by rwa [R6 .x16 (by decide), h16] at hf
      have hsig : ¬ SIG.contains a := fun h => ha ⟨hf', h⟩
      have e14 : t'.getReg .x14 = BitVec.ofNat 64 (slot0 i + 16 * c) := by
        rw [rg' _ (by decide), R6 .x14 (by decide), h14]
      have e15 : M.Lib.REC.bit t' = bit0 i + c := by
        unfold M.Lib.REC.bit; rw [rg' _ (by decide), R6 .x15 (by decide), h15, toNat_ofNat_lt (by omega)]
      rw [P.frame a, mm']
      · intro h; apply hsig; rw [h, e14, contains_ofNat _ (by omega)]; simp [SIG]; omega
      · intro h; apply hsig
        rw [h, e14, show (8 : Word) = BitVec.ofNat 64 8 from rfl, add_ofNat _ _ (by omega),
          contains_ofNat _ (by omega)]; simp [SIG]; omega
      · intro h; apply hsig; rw [h, e15, contains_ofNat _ (by simp [TAIL]; omega)]; simp [SIG, TAIL]; omega
  -- STEPS x
  obtain ⟨t8, st8, pc8, c13', c30', rg8, mm8⟩ := B.callSteps2 t7 pc7
  obtain ⟨t9, r9, pc9, P9⟩ := (M.Lib.STEPS.contract B.steps H).call (r7.trans (Reaches.of_steps st8)) pc8
    (show (t8.getReg .x30).toNat % 2 = 0 by rw [c30']; exact B.even70)
  rw [c30'] at pc9
  have cnt8 : M.Lib.STEPS.count t8 = xx s c := by
    unfold M.Lib.STEPS.count
    rw [c13', R7 .x17 (by decide), P6.regs .x17 (by decide), rg5 _ (by decide) (by decide), x17,
      toNat_ofNat_lt (by unfold xx xd; split <;> [omega; exact lt_of_lt_of_le (BitVec.isLt _) (by norm_num)])]
  have notsig : ∀ a, CB.contains a → ¬ (s.getReg .x16 ≠ 0 ∧ SIG.contains a) := fun a h1 h2 => by
    simp only [Region.contains, CB, SIG] at h1 h2; omega
  have M9 : ∀ a, CB.contains a → t8.getMem a = t6.getMem a := fun a h => by rw [mm8, M7 a (notsig a h)]
  have cb8 : cbWords t8 = stepW (S8 i s ||| 2) c (n1 i s c) (rv H i s c) := by
    rw [← cb6]; simp only [cbWords_eq]
    rw [M9 _ (by decide), M9 _ (by decide), M9 _ (by decide), M9 _ (by decide), M9 _ (by decide),
      M9 _ (by decide), M9 _ (by decide), M9 _ (by decide)]
  have hnx : n1 i s c + xx s c = nw i - 1 := by unfold n1; omega
  obtain ⟨wk2, wq2⟩ := walk_stepW H (S8 i s ||| 2) c (by omega) (xx s c) (n1 i s c) (rv H i s c) (by omega)
  rw [hw2] at wk2 wq2
  have hf6 : t6.getReg .x16 = s.getReg .x16 := by rw [R6 .x16 (by decide), h16]
  refine ⟨t9, (r6.trans r9).of_eq ?_ ?_ ?_, pc9, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cnt5, cnt8, h16, hf6]
    have := hnx
    unfold fx; by_cases hs : s.getReg .x16 = 0 <;> simp only [hs, if_true, if_false] <;> omega
  · rw [cnt5, cnt8, h16, hf6]
    have := hnx
    unfold fx; by_cases hs : s.getReg .x16 = 0 <;> simp only [hs, if_true, if_false] <;> omega
  · rw [cnt5, cnt8, cb5, cb8, wq1, wq2]; simp
  · rw [P9.cb, cnt8, cb8, wk2, hnx]; rfl
  · exact ((R6.trans R7).trans (show RegsPreserved t7 t8 [.x13, .x30] from fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; exact rg8 r hr.1 hr.2)).trans P9.regs
  · intro a h1 h2
    rw [P9.frame a h1, mm8, M7 a h2, M6 a h1]
  · intro a h1 h2 h3 h4
    rw [P9.frame a h1, mm8, ← M6 a h1]
    by_cases hf : t6.getReg .x16 = 0
    · exact hz7 hf a
    · obtain ⟨t', rg', mm', P⟩ := hnz7 hf
      have e14 : t'.getReg .x14 = BitVec.ofNat 64 (slot0 i + 16 * c) := by
        rw [rg' _ (by decide), R6 .x14 (by decide), h14]
      have e15 : M.Lib.REC.bit t' = bit0 i + c := by
        unfold M.Lib.REC.bit; rw [rg' _ (by decide), R6 .x15 (by decide), h15, toNat_ofNat_lt (by omega)]
      rw [P.frame a (by rwa [e14]) (by rwa [e14]), mm']
      intro h; apply h4; rw [h, e15, contains_ofNat _ (by simp [TAIL]; omega)]; simp [TAIL]; omega
  · intro hf
    have hf' : t6.getReg .x16 ≠ 0 := by rwa [hf6]
    obtain ⟨t', rg', mm', P⟩ := hnz7 hf'
    have e14 : t'.getReg .x14 = BitVec.ofNat 64 (slot0 i + 16 * c) := by
      rw [rg' _ (by decide), R6 .x14 (by decide), h14]
    have e15 : M.Lib.REC.bit t' = bit0 i + c := by
      unfold M.Lib.REC.bit; rw [rg' _ (by decide), R6 .x15 (by decide), h15, toNat_ofNat_lt (by omega)]
    have nc : ∀ a, SIG.contains a → ¬ CB.contains a := fun a h1 h2 => by
      simp only [Region.contains, CB, SIG] at h1 h2; omega
    have T9 : ∀ a, SIG.contains a → t9.getMem a = t7.getMem a := fun a h => by rw [P9.frame a (nc a h), mm8]
    have s0 : SIG.contains (BitVec.ofNat 64 (slot0 i + 16 * c)) := by
      rw [contains_ofNat _ (by omega)]; simp [SIG]; omega
    have s8 : SIG.contains (BitVec.ofNat 64 (slot0 i + 16 * c) + 8) := by
      rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, add_ofNat _ _ (by omega), contains_ofNat _ (by omega)]
      simp [SIG]; omega
    have stail : ∀ k < 4, SIG.contains (BitVec.ofNat 64 (TAIL.base + 8 * k)) := fun k hk => by
      rw [contains_ofNat _ (by simp [TAIL]; omega)]; simp [SIG, TAIL]; omega
    have e6 := cb6
    simp only [cbWords_eq, stepW, List.cons.injEq] at e6
    obtain ⟨-, -, e90, e98, ea0, -⟩ := e6
    refine ⟨?_, ?_⟩
    · have hs := P.slot
      rw [e14] at hs
      simp only [read128] at hs ⊢
      rw [T9 _ s8, T9 _ s0, hs, mm', mm', show (0x90 : Word) + 8 = 0x98 from rfl, e90, e98]
      exact ShrincsGolfCandidate.BigRung.Rv.hi64_append_lo64 _
    · intro b hb
      have hb' : bit0 i + c < 256 := by omega
      have key := tailBit_rec t' t7 (bit0 i + c) hb' (xbit (rv H i s c)) (by
          have := P.dw; rw [e15, mm', ea0] at this; exact this)
        (fun k hk hne => by
          unfold tailDw
          rw [P.frame, mm']
          · intro h; have := congrArg BitVec.toNat h; rw [e14, toNat_ofNat_lt (by simp [TAIL]; omega),
              toNat_ofNat_lt (by omega)] at this; simp [TAIL] at this; omega
          · intro h; have := congrArg BitVec.toNat h
            rw [e14, show (8 : Word) = BitVec.ofNat 64 8 from rfl, add_ofNat _ _ (by omega),
              toNat_ofNat_lt (by simp [TAIL]; omega), toNat_ofNat_lt (by omega)] at this; simp [TAIL] at this; omega
          · intro h; have := congrArg BitVec.toNat h
            rw [e15, toNat_ofNat_lt (by simp [TAIL]; omega), toNat_ofNat_lt (by simp [TAIL]; omega)] at this
            simp [TAIL] at this; omega) b hb
      have tb : ∀ (u v : MachineState), (∀ k < 4, tailDw u k = tailDw v k) → tailBit u b = tailBit v b :=
        fun u v h => by unfold tailBit; rw [h _ (by omega)]
      rw [tb t9 t7 (fun k hk => T9 _ (stail k hk)), key,
        tb t' t (fun k hk => by unfold tailDw; rw [mm', M6 _ (nc _ (stail k hk))])]

theorem shl4_eq (x : Word) : x <<< ((4 : Word).toNat % 64) = x <<< 4 := rfl

theorem obl70_of (i : Fin LAYERS) (t : MachineState) (c : ℕ) (hc : c < nl i) (hE : EntryAt i (t.getReg .x21) t)
    (hl : Rv.hw (t.getMem (t.getReg .x21)) 2 = BitVec.ofNat 64 (nl i)) (h25 : t.getReg .x25 = BitVec.ofNat 64 c) :
    Oblig.all t obl70 := by
  have hl24 := (layer_facts i).2.1
  have elo := hE.lo; have ehi := hE.hi; have eal := hE.al; have := fin4 i
  simp only [obl70, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, ld_hu, L4, S4, shl4_eq,
    Nat.reduceDiv, hl, h25, BitVec.add_zero]
  have p1 : (BitVec.ofNat 64 c <<< 4 + 840 : Word).toNat = 840 + 16 * c := by
    rw [show (840 : Word) = BitVec.ofNat 64 840 from rfl, shl4_add _ _ (by omega) (by norm_num),
      toNat_ofNat_lt (by omega)]
  have p2 : (BitVec.ofNat 64 c <<< 4 + 848 : Word).toNat = 848 + 16 * c := by
    rw [show (848 : Word) = BitVec.ofNat 64 848 from rfl, shl4_add _ _ (by omega) (by norm_num),
      toNat_ofNat_lt (by omega)]
  have p3 : (BitVec.ofNat 64 (nl i) <<< 4 + 840 : Word).toNat = 840 + 16 * nl i := by
    rw [show (840 : Word) = BitVec.ofNat 64 840 from rfl, shl4_add _ _ (by omega) (by norm_num),
      toNat_ofNat_lt (by omega)]
  have p4 : (t.getReg .x21 + 4 : Word).toNat = (t.getReg .x21).toNat + 4 := hE.add_toNat 4 (by norm_num)
  have p5 : (160 : Word).toNat = 160 := rfl
  have p0 : (t.getReg .x21 + 0 : Word).toNat = (t.getReg .x21).toNat := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | exact eal
    | (apply M.Lib.ne_of_toNat_ne; simp only [p0, p1, p2, p3, p4, p5]; omega)
    | (simp only [accessValid, rangeValid, MEMORY_BYTES, p1, p2, p3, p4]; simp; omega)

theorem read128_ofNat (t : MachineState) (x : ℕ) (hx : x + 8 < 2 ^ 64) :
    read128 t (BitVec.ofNat 64 x) = t.getMem (BitVec.ofNat 64 (x + 8)) ++ t.getMem (BitVec.ofNat 64 x) := by
  unfold read128; rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, add_ofNat _ _ hx]

/-- **One chain** from the loop head: `chainK` steps, `chainC` cycles, the chain's inputs; the invariant
advances to `c + 1`, the run is back at the head or (after the last chain) at +0xb4. -/
theorem chain_body {image : Image} (B : Blocks image) (H : Hash) (i : Fin LAYERS) (s : MachineState)
    (hpre : Pre i s) (hok : s.getReg .x16 ≠ 0 → B.recOk) (c : ℕ) (hc : c < nl i) (t : MachineState) (hpc : t.pc = B.entry + 0x30)
    (I : Inv H i s c t) :
    ∃ u, Reaches H image t u (chainK i s) (chainC i s) (chainQs H i s c) ∧
      u.pc = (if c + 1 = nl i then B.entry + 0xb4 else B.entry + 0x30) ∧ Inv H i s (c + 1) u := by
  obtain ⟨hl1, hl24, hw2, hw255, hs0, hs1, hs8, hb0, -⟩ := layer_facts i
  have e0 := entryAddr_toNat i; have h4 := fin4 i
  obtain ⟨t3, r3, pc3, cb3, z17, R3, M3⟩ := seg_seed B H i s hpre c hc t hpc I
  have M3' : ∀ a, ¬ Wr i s a → t3.getMem a = s.getMem a := fun a h => by
    rw [M3 a (fun h' => h (Or.inl h')), I.mem a h]
  have hl3 : EntryAt i (s.getReg .x21) t3 := EntryAt.frame (fun a => ¬ Wr i s a) M3'
    (fun a ha => by
      simp only [Wr, not_or, not_and]
      refine ⟨data_not' _ (by decide) a ha, data_not' _ (by simp [PB, Region.sub]; omega) a ha,
        fun _ => ⟨fun h1 h2 => ?_, data_not' TAIL (by decide) a ha⟩⟩
      have := (layer_facts i).2.2.2.2.2.1; omega) hpre.ent
  have hxd : t3.getByte (BitVec.ofNat 64 (1352 + c)) = s.getByte (BitVec.ofNat 64 (1352 + c)) := by
    unfold MachineState.getByte
    have ex : (BitVec.ofNat 64 (1352 + c)).toNat = 1352 + c := toNat_ofNat_lt (by omega)
    rw [M.Lib.align_eq, M3']
    apply not_wr_lit; rw [ex]; omega
  have hf3 : t3.getReg .x16 = s.getReg .x16 := by rw [R3 .x16 (by decide), I.regs .x16 (by decide)]
  obtain ⟨t9, r9, pc9, cb9, R9, M9, M9', rec9⟩ := seg_mid B H i s hpre hok c hc t3 pc3 cb3 hf3 z17
    (by rw [R3 .x21 (by decide), I.x21]) (by rw [R3 .x25 (by decide), I.x25])
    (by rw [R3 .x14 (by decide), I.x14]) (by rw [R3 .x15 (by decide), I.x15]) hl3 hxd
  have g21 : t9.getReg .x21 = s.getReg .x21 := by rw [R9 .x21 (by decide), R3 .x21 (by decide), I.x21]
  have g25 : t9.getReg .x25 = BitVec.ofNat 64 c := by rw [R9 .x25 (by decide), R3 .x25 (by decide), I.x25]
  have hl9 : EntryAt i (s.getReg .x21) t9 :=
    EntryAt.frame (fun a => ¬ CB.contains a ∧ ¬ (s.getReg .x16 ≠ 0 ∧ SIG.contains a))
    (fun a h => M9 a h.1 h.2)
    (fun a ha => ⟨data_not' _ (by decide) a ha, fun h => data_not' _ (by decide) a ha h.2⟩) hl3
  have gl : Rv.hw (t9.getMem (t9.getReg .x21)) 2 = BitVec.ofNat 64 (nl i) := entry_l i t9 g21 hl9
  obtain ⟨u, stu, pcu, u6, u7, u14, u15, u25, u28, u29, rgu, mmu⟩ :=
    B.store t9 pc9 (obl70_of i t9 c hc (by rw [g21]; exact hl9) gl g25)
  have q1 : (t9.getReg .x25 <<< 4 + 840 : Word) = BitVec.ofNat 64 (840 + 16 * c) := by
    rw [g25, show (840 : Word) = BitVec.ofNat 64 840 from rfl, shl4_add _ _ (by omega) (by norm_num)]
  have q2 : (t9.getReg .x25 <<< 4 + 848 : Word) = BitVec.ofNat 64 (848 + 16 * c) := by
    rw [g25, show (848 : Word) = BitVec.ofNat 64 848 from rfl, shl4_add _ _ (by omega) (by norm_num)]
  have q3 : (Rv.hw (t9.getMem (t9.getReg .x21)) 2 <<< 4 + 840 : Word) = BitVec.ofNat 64 (840 + 16 * nl i) := by
    rw [gl, show (840 : Word) = BitVec.ofNat 64 840 from rfl, shl4_add _ _ (by omega) (by norm_num)]
  rw [q1, q2, q3, g25, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega)] at mmu
  have u6' : u.getReg .x6 = BitVec.ofNat 64 (nl i) := by rw [u6, gl]
  have u25' : u.getReg .x25 = BitVec.ofNat 64 (c + 1) := by
    rw [u25, g25, show (1 : Word) = BitVec.ofNat 64 1 from rfl, add_ofNat _ _ (by omega)]
  have hb := ShrincsGolfCandidate.BigRung.Rv.Steps.branch (B.br3 u pcu)
    (show classify (.base (.BNE .x25 .x6 0x1f80)) = some (.branch .ne .x25 .x6 0xffffffffffffff80) from rfl) rfl
  rw [pcu, B.pcb0, B.pcb0'] at hb
  have hne : (CmpOp.ne.eval (u.getReg .x25) (u.getReg .x6)) = !decide (c + 1 = nl i) := by
    rw [u25', u6']
    by_cases h : c + 1 = nl i
    · simp [CmpOp.eval, h]
    · simp [CmpOp.eval, h, ofNat_ne (show c + 1 < 2 ^ 64 by omega) (show nl i < 2 ^ 64 by omega) h]
  rw [hne] at hb
  have cb9' := cb9
  simp only [cbWords_eq, stepW, List.cons.injEq] at cb9'
  obtain ⟨-, -, w90, w98, wa0, -, wb0, wb8⟩ := cb9'
  -- the store touches only PB
  have pbW : ∀ a, (a = BitVec.ofNat 64 (840 + 16 * nl i) ∨ a = BitVec.ofNat 64 (848 + 16 * c) ∨
      a = BitVec.ofNat 64 (840 + 16 * c)) → Wr i s a := by
    rintro a (h | h | h) <;> subst h <;> right <;> left <;>
      (rw [contains_ofNat _ (by omega)]; simp only [PB, Region.sub]; omega)
  have U : ∀ a, ¬ Wr i s a → u.getMem a = t9.getMem a := fun a h => by
    rw [mmu, if_neg (fun e => h (pbW a (Or.inl e))), if_neg (fun e => h (pbW a (Or.inr (Or.inl e)))),
      if_neg (fun e => h (pbW a (Or.inr (Or.inr e))))]
  have U' : ∀ a, (832 ≤ a.toNat → 1232 ≤ a.toNat) → u.getMem a = t9.getMem a := fun a h => by
    have nb : ∀ x, x < 1232 → 832 ≤ x → a ≠ BitVec.ofNat 64 x := fun x h1 h2 e => by
      have := h (by rw [e, toNat_ofNat_lt (by omega)]; omega); rw [e, toNat_ofNat_lt (by omega)] at this; omega
    rw [mmu, if_neg (nb _ (by omega) (by omega)), if_neg (nb _ (by omega) (by omega)),
      if_neg (nb _ (by omega) (by omega))]
  have T3 : ∀ a, ¬ CB.contains a → ¬ (s.getReg .x16 ≠ 0 ∧ SIG.contains a) → t9.getMem a = t.getMem a :=
    fun a h1 h2 => by rw [M9 a h1 h2, M3 a h1]
  have nCB : ∀ x, 192 ≤ x → x < 2 ^ 64 → ¬ CB.contains (BitVec.ofNat 64 x) := fun x h1 h2 => by
    rw [contains_ofNat _ h2]; simp [CB]; omega
  have nSIG : ∀ x, x < 2048 → ¬ SIG.contains (BitVec.ofNat 64 x) := fun x h1 => by
    rw [contains_ofNat _ (by omega)]; simp [SIG]; omega
  have Rall : RegsPreserved s u clob := regs_mono ((I.regs.trans (R3.trans R9)).trans
    (show RegsPreserved t9 u [.x6, .x7, .x14, .x15, .x25, .x28, .x29] from fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      exact rgu r hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2)) (by decide)
  refine ⟨_, (((r3.trans r9).trans (Reaches.of_steps stu)).trans (Reaches.of_steps hb)).of_eq ?_ ?_ ?_,
    ?_, ?_⟩
  · unfold chainK; omega
  · unfold chainC; omega
  · simp [chainQs]
  · by_cases h : c + 1 = nl i <;> simp [h] <;> rfl
  · have gx14 : t9.getReg .x14 = BitVec.ofNat 64 (slot0 i + 16 * c) := by
      rw [R9 .x14 (by decide), R3 .x14 (by decide), I.x14]
    have gx15 : t9.getReg .x15 = BitVec.ofNat 64 (bit0 i + c) := by
      rw [R9 .x15 (by decide), R3 .x15 (by decide), I.x15]
    refine ⟨?_, ?_, u25', ?_, ?_, fun r hr => by rw [MachineState.getReg_setPC]; exact Rall r hr,
      fun a h => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [MachineState.getReg_setPC, rgu _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), g21]
    · rw [MachineState.getReg_setPC, rgu _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), R9 .x24 (by decide), R3 .x24 (by decide), I.x24]
    · rw [MachineState.getReg_setPC, u14, gx14, show (16 : Word) = BitVec.ofNat 64 16 from rfl,
        add_ofNat _ _ (by omega), show slot0 i + 16 * c + 16 = slot0 i + 16 * (c + 1) by ring]
    · rw [MachineState.getReg_setPC, u15, gx15, show (1 : Word) = BitVec.ofNat 64 1 from rfl,
        add_ofNat _ _ (by omega)]; congr 1
    · rw [MachineState.getMem_setPC, U a h]
      have h' := h
      simp only [Wr, not_or, not_and] at h'
      by_cases hf : s.getReg .x16 = 0
      · rw [T3 a h'.1 (fun hh => hh.1 hf), I.mem a h]
      · have hs := h'.2.2 hf
        have ns : ∀ x, x = a → slot0 i ≤ x.toNat → x.toNat < slot0 i + 16 * nl i → False := fun x e h1 h2 => by
          subst e; exact hs.1 h1 h2
        rw [M9' a h'.1 (fun e => ns _ e.symm (by rw [toNat_ofNat_lt (by omega)]; omega)
            (by rw [toNat_ofNat_lt (by omega)]; omega))
          (fun e => ns _ e.symm (by rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, add_ofNat _ _ (by omega),
              toNat_ofNat_lt (by omega)]; omega)
            (by rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, add_ofNat _ _ (by omega),
              toNat_ofNat_lt (by omega)]; omega)) hs.2, M3 a h'.1, I.mem a h]
    · rw [MachineState.getMem_setPC, U' _ (by decide), wb0]
    · rw [MachineState.getMem_setPC, U' _ (by decide), wb8.1]
    · rw [MachineState.getMem_setPC, mmu, show (832 : Word) = BitVec.ofNat 64 832 from rfl,
        if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_neg (ofNat_ne (by omega) (by omega) (by omega)),
        if_neg (ofNat_ne (by omega) (by omega) (by omega)), T3 _ (nCB _ (by omega) (by omega))
        (fun h => nSIG _ (by omega) h.2)]
      exact I.pb0
    · intro j hj
      rw [MachineState.getMem_setPC, MachineState.getMem_setPC]
      by_cases hjc : j = c
      · subst hjc
        rw [mmu, if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_neg (ofNat_ne (by omega) (by omega)
          (by omega)), if_pos rfl, mmu, if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_pos rfl, w90, w98]
        exact ⟨rfl, rfl⟩
      · have hj' : j < c := by omega
        rw [mmu, if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_neg (ofNat_ne (by omega) (by omega)
          (by omega)), if_neg (ofNat_ne (by omega) (by omega) (by omega)), mmu, if_neg (ofNat_ne (by omega)
          (by omega) (by omega)), if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_neg (ofNat_ne (by omega)
          (by omega) (by omega)), T3 _ (nCB _ (by omega) (by omega)) (fun h => nSIG _ (by omega) h.2),
          T3 _ (nCB _ (by omega) (by omega)) (fun h => nSIG _ (by omega) h.2)]
        exact I.slots j hj'
    · rw [MachineState.getMem_setPC, mmu, if_pos rfl, T3 _ (nCB _ (by omega) (by omega))
        (fun h => nSIG _ (by omega) h.2), I.bm, wa0, List.range_succ, List.map_append]
      apply eq_ofNat_of_toNat
      have hlen : ((List.range c).map (ev H i s)).length = c := by simp
      have hbl := bitsNat_lt ((List.range c).map (ev H i s))
      rw [hlen] at hbl
      rw [BitVec.or_comm, or_toNat _ _ c (by rw [W_shl _ _ (by omega)]; simp [Nat.mul_mod_right])
        (by rw [toNat_ofNat_lt (lt_of_lt_of_le hbl (Nat.pow_le_pow_right (by norm_num) (by omega)))]; exact hbl),
        W_shl _ _ (by omega), toNat_ofNat_lt (lt_of_lt_of_le hbl (Nat.pow_le_pow_right (by norm_num) (by omega))),
        List.map_singleton, bitsNat_append, hlen, xbit_toNat]
      ring
    · intro hf j hj
      have e : ∀ a, read128 (u.setPC (if (!decide (c + 1 = nl i)) = true then B.entry + 0x30 else B.entry + 0xb4)) a
          = read128 u a := fun a => rfl
      rw [e, read128_ofNat _ _ (by omega),
        U' _ (by rw [toNat_ofNat_lt (by omega)]; omega), U' _ (by rw [toNat_ofNat_lt (by omega)]; omega),
        ← read128_ofNat _ _ (by omega)]
      by_cases hjc : j = c
      · subst hjc; exact (rec9 hf).1
      · have hj' : j < c := by omega
        have nT : ∀ x, x < 5328 → ¬ TAIL.contains (BitVec.ofNat 64 x) := fun x h => by
          rw [contains_ofNat _ (by omega)]; simp [TAIL]; omega
        have s8 : BitVec.ofNat 64 (slot0 i + 16 * c) + 8 = BitVec.ofNat 64 (slot0 i + 16 * c + 8) := by
          rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, add_ofNat _ _ (by omega)]
        rw [read128_ofNat _ _ (by omega), M9' _ (nCB _ (by omega) (by omega)) (ofNat_ne (by omega) (by omega)
          (by omega)) (by rw [s8]; exact ofNat_ne (by omega) (by omega) (by omega)) (nT _ (by omega)),
          M9' _ (nCB _ (by omega) (by omega)) (ofNat_ne (by omega) (by omega) (by omega))
          (by rw [s8]; exact ofNat_ne (by omega) (by omega) (by omega)) (nT _ (by omega)),
          M3 _ (nCB _ (by omega) (by omega)), M3 _ (nCB _ (by omega) (by omega)), ← read128_ofNat _ _ (by omega)]
        exact I.rslots hf j hj'
    · intro hf b hb
      have tb : ∀ (x y : MachineState), (∀ k < 4, tailDw x k = tailDw y k) → tailBit x b = tailBit y b :=
        fun x y h => by unfold tailBit; rw [h _ (by omega)]
      have ta : ∀ k < 4, (BitVec.ofNat 64 (TAIL.base + 8 * k)).toNat = 5328 + 8 * k := fun k hk => by
        rw [toNat_ofNat_lt (by simp [TAIL]; omega)]; simp [TAIL]
      rw [tb _ t9 (fun k hk => by unfold tailDw; exact U' _ (by rw [ta k hk]; omega)), (rec9 hf).2 b hb,
        tb t3 t (fun k hk => by unfold tailDw; exact M3 _ (by
          simp only [Region.contains, CB, ta k hk]; omega)), I.rbits hf b hb]
      by_cases h1 : b = bit0 i + c
      · subst h1; simp [show bit0 i + c - bit0 i = c by omega]
      · have : (bit0 i ≤ b ∧ b < bit0 i + c) ↔ (bit0 i ≤ b ∧ b < bit0 i + (c + 1)) := by omega
        simp [h1, this]

/-! ### The functional program, chain by chain -/

/-- The OPK input. -/
def opkQ (H : Hash) (i : Fin LAYERS) (s : MachineState) : Query :=
  packQuery (wordAH 3 i 0 (q s)) ((List.range (nl i)).map (ev H i s))

theorem prog_spec (H : Hash) (i : Fin LAYERS) (s : MachineState) :
    qtrace H (prog i s) = (List.range (nl i)).flatMap (chainQs H i s) ++ [opkQ H i s] ∧
      (eval H (prog i s)).1 = T128 (H (opkQ H i s)) ∧
      (eval H (prog i s)).2 = (List.range (nl i)).filterMap (fun c => (eval H (chainP i s c)).2) := by
  have hm : ∀ c ∈ List.range (nl i), qtrace H (chainP i s c) = chainQs H i s c ∧
      (eval H (chainP i s c)).1 = ev H i s c := fun c hc =>
    ⟨(chain_spec H i s c (List.mem_range.1 hc)).1, (chain_spec H i s c (List.mem_range.1 hc)).2.1⟩
  have e1 : ((List.range (nl i)).map fun c => eval H (chainP i s c)).map Prod.fst =
      (List.range (nl i)).map (ev H i s) := by
    rw [List.map_map]; exact List.map_congr_left (fun c hc => (hm c hc).2)
  have e2 : ((List.range (nl i)).map fun c => qtrace H (chainP i s c)).flatten =
      (List.range (nl i)).flatMap (chainQs H i s) := by
    rw [List.flatMap_def]; congr 1; exact List.map_congr_left (fun c hc => (hm c hc).1)
  unfold chainP at e1 e2
  unfold prog otsKey
  rw [frozen_l]
  simp only [qtrace_bind, eval_bind, qtrace_mapM, eval_mapM, qtrace_ask, eval_ask, qtrace_pure,
    eval_pure, List.append_nil]
  refine ⟨?_, ?_, ?_⟩
  · rw [e2, e1]; rfl
  · rw [e1]; rfl
  · rw [List.filterMap_map]; rfl

/-! ### The OPK buffer read back -/

theorem readWords_add (t : MachineState) : ∀ (a b : ℕ) (base : Word),
    t.readWords base (a + b) = t.readWords base a ++ t.readWords (base + BitVec.ofNat 64 (8 * a)) b := by
  intro a
  induction a with
  | zero => intro b base; simp [MachineState.readWords]
  | succ a ih =>
    intro b base
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [MachineState.readWords, ih, List.cons_append]
    congr 2
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

theorem readWords_one (t : MachineState) (base : Word) : t.readWords base 1 = [t.getMem base] := rfl

theorem readWords_lo (t : MachineState) (f : ℕ → BitVec 129) : ∀ l, l ≤ 24 →
    (∀ j < l, t.getMem (BitVec.ofNat 64 (840 + 16 * j)) = lo64 (lo (f j)) ∧
      t.getMem (BitVec.ofNat 64 (848 + 16 * j)) = hi64 (lo (f j))) →
    t.readWords 840 (2 * l) = loWs ((List.range l).map f) := by
  intro l
  induction l with
  | zero => intro _ _; rfl
  | succ l ih =>
    intro hl h
    rw [show 2 * (l + 1) = 2 * l + 2 by ring, readWords_add, ih (by omega) (fun j hj => h j (by omega)),
      List.range_succ, List.map_append]
    have loWs_append : ∀ (xs : List (BitVec 129)) (x : BitVec 129),
        loWs (xs ++ [x]) = loWs xs ++ [lo64 (lo x), hi64 (lo x)] := by
      intro xs x; induction xs with
      | nil => rfl
      | cons y ys ih' => simp only [List.cons_append, loWs, ih']
    rw [List.map_singleton, loWs_append]
    congr 1
    have e1 : (840 : Word) + BitVec.ofNat 64 (8 * (2 * l)) = BitVec.ofNat 64 (840 + 16 * l) := by
      rw [show (840 : Word) = BitVec.ofNat 64 840 from rfl, add_ofNat _ _ (by omega)]; congr 1; ring
    rw [e1]
    simp only [MachineState.readWords]
    rw [(h l (by omega)).1, show BitVec.ofNat 64 (840 + 16 * l) + 8 = BitVec.ofNat 64 (848 + 16 * l) by
      rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, add_ofNat _ _ (by omega)]; congr 1; omega, (h l (by omega)).2]

theorem readWords_zero (t : MachineState) : ∀ (z base : ℕ), base + 8 * z < 2 ^ 32 →
    (∀ k < z, t.getMem (BitVec.ofNat 64 (base + 8 * k)) = 0) →
    t.readWords (BitVec.ofNat 64 base) z = List.replicate z 0 := by
  intro z
  induction z with
  | zero => intro _ _ _; rfl
  | succ z ih =>
    intro base hb h
    simp only [MachineState.readWords, List.replicate_succ]
    rw [show BitVec.ofNat 64 base + 8 = BitVec.ofNat 64 (base + 8) by
      rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, add_ofNat _ _ (by omega)]]
    have h0 := h 0 (by omega); simp only [Nat.mul_zero, Nat.add_zero] at h0
    rw [h0, ih (base + 8) (by omega) (fun k hk => by
      rw [show base + 8 + 8 * k = base + 8 * (k + 1) by ring]; exact h (k + 1) (by omega))]

/-! ### The contract -/

theorem obl0_of (i : Fin LAYERS) (s : MachineState) (hE : EntryAt i (s.getReg .x21) s)
    (hl : Rv.hw (s.getMem (s.getReg .x21)) 2 = BitVec.ofNat 64 (nl i)) : Oblig.all s obl0 := by
  have hl24 := (layer_facts i).2.1
  have elo := hE.lo; have ehi := hE.hi; have eal := hE.al; have := fin4 i
  simp only [obl0, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, ld_hu, L4, shl4_eq,
    Nat.reduceDiv, hl, BitVec.add_zero]
  have p3 : (BitVec.ofNat 64 (nl i) <<< 4 + 840 : Word).toNat = 840 + 16 * nl i := by
    rw [show (840 : Word) = BitVec.ofNat 64 840 from rfl, shl4_add _ _ (by omega) (by norm_num),
      toNat_ofNat_lt (by omega)]
  have pk : ∀ k : ℕ, k ≤ 24 → (s.getReg .x21 + BitVec.ofNat 64 k : Word).toNat = (s.getReg .x21).toNat + k :=
    fun k hk => hE.add_toNat k hk
  have p4 := pk 4 (by norm_num); have p8 := pk 8 (by norm_num); have p12 := pk 12 (by norm_num)
  have p14 := pk 14 (by norm_num)
  have p832 : (832 : Word).toNat = 832 := rfl
  have p0 : (s.getReg .x21 + 0 : Word).toNat = (s.getReg .x21).toNat := by simp
  simp only [show (4 : Word) = BitVec.ofNat 64 4 from rfl, show (8 : Word) = BitVec.ofNat 64 8 from rfl,
    show (12 : Word) = BitVec.ofNat 64 12 from rfl, show (14 : Word) = BitVec.ofNat 64 14 from rfl]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | exact eal
    | (apply M.Lib.ne_of_toNat_ne; simp only [p0, p3, p4, p8, p12, p14, p832]; omega)
    | (simp only [accessValid, rangeValid, MEMORY_BYTES, p0, p3, p4, p8, p12, p14]; simp; omega)

theorem filterMap_some_eq {α β : Type} (f : α → Option β) (g : α → β) :
    ∀ (l : List α), (∀ x ∈ l, f x = some (g x)) → l.filterMap f = l.map g := by
  intro l; induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro h
    rw [List.filterMap_cons, h x (List.mem_cons_self ..), List.map_cons, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem pc_ne {image : Image} (B : Blocks image) : B.entry + 0x30 ≠ B.entry + 0xb4 := by
  intro h; have := congrArg (fun x => x - B.entry) h; simp at this

/-- **OTSKEY**: for layer `i`, exactly the inputs of `Spec.otsKey`, its public key at NB[8..23], the recorded
values (when `a6 ≠ 0`) in the layer's slots and extra bits; `steps i s` / `cycles i s`. -/
theorem contract {image : Image} (B : Blocks image) (H : Hash) (i : Fin LAYERS) :
    Routine H image B.entry .x4 (fun s => Pre i s ∧ (s.getReg .x16 ≠ 0 → B.recOk)) (steps i) (cycles i)
      (fun s => qtrace H (prog i s)) (Post H i) := by
  intro s hpc ⟨hpre, hok⟩
  obtain ⟨hl1, hl24, hw2, hw255, hs0, hs1, hs8, hb0, hi256, hnb1, hnb2, hopk, hnb3, hnb4⟩ := layer_facts i
  have e0 := entryAddr_toNat i; have h4 := fin4 i
  have gl : Rv.hw (s.getMem (s.getReg .x21)) 2 = BitVec.ofNat 64 (nl i) := entry_l i s rfl hpre.ent
  obtain ⟨t0, st0, pc0, i6, i7, i14, i15, i24, i25, rg0, mm0⟩ := B.init s hpc (obl0_of i s hpre.ent gl)
  have q3 : (Rv.hw (s.getMem (s.getReg .x21)) 2 <<< 4 + 840 : Word) = BitVec.ofNat 64 (840 + 16 * nl i) := by
    rw [gl, show (840 : Word) = BitVec.ofNat 64 840 from rfl, shl4_add _ _ (by omega) (by norm_num)]
  rw [q3, entry_i i s rfl hpre.ent] at mm0
  have hS8 : (BitVec.ofNat 64 i <<< 8) ||| (s.getReg .x10 <<< 24) = S8 i s := rfl
  rw [hS8] at mm0
  rw [entry_i i s rfl hpre.ent, hS8] at i24
  have R0 : RegsPreserved s t0 [.x6, .x7, .x14, .x15, .x24, .x25] := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact rg0 r hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2
  have W0 : ∀ a, (a.toNat < 832 ∨ 848 + 16 * nl i ≤ a.toNat) → t0.getMem a = s.getMem a := fun a h => by
    rw [mm0, if_neg (fun e => by rw [e, toNat_ofNat_lt (by omega)] at h; omega),
      if_neg (fun e => by rw [e] at h; simp at h; omega)]
  have I0 : Inv H i s 0 t0 := by
    refine ⟨by rw [R0 .x21 (by decide)], i24, i25, ?_, ?_, regs_mono R0 (by decide),
      fun a h => ?_, ?_, ?_, ?_, fun j hj => absurd hj (Nat.not_lt_zero _), ?_,
      fun _ j hj => absurd hj (Nat.not_lt_zero _), fun _ b hb => ?_⟩
    · rw [i14, entry_slot i s rfl hpre.ent]; simp
    · rw [i15, entry_bit i s rfl hpre.ent]; simp
    · have c1 : Wr i s (BitVec.ofNat 64 (840 + 16 * nl i)) := by
        right; left; rw [contains_ofNat _ (by omega)]; simp only [PB, Region.sub]; omega
      have c2 : Wr i s 832 := by right; left; simp [Region.contains, PB, Region.sub]
      rw [mm0, if_neg (by rintro rfl; exact h c1), if_neg (by rintro rfl; exact h c2)]
    · rw [W0 _ (by left; decide)]; exact hpre.cb48
    · rw [W0 _ (by left; decide)]; exact hpre.cb56
    · have n1 : (832 : Word) ≠ BitVec.ofNat 64 (840 + 16 * nl i) :=
        ofNat_ne (a := 832) (by norm_num) (by omega) (by omega)
      rw [mm0, if_neg n1, if_pos rfl]
    · rw [mm0, if_pos rfl]; rfl
    · have : tailBit t0 b = tailBit s b := by
        unfold tailBit tailDw
        rw [W0 _ (by right; rw [toNat_ofNat_lt (by simp [TAIL]; omega)]; simp [TAIL]; omega)]
      rw [this]; simp
  obtain ⟨t, k, c, qs, rl, ⟨n, hn, I, hpcn, hk, hc, hqs⟩, hdone⟩ :=
    Reaches.loop (H := H) (image := image)
      (fun t k c qs => ∃ n, n ≤ nl i ∧ Inv H i s n t ∧
        t.pc = (if n = nl i then B.entry + 0xb4 else B.entry + 0x30) ∧ k = n * chainK i s ∧
        c = n * chainC i s ∧ qs = (List.range n).flatMap (chainQs H i s))
      (fun t => t.pc = B.entry + 0xb4) (fun t => nl i - (t.getReg .x25).toNat) (s := t0)
      ⟨0, by omega, I0, by rw [if_neg (by omega)]; exact pc0, by simp, by simp, by simp⟩
      (by
        intro t k c qs _ ⟨n, hn, I, hpcn, hk, hc, hqs⟩ hnd
        have hnl : n < nl i := by
          by_contra h
          rw [if_pos (by omega)] at hpcn; exact hnd hpcn
        rw [if_neg (by omega)] at hpcn
        obtain ⟨u, ru, hpu, Iu⟩ := chain_body B H i s hpre hok n hnl t hpcn I
        refine ⟨u, _, _, _, ru, ⟨n + 1, by omega, Iu, hpu, by rw [hk]; ring, by rw [hc]; ring, ?_⟩, ?_⟩
        · rw [hqs, List.range_succ, List.flatMap_append]; simp
        · rw [I.x25, Iu.x25, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]; omega)
  have hnl : n = nl i := by
    by_contra h; rw [if_neg h] at hpcn; exact pc_ne B (hpcn.symm.trans hdone)
  subst hnl
  rw [if_pos rfl] at hpcn
  have hlt : EntryAt i (s.getReg .x21) t := EntryAt.frame (fun a => ¬ Wr i s a) I.mem (fun a ha => by
      simp only [Wr, not_or, not_and]
      refine ⟨data_not' _ (by decide) a ha, data_not' _ (by simp [PB, Region.sub]; omega) a ha,
        fun _ => ⟨fun h1 h2 => ?_, data_not' TAIL (by decide) a ha⟩⟩
      have := (layer_facts i).2.2.2.2.2.1; omega) hpre.ent
  obtain ⟨t1, st1, pc1, j10, j11, j31, rg1, mm1⟩ := B.callHn t hpcn (by
    exact entry_obl (by rw [I.x21]; exact hlt) 16 (by decide) (by decide))
  have j11' : t1.getReg .x11 = BitVec.ofNat 64 (64 * nb i) := by rw [j11, entry_opk i t I.x21 hlt]
  have hpreN : M.Lib.HN.Pre t1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [j11', toNat_ofNat_lt (by omega)]; omega
    · rw [j11', toNat_ofNat_lt (by omega)]; omega
    · rw [j10]; rfl
    · rw [j10, j11', toNat_ofNat_lt (by omega)]; simp [MEMORY_BYTES]; omega
    · rw [j31]; exact B.evenc0
  obtain ⟨t2, r2, pc2, P2⟩ := (M.Lib.HN.contract B.hn H).call ((Reaches.of_steps (H := H) st0).trans
    (rl.trans (Reaches.of_steps st1))) pc1 hpreN
  rw [j31] at pc2
  have hblk : M.Lib.HN.blocks t1 = nb i - 1 := by
    unfold M.Lib.HN.blocks; rw [j11', toNat_ofNat_lt (by omega)]; omega
  set es := (List.range (nl i)).map (ev H i s) with hes
  have hbl : bitsNat es < 2 ^ 24 := lt_of_lt_of_le (by have := bitsNat_lt es; simpa [hes] using this)
    (Nat.pow_le_pow_right (by norm_num) hl24)
  have zfact : ∀ i : Fin LAYERS, 8 * nb i - 2 * nl i - 2 = 0 ∨ nl i = 24 := by decide
  have hq : M.Lib.HN.query t1 = opkQ H i s := by
    unfold M.Lib.HN.query
    rw [hblk, j10, show nb i - 1 + 1 = nb i by omega,
      show 8 * nb i = 1 + 2 * nl i + 1 + (8 * nb i - 2 * nl i - 2) by omega,
      readWords_add, readWords_add, readWords_add, readWords_one, readWords_one]
    have rw1 : ∀ b n, t1.readWords b n = t.readWords b n := fun b n =>
      ShrincsGolfCandidate.BigRung.Rv.readWords_congr _ _ (fun j _ => mm1 _)
    rw [rw1, rw1, mm1, mm1]
    have a1 : (832 : Word) + BitVec.ofNat 64 (8 * 1) = 840 := rfl
    have a2 : (832 : Word) + BitVec.ofNat 64 (8 * (1 + 2 * nl i)) = BitVec.ofNat 64 (840 + 16 * nl i) := by
      rw [show (832 : Word) = BitVec.ofNat 64 832 from rfl, add_ofNat _ _ (by omega)]; congr 1; ring
    have a3 : (832 : Word) + BitVec.ofNat 64 (8 * (1 + 2 * nl i + 1)) = BitVec.ofNat 64 (848 + 16 * nl i) := by
      rw [show (832 : Word) = BitVec.ofNat 64 832 from rfl, add_ofNat _ _ (by omega)]; congr 1; ring
    rw [a1, a2, a3, readWords_lo t (ev H i s) (nl i) hl24 I.slots, I.bm, I.pb0,
      readWords_zero t _ _ (by omega) (fun k hk => by
        rcases zfact i with hz | hz
        · omega
        · rw [I.mem _ (not_wr_lit i s _ (by omega))]
          have := hpre.pbz k (by omega); rw [show 1232 + 8 * k = 848 + 16 * nl i + 8 * k by omega] at this
          exact this)]
    simp only [List.singleton_append, List.append_assoc]
    have hlen : es.length = nl i := by rw [hes, List.length_map, List.length_range]
    have hq' := opk_query (S8 i s ||| 3) es (BitVec.ofNat 64 (bitsNat es)) (toNat_ofNat_lt (by omega))
      (8 * nb i - 2 * nl i - 2) (nb i - 1) (by rw [hlen]; omega)
    rw [(S8_lit i s hpre.q).2.2] at hq'
    exact hq'
  have r3 := ShrincsGolfCandidate.BigRung.Rv.Steps.ret (B.ret t2 pc2)
  have g4 : t2.getReg .x4 = s.getReg .x4 := by
    rw [P2.regs .x4 (by decide), rg1 _ (by decide) (by decide) (by decide), I.regs .x4 (by decide)]
  obtain ⟨hps, hpo, hpv⟩ := prog_spec H i s
  have recs : s.getReg .x16 ≠ 0 → ∀ c < nl i, ((eval H (prog i s)).2).getD c 0 = rv H i s c := by
    intro hf c hc
    rw [hpv, filterMap_some_eq _ _ _ (fun c hc => (chain_spec H i s c (List.mem_range.1 hc)).2.2 hf)]
    simp [hc]
  have M2 : ∀ a, ¬ (NB.sub 8 32).contains a → t2.getMem a = t.getMem a := fun a h => by
    rw [P2.frame a h, mm1]
  have nNB : ∀ x, 232 ≤ x → x < 2 ^ 64 → ¬ (NB.sub 8 32).contains (BitVec.ofNat 64 x) := fun x h1 h2 => by
    rw [contains_ofNat _ h2]; simp [NB, Region.sub]; omega
  refine ⟨_, ((r2.trans (Reaches.of_steps r3))).of_eq ?_ ?_ ?_, ?_, ?_⟩
  · rw [hk]; unfold steps; omega
  · rw [hc, hblk]; unfold cycles; rw [show nb i - 1 + 1 = nb i by omega]; omega
  · show _ = qtrace H (prog i s)
    rw [hqs, hq, hps]; simp
  · show (t2.getReg .x4 &&& ~~~1#64) = _
    rw [g4]; exact ShrincsGolfCandidate.BigRung.Rv.and_not_one_of_even hpre.link
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show read128 t2 0xc8 = _
      rw [P2.node, hq, hpo]; rfl
    · intro hf c hc
      show read128 t2 _ = _
      rw [recs hf c hc, read128_ofNat _ _ (by omega), M2 _ (nNB _ (by omega) (by omega)),
        M2 _ (nNB _ (by omega) (by omega)), ← read128_ofNat _ _ (by omega)]
      exact I.rslots hf c hc
    · intro hf b hb
      have tb : tailBit t2 b = tailBit t b := by
        unfold tailBit tailDw
        rw [M2 _ (nNB _ (by simp [TAIL]; omega) (by simp [TAIL]; omega))]
      show tailBit t2 b = _
      rw [tb, I.rbits hf b hb]
      by_cases h : bit0 i ≤ b ∧ b < bit0 i + nl i
      · rw [recs hf _ (by omega)]
      · simp [h]
    · intro a h1 h2
      show t2.getMem a = _
      rw [M2 a h2, I.mem a h1]
    · show t2.getMem _ = _; rw [M2 _ (by decide)]; exact I.cb48
    · show t2.getMem _ = _; rw [M2 _ (by decide)]; exact I.cb56
    · intro r hr
      show t2.getReg r = _
      have : r ≠ .x5 ∧ r ≠ .x12 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x31 := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact hr (by decide)
      rw [P2.regs r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨this.1, this.2.1⟩),
        rg1 r this.2.2.1 this.2.2.2.1 this.2.2.2.2, I.regs r hr]

end ShrincsGolfCandidate.BigRung.M.Tree.OTSKEY
#print axioms ShrincsGolfCandidate.BigRung.M.Tree.OTSKEY.contract
