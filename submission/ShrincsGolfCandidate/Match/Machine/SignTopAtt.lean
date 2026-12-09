import ShrincsGolfCandidate.Match.Machine.SignTopTry

/-! # Lane S0: one attempt, and the memo of failed leaves -/

namespace ShrincsGolfCandidate.S2769.Machine.SgTop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

shrincs_block t131 := symRun {} (mC 127 12) (mP 127) 60
shrincs_block t144 := symRun {} (mC 139 3) (mP 139) 60
shrincs_block t147 := symRun {} (mC 142 2) (mP 142) 60
shrincs_block t149 := symRun {} (mC 144 6) (mP 144) 60
shrincs_block t156 := symRun {} (mC 150 1) (mP 150) 60
shrincs_block t158 := symRun {} (mC 152 1) (mP 152) 60
shrincs_block t159 := symRun {} (mC 153 1) (mP 153) 60
shrincs_block t160 := symRun {} (mC 154 2) (mP 154) 60
shrincs_block t162 := symRun {} (mC 156 2) (mP 156) 60
shrincs_block t164 := symRun {} (mC 158 10) (mP 158) 60
shrincs_block t174 := symRun {} (mC 168 2) (mP 168) 60
shrincs_block t176 := symRun {} (mC 170 11) (mP 170) 60
shrincs_block t187 := symRun {} (mC 181 3) (mP 181) 60
shrincs_block t190 := symRun {} (mC 184 2) (mP 184) 60
shrincs_block t192 := symRun {} (mC 186 1) (mP 186) 60

/-! ### Before the attempt -/

/-- Salt, leaves and the quotient of the top sibling are stored; then `decode_hmsg_fields` is called. -/
theorem pre_run (s : MachineState) (hpc : s.pc = mP 127) {t3 : Scheme.Top} {r0 : RVal} {trial rej : Nat} (h : Regs s t3 r0 trial rej) (ht : trial < 2 ^ 64)
    (hT : TopAt s t3) {a b : Nat} (ha : a < 416) (h12 : s.getReg .x12 = BitVec.ofNat 64 a) (h13 : s.getReg .x13 = BitVec.ofNat 64 b) :
    ∃ t k, k ≤ 23 ∧ Steps signImage s k k t ∧ t.pc = SG_PC_decode_hmsg_fields ∧ t.getReg .x1 = mP 150 ∧ t.getReg .x12 = BitVec.ofNat 64 a ∧
      t.getReg .x13 = BitVec.ofNat 64 b ∧ t.getReg .x24 = BitVec.ofNat 64 a ∧ t.getReg .x25 = BitVec.ofNat 64 b ∧ t.getMem ADDR_R97 = saltLo r0 trial ∧
      t.getMem (ADDR_R97 + 8#64) = saltHi r0 trial ∧ W2At t ADDR_CARRY (authTopStrip (topSib t3 a)).1 ∧ RegsPreserved bClob s t ∧
      MemEqOutside [(0x1060, 0x1070), (0x1090, 0x10a0)] s t := by
  obtain ⟨e1, e2⟩ := rAt_words r0 trial ht
  have s1 : Steps signImage s 12 12 (t131.res.toState s) := m_steps 127 12 t131 (by decide) s hpc (by simp [Result.obligs, t131.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, accessValid, rangeValid, MEMORY_BYTES, h.x4])
  have p1 : (t131.res.toState s).pc = if a / 256 = 0 then mP 139 else mP 142 := by
    change (if s.getReg .x12 >>> 8 != 0#64 then mP 142 else mP 139) = _
    rw [h12, bv_shr_ofNat_eq a 8 (by omega)]
    by_cases h0 : a / 256 = 0
    · rw [if_pos h0, if_neg (by rw [bne_iff_ne, show a / 2 ^ 8 = 0 from h0]; exact fun h => h rfl)]
    · rw [if_neg h0, if_pos (by rw [bne_iff_ne]; exact ofNat_ne (by omega) (by decide) h0)]
  have r1 : RegsPreserved bClob s (t131.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : MemEqOutside [(0x1060, 0x1070)] s (t131.res.toState s) := SymState.memEqOutside s _ fun kv hkv x hx => by
    have h0 := hx _ (List.mem_singleton.2 rfl)
    simp only [t131.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> rintro rfl <;> simp [Addr.eval, E.eval, BinOp.eval, h.x4] at h0
  have w1 : (t131.res.toState s).getMem ADDR_R97 = saltLo r0 trial := by
    rw [Result.toState_getMem]; simp (config := { decide := true }) only [t131.res, memEval, Addr.eval, E.eval, BinOp.eval, h.x4, ADDR_R97, BitVec.reduceAdd, BitVec.add_zero, ite_true, ite_false]
    rw [h.x8, h.x18]; exact e1
  have w2 : (t131.res.toState s).getMem (ADDR_R97 + 8#64) = saltHi r0 trial := by
    rw [Result.toState_getMem]; simp (config := { decide := true }) only [t131.res, memEval, Addr.eval, E.eval, BinOp.eval, h.x4, ADDR_R97, BitVec.reduceAdd, BitVec.add_zero, ite_true, ite_false]
    rw [saltHi, ← e2, ← h.x8, ← h.x18, ← h.x9]; rfl
  have q1 : (t131.res.toState s).getReg .x24 = BitVec.ofNat 64 a := h12
  have q2 : (t131.res.toState s).getReg .x25 = BitVec.ofNat 64 b := h13
  generalize t131.res.toState s = u at *
  have hx21 : u.getReg .x21 = 0x1380#64 := (r1 _ (by decide)).trans h.x21
  have hT' : TopAt u t3 := ⟨(m1 _ (by decide)).trans hT.1, (m1 _ (by decide)).trans hT.2.1, ⟨(m1 _ (by decide)).trans hT.2.2.1.1, (m1 _ (by decide)).trans hT.2.2.1.2⟩,
    ⟨(m1 _ (by decide)).trans hT.2.2.2.1, (m1 _ (by decide)).trans hT.2.2.2.2⟩⟩
  obtain ⟨v, k, hk, s2, p2, g6, g7, r2, m2⟩ : ∃ v k, k ≤ 3 ∧ Steps signImage u k k v ∧ v.pc = mP 144 ∧
      v.getReg .x6 = BitVec.ofNat 64 (authTopStrip (topSib t3 a)).1 ∧ v.getReg .x7 = BitVec.ofNat 64 ((authTopStrip (topSib t3 a)).1 / 2 ^ 64) ∧
      RegsPreserved [.x6, .x7] u v ∧ ∀ x, v.getMem x = u.getMem x := by
    rw [topStrip t3 ha]
    by_cases h0 : a / 256 = 0
    · rw [if_pos h0] at p1 ⊢
      refine ⟨_, 3, le_rfl, m_steps 139 3 t144 (by decide) u p1 ?_, rfl, ?_, ?_, SymState.regsPreserved rfl u _, fun x => rfl⟩
      · simp only [Result.obligs, t144.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx21]; decide
      · change u.getMem (u.getReg .x21 + 32#64) = _
        rw [hx21]; exact hT'.2.2.2.1
      · change u.getMem (u.getReg .x21 + 40#64) = _
        rw [hx21]; exact hT'.2.2.2.2
    · rw [if_neg h0] at p1 ⊢
      refine ⟨_, 2, by decide, m_steps 142 2 t147 (by decide) u p1 ?_, rfl, ?_, ?_, SymState.regsPreserved rfl u _, fun x => rfl⟩
      · simp only [Result.obligs, t147.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx21]; decide
      · change u.getMem (u.getReg .x21 + 16#64) = _
        rw [hx21]; exact hT'.2.2.1.1
      · change u.getMem (u.getReg .x21 + 24#64) = _
        rw [hx21]; exact hT'.2.2.1.2
  have hv4 : v.getReg .x4 = 0x1000#64 := (r2 _ (by decide)).trans ((r1 _ (by decide)).trans h.x4)
  have s3 : Steps signImage v 6 6 (t149.res.toState v) := m_steps 144 6 t149 (by decide) v p2 (by simp [Result.obligs, t149.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, accessValid, rangeValid, MEMORY_BYTES, hv4])
  have m3 : MemEqOutside [(0x1090, 0x10a0)] v (t149.res.toState v) := SymState.memEqOutside v _ fun kv hkv x hx => by
    have h0 := hx _ (List.mem_singleton.2 rfl)
    simp only [t149.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> rintro rfl <;> simp [Addr.eval, E.eval, BinOp.eval, hv4] at h0
  have r3 : RegsPreserved bClob v (t149.res.toState v) := SymState.regsPreserved rfl v _
  have q3 : v.getReg .x24 = BitVec.ofNat 64 a := (r2 _ (by decide)).trans q1
  have q4 : v.getReg .x25 = BitVec.ofNat 64 b := (r2 _ (by decide)).trans q2
  refine ⟨t149.res.toState v, _, ?_, (s1.trans s2).trans s3, rfl, rfl, q3, q4, q3, q4, ?_, ?_, ⟨?_, ?_⟩, ?_, fun x hx => ?_⟩
  · omega
  · rw [m3 _ (by decide), m2, w1]
  · rw [m3 _ (by decide), m2, w2]
  · rw [Result.toState_getMem]; simp (config := { decide := true }) only [t149.res, memEval, Addr.eval, E.eval, BinOp.eval, hv4, ADDR_CARRY, BitVec.reduceAdd, BitVec.add_zero, ite_true, ite_false]; exact g6
  · rw [Result.toState_getMem]; simp (config := { decide := true }) only [t149.res, memEval, Addr.eval, E.eval, BinOp.eval, hv4, ADDR_CARRY, BitVec.reduceAdd, BitVec.add_zero, ite_true, ite_false]; exact g7
  · exact (r1.trans r2 (c := bClob) (by decide) (by decide)).trans r3 (fun _ h => h) (fun _ h => h)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx
    rw [m3 x (by simpa using hx.2), m2, m1 x (by simpa using hx.1)]

/-! ### After a failed attempt -/

/-- The memo of a failed layer. -/
def nb3 (l : Nat) (gd : GoodDigest) (b3 : List Nat) : List Nat := if l = 3 then gd.pos.lf3.val :: b3 else b3
def nb2 (l : Nat) (gd : GoodDigest) (b2 : List (Nat × Nat)) : List (Nat × Nat) := if l = 2 then (gd.pos.lf3.val, gd.pos.lf2.val) :: b2 else b2

theorem env_bits {s t : MachineState} {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : RVal} {trial rej : Nat} {b3 c3 : List Nat} {b2 c2 : List (Nat × Nat)}
    (h : Env s seed msg t3 r0 trial rej b3 b2) (hr : RegsPreserved bClob s t) (hm : ∀ a : Word, Prot a.toNat → t.getMem a = s.getMem a)
    (m3 : Bits t 0x60000 512 (f3 c3)) (m2 : Bits t 0x61000 (2 ^ 18) (f2 c2)) : Env t seed msg t3 r0 trial rej c3 c2 where
  fx := h.fx.frame hm
  m3 := m3
  m2 := m2
  rg := ⟨(hr _ (by decide)).trans h.rg.x2, (hr _ (by decide)).trans h.rg.x8, (hr _ (by decide)).trans h.rg.x9, (hr _ (by decide)).trans h.rg.x18,
    (hr _ (by decide)).trans h.rg.x19, (hr _ (by decide)).trans h.rg.x20, (hr _ (by decide)).trans h.rg.x21, (hr _ (by decide)).trans h.rg.x22, (hr _ (by decide)).trans h.rg.x23, (hr _ (by decide)).trans h.rg.x4⟩

/-- A word of a bitmap is not read by anything else. -/
theorem not_prot {n : Nat} (h1 : 0x60000 ≤ n) (h2 : n < 0x70000) {a : Word} (ha : Prot a.toNat) : a ≠ BitVec.ofNat 64 n := by
  rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at ha
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_MS = 0xffe8f0 := rfl
  unfold Prot at ha; omega

theorem set3_run (s : MachineState) (hpc : s.pc = mP 158) {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : RVal} {trial rej : Nat} {b3 : List Nat}
    {b2 : List (Nat × Nat)} (h : Env s seed msg t3 r0 trial rej b3 b2) {a : Nat} (ha : a < 512) (h24 : s.getReg .x24 = BitVec.ofNat 64 a) :
    ∃ t, Steps signImage s 10 10 t ∧ t.pc = mP 181 ∧ Env t seed msg t3 r0 trial rej (a :: b3) b2 := by
  have hA : (s.getReg .x24 >>> 6) <<< 3 + BitVec.ofNat 64 0x60000 = BitVec.ofNat 64 (0x60000 + 8 * (a / 64)) := by rw [h24, bitA a _ (by omega)]
  have hm : ∀ x, (t164.res.toState s).getMem x = if x = (s.getReg .x24 >>> 6) <<< 3 + BitVec.ofNat 64 0x60000 then
      s.getMem ((s.getReg .x24 >>> 6) <<< 3 + BitVec.ofNat 64 0x60000) ||| 1#64 <<< ((s.getReg .x24).toNat % 64) else s.getMem x := fun x => rfl
  rw [hA, h24] at hm
  refine ⟨_, m_steps 158 10 t164 (by decide) s hpc ?_, rfl, env_bits h (SymState.regsPreserved rfl s _) (fun x hx => ?_) (h.m3.set ha (by decide) ?_ (fun x hx => ?_) fun j hj => ?_)
    (h.m2.frame (by decide) fun x h1 h2 => ?_)⟩
  · change accessValid ((s.getReg .x24 >>> 6) <<< 3 + BitVec.ofNat 64 0x60000) 8 = true
    rw [h24]; exact bitOK a _ (by omega) (by decide) (by decide)
  · rw [hm, if_neg (not_prot (by omega) (by omega) hx)]
  · rw [hm, if_pos rfl]
  · rw [hm, if_neg hx]
  · rw [f3, f3, List.contains_cons, Bool.or_comm]; rfl
  · rw [hm, if_neg]; rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h1; omega

theorem set2_run (s : MachineState) (hpc : s.pc = mP 170) {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : RVal} {trial rej : Nat} {b3 : List Nat}
    {b2 : List (Nat × Nat)} (h : Env s seed msg t3 r0 trial rej b3 b2) {a b : Nat} (ha : a < 512) (hb : b < 512) (h24 : s.getReg .x24 = BitVec.ofNat 64 a)
    (h25 : s.getReg .x25 = BitVec.ofNat 64 b) :
    ∃ t, Steps signImage s 11 11 t ∧ t.pc = mP 181 ∧ Env t seed msg t3 r0 trial rej b3 ((a, b) :: b2) := by
  have hI : s.getReg .x24 <<< 9 ||| s.getReg .x25 = BitVec.ofNat 64 (a * 512 + b) := by rw [h24, h25, idx2 ha hb]
  have hA : ((s.getReg .x24 <<< 9 ||| s.getReg .x25) >>> 6) <<< 3 + BitVec.ofNat 64 0x61000 = BitVec.ofNat 64 (0x61000 + 8 * ((a * 512 + b) / 64)) := by rw [hI, bitA _ _ (by omega)]
  have hm : ∀ x, (t176.res.toState s).getMem x = if x = ((s.getReg .x24 <<< 9 ||| s.getReg .x25) >>> 6) <<< 3 + BitVec.ofNat 64 0x61000 then
      s.getMem (((s.getReg .x24 <<< 9 ||| s.getReg .x25) >>> 6) <<< 3 + BitVec.ofNat 64 0x61000) ||| 1#64 <<< ((s.getReg .x24 <<< 9 ||| s.getReg .x25).toNat % 64) else s.getMem x :=
    fun x => rfl
  rw [hA, hI] at hm
  refine ⟨_, m_steps 170 11 t176 (by decide) s hpc ?_, rfl, env_bits h (SymState.regsPreserved rfl s _) (fun x hx => ?_) (h.m3.frame (by decide) fun x h1 h2 => ?_)
    (h.m2.set (i := a * 512 + b) (by omega) (by decide) ?_ (fun x hx => ?_) fun j hj => ?_)⟩
  · change accessValid (((s.getReg .x24 <<< 9 ||| s.getReg .x25) >>> 6) <<< 3 + BitVec.ofNat 64 0x61000) 8 = true
    rw [hI]; exact bitOK _ _ (by omega) (by decide) (by decide)
  · rw [hm, if_neg (not_prot (by omega) (by omega) hx)]
  · rw [hm, if_neg]; rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h2; omega
  · rw [hm, if_pos rfl]
  · rw [hm, if_neg hx]
  · rw [f2, f2, List.contains_cons, Bool.or_comm]; congr 1
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, Prod.mk.injEq]; omega

/-- Where the loop stands after a failed attempt. -/
def Cont (t : MachineState) (seed : BitVec 128) (msg : Message) (t3 : Scheme.Top) (r0 : RVal) (trial rej : Nat) (b3 : List Nat) (b2 : List (Nat × Nat)) : Prop :=
  if rej + 1 > REJ_CAP ∨ ¬ trial + 1 < 2 ^ 26 then t.pc = mP 189 else t.pc = mP 90 ∧ Env t seed msg t3 r0 (trial + 1) (rej + 1) b3 b2 ∧ BufAt t msg

/-- `sg_rej_inc`. -/
theorem inc_run (s : MachineState) (hpc : s.pc = mP 181) {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : RVal} {trial rej : Nat} {b3 : List Nat}
    {b2 : List (Nat × Nat)} (h : Env s seed msg t3 r0 trial rej b3 b2) (ht : trial < 2 ^ 26) (hj : rej ≤ 25) :
    ∃ t k, k ≤ 17 ∧ Steps signImage s k k t ∧ Cont t seed msg t3 r0 trial rej b3 b2 := by
  have e1 : s.getReg .x20 + 1#64 = BitVec.ofNat 64 (rej + 1) := by rw [h.rg.x20]; exact bv_ofNat_add ..
  have s1 : Steps signImage s 3 3 (t187.res.toState s) := m_steps 181 3 t187 (by decide) s hpc trivial
  have p1 : (t187.res.toState s).pc = if rej + 1 > REJ_CAP then mP 189 else mP 184 := by
    change (if (25#64).ult (s.getReg .x20 + 1#64) then mP 189 else mP 184) = _
    rw [e1, bv_ult_eq, bv_ofNat_toNat_of_lt (by decide), bv_ofNat_toNat_of_lt (by omega)]
    by_cases hc : rej + 1 > REJ_CAP
    · rw [if_pos hc, if_pos (decide_eq_true hc)]
    · rw [if_neg hc, if_neg (by rw [decide_eq_true_eq]; exact hc)]
  have q20 : (t187.res.toState s).getReg .x20 = BitVec.ofNat 64 (rej + 1) := e1
  have r1 : RegsPreserved [.x5, .x20] s (t187.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (t187.res.toState s).getMem a = s.getMem a := fun a => rfl
  generalize t187.res.toState s = u at *
  unfold Cont
  by_cases hc : rej + 1 > REJ_CAP
  · rw [if_pos hc] at p1
    simp only [if_pos (show rej + 1 > REJ_CAP ∨ ¬ trial + 1 < 2 ^ 26 from Or.inl hc)]
    exact ⟨u, 3, by decide, s1, p1⟩
  rw [if_neg hc] at p1
  have e2 : u.getReg .x18 + 1#64 = BitVec.ofNat 64 (trial + 1) := by rw [r1 _ (by decide), h.rg.x18]; exact bv_ofNat_add ..
  have s2 : Steps signImage u 2 2 (t190.res.toState u) := m_steps 184 2 t190 (by decide) u p1 trivial
  have p2 : (t190.res.toState u).pc = if trial + 1 < 2 ^ 26 then mP 78 else mP 186 := by
    change (if (u.getReg .x18 + 1#64).ult (u.getReg .x19) then mP 78 else mP 186) = _
    rw [e2, r1 _ (by decide), h.rg.x19, bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by decide)]
    by_cases h' : trial + 1 < 2 ^ 26
    · rw [if_pos h', if_pos (decide_eq_true h')]
    · rw [if_neg h', if_neg (by rw [decide_eq_true_eq]; exact h')]
  have q18 : (t190.res.toState u).getReg .x18 = BitVec.ofNat 64 (trial + 1) := e2
  have r2 : RegsPreserved [.x18] u (t190.res.toState u) := SymState.regsPreserved rfl u _
  have m2 : ∀ a, (t190.res.toState u).getMem a = u.getMem a := fun a => rfl
  generalize t190.res.toState u = v at *
  by_cases h' : trial + 1 < 2 ^ 26
  swap
  · rw [if_neg h'] at p2
    simp only [if_pos (show rej + 1 > REJ_CAP ∨ ¬ trial + 1 < 2 ^ 26 from Or.inr h')]
    exact ⟨_, 6, by decide, (s1.trans s2).trans (m_steps 186 1 t192 (by decide) v p2 trivial), rfl⟩
  rw [if_pos h'] at p2
  simp only [if_neg (show ¬ (rej + 1 > REJ_CAP ∨ ¬ trial + 1 < 2 ^ 26) from fun h => h.elim hc fun h => h h')]
  have m12 : ∀ a, v.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have fv := h.fx.frame fun a _ => m12 a
  obtain ⟨w, s3, p3, b3', r3, m3⟩ := prep_run v p2 msg fv.ms
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_MS = 0xffe8f0 := rfl
  have keep : ∀ a : Word, Prot a.toNat ∨ 0x60000 ≤ a.toNat ∧ a.toNat < 0x70000 → w.getMem a = s.getMem a := fun a ha => by
    rw [m3 a (by unfold Prot at ha; simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega), m12]
  have reg : ∀ r, r ∉ [Reg.x5, Reg.x6, Reg.x10, Reg.x18, Reg.x20] → w.getReg r = s.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [r3 r (by simp [hr]), r2 r (by simp [hr]), r1 r (by simp [hr])]
  refine ⟨w, 17, le_rfl, (s1.trans s2).trans s3, p3, ⟨h.fx.frame fun a ha => keep a (Or.inl ha), h.m3.frame (by decide) fun a h1 h2 => keep a (Or.inr (by omega)),
    h.m2.frame (by decide) fun a h1 h2 => keep a (Or.inr (by omega)), ?_⟩, b3'⟩
  exact ⟨(reg _ (by decide)).trans h.rg.x2, (reg _ (by decide)).trans h.rg.x8, (reg _ (by decide)).trans h.rg.x9, (r3 _ (by decide)).trans q18, (reg _ (by decide)).trans h.rg.x19,
    (r3 _ (by decide)).trans ((r2 _ (by decide)).trans q20), (reg _ (by decide)).trans h.rg.x21, (reg _ (by decide)).trans h.rg.x22, (reg _ (by decide)).trans h.rg.x23, (reg _ (by decide)).trans h.rg.x4⟩

/-- From the return of `ht_sign` after a failed layer. -/
theorem fail_run (s : MachineState) (hpc : s.pc = mP 153) {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : RVal} {trial rej : Nat} {b3 : List Nat}
    {b2 : List (Nat × Nat)} (h : Env s seed msg t3 r0 trial rej b3 b2) (ht : trial < 2 ^ 26) (hj : rej ≤ 25) (gd : GoodDigest) {l : Nat} (hl : l < 4)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 l) (h24 : s.getReg .x24 = BitVec.ofNat 64 gd.pos.lf3.val) (h25 : s.getReg .x25 = BitVec.ofNat 64 gd.pos.lf2.val) :
    ∃ t k, k ≤ 42 ∧ Steps signImage s k k t ∧ Cont t seed msg t3 r0 trial rej (nb3 l gd b3) (nb2 l gd b2) := by
  have hp := Dig.pos_lt gd.pos
  have tr : ∀ (r : Result) (v : MachineState), regFilePreserved [.x5] r.st.regs = true → RegsPreserved [.x5] v (r.toState v) := fun r v h => SymState.regsPreserved h v _
  have s1 : Steps signImage s 1 1 (t159.res.toState s) := m_steps 153 1 t159 (by decide) s hpc trivial
  have p1 : (t159.res.toState s).pc = mP 154 := by
    change (if (s.getReg .x10).slt 0#64 then mP 192 else mP 154) = _
    rw [h10]; interval_cases l <;> rfl
  have r1 := tr t159.res s rfl
  have m1 : ∀ a, (t159.res.toState s).getMem a = s.getMem a := fun a => rfl
  generalize t159.res.toState s = u at *
  have s1' : Steps signImage u 2 2 (t160.res.toState u) := m_steps 154 2 t160 (by decide) u p1 trivial
  replace p1 : (t160.res.toState u).pc = mP 156 := by
    change (if u.getReg .x10 == 4#64 then mP 189 else mP 156) = _
    rw [r1 _ (by decide), h10]; interval_cases l <;> rfl
  replace r1 := r1.trans (tr t160.res u rfl) (c := [.x5]) (fun _ h => h) (fun _ h => h)
  replace m1 : ∀ a, (t160.res.toState u).getMem a = s.getMem a := fun a => m1 a
  replace s1 := s1.trans s1'
  clear s1'
  generalize t160.res.toState u = u at *
  have s2 : Steps signImage u 2 2 (t162.res.toState u) := m_steps 156 2 t162 (by decide) u p1 trivial
  have p2 : (t162.res.toState u).pc = if l = 3 then mP 158 else mP 168 := by
    change (if u.getReg .x10 != 3#64 then mP 168 else mP 158) = _
    rw [r1 _ (by decide), h10]; interval_cases l <;> rfl
  have r2 := r1.trans (tr t162.res u rfl) (c := [.x5]) (fun _ h => h) (fun _ h => h)
  have m2 : ∀ a, (t162.res.toState u).getMem a = s.getMem a := fun a => m1 a
  generalize t162.res.toState u = v at *
  have ev := h.frame (r2.mono (by decide)) fun a _ => m2 a
  by_cases h3 : l = 3
  · rw [if_pos h3] at p2
    obtain ⟨w, s3, p3, e3⟩ := set3_run v p2 ev (a := gd.pos.lf3.val) (by omega) ((r2 _ (by decide)).trans h24)
    obtain ⟨t, k, hk, s4, hC⟩ := inc_run w p3 e3 ht hj
    rw [nb3, nb2, if_pos h3, if_neg (by omega)]
    exact ⟨t, _, by omega, ((s1.trans s2).trans s3).trans s4, hC⟩
  rw [if_neg h3] at p2
  have s3 : Steps signImage v 2 2 (t174.res.toState v) := m_steps 168 2 t174 (by decide) v p2 trivial
  have p3 : (t174.res.toState v).pc = if l = 2 then mP 170 else mP 181 := by
    change (if v.getReg .x10 != 2#64 then mP 181 else mP 170) = _
    rw [r2 _ (by decide), h10]; interval_cases l <;> rfl
  have r3 := r2.trans (tr t174.res v rfl) (c := [.x5]) (fun _ h => h) (fun _ h => h)
  have m3 : ∀ a, (t174.res.toState v).getMem a = s.getMem a := fun a => m2 a
  generalize t174.res.toState v = w at *
  have ew := h.frame (r3.mono (by decide)) fun a _ => m3 a
  rw [nb3, if_neg h3, nb2]
  by_cases h2 : l = 2
  · rw [if_pos h2] at p3 ⊢
    obtain ⟨x, s4, p4, e4⟩ := set2_run w p3 ew (a := gd.pos.lf3.val) (b := gd.pos.lf2.val) (by omega) (by omega) ((r3 _ (by decide)).trans h24) ((r3 _ (by decide)).trans h25)
    obtain ⟨t, k, hk, s5, hC⟩ := inc_run x p4 e4 ht hj
    exact ⟨t, _, by omega, (((s1.trans s2).trans s3).trans s4).trans s5, hC⟩
  · rw [if_neg h2] at p3 ⊢
    obtain ⟨t, k, hk, s5, hC⟩ := inc_run w p3 ew ht hj
    exact ⟨t, _, by omega, ((s1.trans s2).trans s3).trans s5, hC⟩

/-- A failed tree search stops the signer. -/
theorem fail4_run (s : MachineState) (hpc : s.pc = mP 153) (h10 : s.getReg .x10 = 4#64) : ∃ t, Steps signImage s 3 3 t ∧ t.pc = mP 189 := by
  have p1 : (t159.res.toState s).pc = mP 154 := by
    change (if (s.getReg .x10).slt 0#64 then mP 192 else mP 154) = _
    rw [h10]; rfl
  refine ⟨_, (m_steps 153 1 t159 (by decide) s hpc trivial).trans (m_steps 154 2 t160 (by decide) _ p1 trivial), ?_⟩
  change (if s.getReg .x10 == 4#64 then mP 189 else mP 156) = _
  rw [h10]; rfl

end ShrincsGolfCandidate.S2769.Machine.SgTop
