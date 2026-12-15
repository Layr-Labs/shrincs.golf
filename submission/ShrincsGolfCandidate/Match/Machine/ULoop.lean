-- PiHiker, modified 2026-12-15. Reuse the queue parity and the left member on entry to the offer loop.
-- Based on @rayonx PR 942 and PiHiker PR 940, Layr-Labs/shrincs.golf (Apache-2.0).
-- PiHiker, modified 2026-12-15. Reuse the stride for both child addresses and prove each multiplication by 24.
-- Based on @abhay, Layr-Labs/shrincs.golf PR 925,
-- 649d9f9df4ce746c269b46f653a196a5ae3f8326 (Apache-2.0).
import ShrincsGolfCandidate.Match.Machine.SrLazyTree
import ShrincsGolfCandidate.Match.Machine.UOne
import ShrincsGolfCandidate.Match.Machine.SrChain

/-! # 2,762: the offers for a new entry of the root (`u1_offers`, `u_hit`): `U1Spec` -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine ShrincsGolfCandidate.S2769.Machine.Sr.Z

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-! ### Blocks -/

abbrev u1P (i : Nat) : Word := SG_PC_u1_offers + BitVec.ofNat 64 (4 * i)
abbrev u1C (i n : Nat) : List (BitVec 32) := (CODE_u1_offers.drop i).take n
abbrev uhP (i : Nat) : Word := SG_PC_u_hit + BitVec.ofNat 64 (4 * i)
abbrev uhC (i n : Nat) : List (BitVec 32) := (CODE_u_hit.drop i).take n

theorem u1_steps (i n : Nat) {r : Result} (h : symRun {} (u1C i n) (u1P i) 60 = some r) (hin : i + n ≤ CODE_u1_offers.length) (s : MachineState)
    (hpc : s.pc = u1P i) (ho : r.obligs s) : Steps signImage s r.steps r.cycles (r.toState s) := symRun_sound h (CodeAt.sub codeAt_SG_u1_offers i n hin) s hpc ho
theorem uh_steps (i n : Nat) {r : Result} (h : symRun {} (uhC i n) (uhP i) 60 = some r) (hin : i + n ≤ CODE_u_hit.length) (s : MachineState)
    (hpc : s.pc = uhP i) (ho : r.obligs s) : Steps signImage s r.steps r.cycles (r.toState s) := symRun_sound h (CodeAt.sub codeAt_SG_u_hit i n hin) s hpc ho

shrincs_block pA := symRun {} (u1C 0 10) (u1P 0) 60
shrincs_block pB := symRun {} (u1C 10 4) (u1P 10) 60
shrincs_block pC := symRun {} (u1C 14 1) (u1P 14) 60
shrincs_block pD := symRun {} (u1C 15 2) (u1P 15) 60
shrincs_block pE := symRun {} (u1C 17 2) (u1P 17) 60
shrincs_block pF := symRun {} (u1C 19 4) (u1P 19) 60
shrincs_block pG := symRun {} (u1C 23 2) (u1P 23) 60
shrincs_block pH := symRun {} (u1C 25 3) (u1P 25) 60
shrincs_block lA := symRun {} (u1C 28 6) (u1P 28) 60
shrincs_block lB := symRun {} (u1C 34 1) (u1P 34) 60
shrincs_block lC := symRun {} (u1C 35 1) (u1P 35) 60
shrincs_block eA := symRun {} (u1C 36 2) (u1P 36) 60
shrincs_block eB := symRun {} (u1C 38 5) (u1P 38) 60
shrincs_block hA := symRun {} (uhC 0 8) (uhP 0) 60
shrincs_block hB := symRun {} (uhC 8 3) (uhP 8) 60
shrincs_block hC := symRun {} (uhC 11 2) (uhP 11) 60
shrincs_block hD := symRun {} (uhC 13 1) (uhP 13) 60
shrincs_block hE := symRun {} (uhC 14 2) (uhP 14) 60
shrincs_block hQ := symRun {} (uhC 16 4) (uhP 16) 60
shrincs_block hG := symRun {} (uhC 20 1) (uhP 20) 60
/-! ### The loop -/

/-- The loop needs no more than this. `EB`: entries of the partners, `N` of them with the values `P`; `pt`: place for the partner, `v`: the fixed value. -/
structure LP (U : Up) (F pt EB N : Nat) (P : Nat → Node) (v : Node) (ps : List Nat) (n j : Nat) (s : MachineState) : Prop where
  fix : UFix U s
  oc : OC U pt s
  sp : s.getReg .x2 = BitVec.ofNat 64 F
  s9 : s.getReg .x25 + 24#64 = BitVec.ofNat 64 EB
  s0 : s.getReg .x8 = BitVec.ofNat 64 (hd1 ps)
  ch : Chain 32 s EB ps
  fx : Val s (fixA pt) v
  pt : ub s 136 = BitVec.ofNat 64 pt
  n : s.getReg .x26 = BitVec.ofNat 64 n
  j : ub s 120 = BitVec.ofNat 64 j
  vs : ∀ x < N, Val s (EB + 24 * x) (P x)

/-- Addresses. -/
structure GP (U : Up) (F pt EB N : Nat) : Prop where
  up : UpOK U
  pt : pt = UB + 16 ∨ pt = UB + 32
  F8 : F % 8 = 0
  F2 : F + 144 ≤ U.m
  F1 : MS_TAB_END + 48 ≤ F
  E8 : EB % 8 = 0
  E1 : 0x110000 ≤ EB
  E2 : EB + 24 * N ≤ MS_TAB_END
  N1 : N < 2 ^ 16

def luClob : List Reg := .x8 :: .x21 :: offClob

/-- `lhu` at byte 4 of an aligned dword: bits 32 to 47. -/
theorem lhu2 (w : Word) : (extractHalfword w 2).zeroExtend 64 = (w <<< 16) >>> 48 := by
  apply BitVec.eq_of_toNat_eq
  have := w.isLt
  simp [extractHalfword, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

theorem lA_run (s : MachineState) (hpc : s.pc = u1P 28) (EB x : Nat) (h9 : s.getReg .x25 + 24#64 = BitVec.ofNat 64 EB) (h0 : s.getReg .x8 = BitVec.ofNat 64 (x + 1))
    (h8 : EB % 8 = 0) (hE : EB + 24 * x + 24 ≤ 2 ^ 24) : ∃ t, Steps signImage s 6 6 t ∧ t.pc = SG_PC_u_offer ∧ t.getReg .x1 = u1P 34 ∧ t.getReg .x21 = BitVec.ofNat 64 (EB + 24 * x) ∧
      t.getReg .x8 = BitVec.ofNat 64 (fld 32 s EB x) ∧ RegsPreserved [.x1, .x7, .x8, .x21] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e : (s.getReg .x8 <<< 1 + s.getReg .x8) <<< 3 + s.getReg .x25 = BitVec.ofNat 64 (EB + 24 * x) := by
    rw [h0, t24, show 24 * (x + 1) = 24 * x + 24 by omega, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 24), show BitVec.ofNat 64 24 = 24#64 from rfl, h9, ← BitVec.ofNat_add, Nat.add_comm]
  have e16 : BitVec.ofNat 64 (EB + 24 * x) + 16#64 = BitVec.ofNat 64 (EB + 24 * x + 16) := (BitVec.ofNat_add ..).symm
  refine ⟨_, u1_steps 28 6 lA (by decide) s hpc ?_, by simp only [Result.toState_pc, lA.res, E.eval] <;> decide, by simp only [Result.toState_getReg, lA.res, RegFile.get, E.eval] <;> decide, e, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · have v2 : accessValid ((s.getReg .x8 <<< 1 + s.getReg .x8) <<< 3 + s.getReg .x25 + 20#64) 2 = true := by
      have hm : MEMORY_BYTES = 2 ^ 24 := rfl
      rw [e, show BitVec.ofNat 64 (EB + 24 * x) + 20#64 = BitVec.ofNat 64 (EB + 24 * x + 20) from (BitVec.ofNat_add ..).symm]
      exact accessValid_of_nat _ 2 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    have al : ((s.getReg .x8 <<< 1 + s.getReg .x8) <<< 3 + s.getReg .x25).toNat % 8 = 0 := by rw [e, bv_ofNat_toNat_of_lt (by omega)]; omega
    exact ⟨al, v2⟩
  · change (extractHalfword (s.getMem ((s.getReg .x8 <<< 1 + s.getReg .x8) <<< 3 + s.getReg .x25 + 16#64)) 2).zeroExtend 64 = _
    rw [lhu2, e, e16, fld32]; rfl

/-- The two tests after an offer. -/
theorem lB_run (s : MachineState) (hpc : s.pc = u1P 34) (n q : Nat) (hn : n < 2 ^ 64) (hq : q < 2 ^ 64) (h26 : s.getReg .x26 = BitVec.ofNat 64 n) (h8 : s.getReg .x8 = BitVec.ofNat 64 q) :
    ∃ t k, k ≤ 2 ∧ Steps signImage s k k t ∧ t.pc = (if n = 0 then ufP else if q = 0 then u1P 36 else u1P 28) ∧ (∀ r, t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a := by
  have sB : Steps signImage s 1 1 _ := u1_steps 34 1 lB (by decide) s hpc (by simp [Result.obligs, lB.res, Oblig.all])
  have pB : (lB.res.toState s).pc = if n = 0 then ufP else u1P 35 := by
    simp only [Result.toState_pc, lB.res, E.eval, CmpOp.eval, h26, beq_iff_eq]
    by_cases c : n = 0
    · rw [if_pos c, if_pos (by rw [c])] <;> decide
    · rw [if_neg c, if_neg (ofN_ne hn (by decide) c)] <;> decide
  have rB : ∀ r, (lB.res.toState s).getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have mB : ∀ a, (lB.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  generalize lB.res.toState s = u at *
  by_cases c : n = 0
  · exact ⟨u, 1, by decide, sB, by rw [pB, if_pos c, if_pos c], rB, mB⟩
  rw [if_neg c] at pB
  have sC : Steps signImage u 1 1 _ := u1_steps 35 1 lC (by decide) u pB (by simp [Result.obligs, lC.res, Oblig.all])
  refine ⟨_, 2, le_rfl, sB.trans sC, ?_, fun r => (SymState.regsPreserved (clob := []) rfl u _ r (by simp)).trans (rB r), fun a => (SymState.memEq_of_nil rfl u _ a).trans (mB a)⟩
  simp only [Result.toState_pc, lC.res, E.eval, CmpOp.eval, rB, h8, bne_iff_ne, if_neg c]
  by_cases d : q = 0
  · rw [if_pos d, if_neg (by rw [d]; exact fun h => h rfl)] <;> decide
  · rw [if_neg d, if_pos (ofN_ne hq (by decide) d)] <;> decide

/-- What one round does not touch. -/
theorem lp_out {U : Up} {F pt EB N : Nat} (g : GP U F pt EB N) {s t : MachineState} (hm : MemEqOutside (offR F pt) s t) (a : Nat)
    (ha : UB + 128 ≤ a ∧ a < F - 48 ∨ fixA pt ≤ a ∧ a < fixA pt + 16) : t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
  have hB : UB = 0x4900 := rfl
  have h1 := g.F2; have h2 := roLo; have h3 := g.up.m; have h4 := g.up.y; have h5 := g.F1; have h6 := tabE
  have hfa : fixA pt = UB + 16 ∧ pt = UB + 32 ∨ fixA pt = UB + 32 ∧ pt = UB + 16 := by
    rcases g.pt with h | h <;> rw [h]
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
  refine hm _ ?_
  rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega

theorem chain_hd {ps : List Nat} (h : ∀ x ∈ ps, x < 2 ^ 16) : hd1 ps ≤ 2 ^ 16 := by
  cases ps with
  | nil => simp [hd1]
  | cons x l => have := h x (by simp); simp only [hd1]; omega

variable {U : Up} {F pt EB N : Nat} {P : Nat → Node} {v : Node}

/-- After `lA_run` and one offer, the loop state for the rest. -/
theorem LP.next (g : GP U F pt EB N) {x : Nat} {ps : List Nat} {n j n' j' : Nat} {s t : MachineState} (h : LP U F pt EB N P v (x :: ps) n j s) (hx : ∀ y ∈ x :: ps, y < N)
    (hr : RegsPreserved luClob s t) (h8 : t.getReg .x8 = BitVec.ofNat 64 (fld 32 s EB x)) (hm : MemEqOutside (offR F pt) s t) (oc : OC U pt t) (hn : t.getReg .x26 = BitVec.ofNat 64 n')
    (hj : ub t 120 = BitVec.ofNat 64 j') : LP U F pt EB N P v ps n' j' t := by
  have hB : UB = 0x4900 := rfl
  have g1 := g.E1; have g2 := g.E2; have g3 := g.F1; have g4 := g.F2
  have o := lp_out g hm
  refine ⟨h.fix.frame g.up g.pt g.F1 g.F2 hm, oc, (hr _ (by decide)).trans h.sp, by rw [hr _ (by decide)]; exact h.s9, by rw [h8, h.ch.1],
    Chain.frameZ (n := N) (fun y hy => o _ (by omega)) ps (fun y hy => hx y (by simp [hy])) h.ch.2, ⟨(o _ (by omega)).trans h.fx.1, (o _ (by omega)).trans h.fx.2.1, h.fx.2.2⟩,
    (o (UB + 136) (by have := tabE; omega)).trans h.pt, hn, hj, fun y hy => ⟨(o _ (by omega)).trans (h.vs y hy).1, (o _ (by omega)).trans (h.vs y hy).2.1, (h.vs y hy).2.2⟩⟩

/-- End of the loop. -/
def LPost (U : Up) (F pt EB : Nat) (f : Nat → Nat × Nat) (ps : List Nat) (n j : Nat) (s t : MachineState) (r : Option ((Nat × Nat) × BitVec 256) ⊕ (Nat × Nat)) (κ m : Nat) : Prop :=
  RegsPreserved luClob s t ∧ MemEqOutside (offR F pt) s t ∧
  match r with
  | .inr (n', j') => t.pc = u1P 36 ∧ t.getReg .x26 = BitVec.ofNat 64 n' ∧ ub t 120 = BitVec.ofNat 64 j' ∧ 1 ≤ n' ∧ n' + m = n ∧ m = ps.length ∧ j' ≤ j ∧ κ ≤ 58 * m + 13800 * (j - j')
  | .inl none => t.pc = ufP ∧ m ≤ n ∧ κ ≤ 58 * m + 13800 * (j + 1)
  | .inl (some (p, a)) => t.pc = SG_PC_u_hit ∧ m ≤ n ∧ κ ≤ 58 * m + 13800 * (j + 1) ∧ (∃ x ∈ ps, p = f x ∧ t.getReg .x21 = BitVec.ofNat 64 (EB + 24 * x)) ∧
      ∃ ds, decodeHWotsTarget U.y U.cr a = some ds ∧ skipOK U.y ds = true ∧ WDigs t ds (htL U.y)

theorem LPost.next {f : Nat → Nat × Nat} {x : Nat} {ps : List Nat} {n j j1 : Nat} {s s1 t : MachineState} {r : Option ((Nat × Nat) × BitVec 256) ⊕ (Nat × Nat)} {κ κ1 m : Nat}
    (hr : RegsPreserved luClob s s1) (hm : MemEqOutside (offR F pt) s s1) (hj : j1 ≤ j) (hκ : κ1 ≤ 58 + 13800 * (j - j1)) (h : LPost U F pt EB f ps n j1 s1 t r κ m) :
    LPost U F pt EB f (x :: ps) (n + 1) j s t r (κ1 + κ) (1 + m) := by
  obtain ⟨a1, a2, a3⟩ := h
  refine ⟨hr.trans a1 (fun _ h => h) (fun _ h => h), fun y hy => (a2 y hy).trans (hm y hy), ?_⟩
  rcases r with (_ | ⟨p, a⟩) | ⟨n', j'⟩
  · obtain ⟨b1, b2, b3⟩ := a3; exact ⟨b1, by omega, by omega⟩
  · obtain ⟨b1, b2, b3, ⟨y, b4, b5⟩, b6⟩ := a3; exact ⟨b1, by omega, by omega, ⟨y, by simp [b4], b5⟩, b6⟩
  · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := a3; exact ⟨b1, b2, b3, b4, by omega, by simp; omega, by omega, by omega⟩

theorem bud {L j j1 κ : Nat} (h : j1 ≤ j) (hκ : κ ≤ 48 + 13800 * (j - j1)) : 2 + (58 * L + 13800 * (j1 + 1)) ≤ 58 * (L + 1) + 13800 * (j + 1) - 8 - κ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left] at hκ
  have e : 13800 * (j1 + d + 1) = 13800 * (j1 + 1) + 13800 * d := by ring
  rw [e]
  generalize 13800 * (j1 + 1) = x at *
  generalize 13800 * d = y at *
  omega

theorem loop_run (g : GP U F pt EB N) {c : Ctx} {k : Nat} {l r : PSt} {f : Nat → Nat × Nat} (hq : ∀ x < N, c.ask k 0 0 (l.at' (f x).1) (r.at' (f x).2) = msgQ U pt v (P x)) :
    ∀ (ps : List Nat) (n j : Nat) (s : MachineState), ps ≠ [] → s.pc = u1P 28 → LP U F pt EB N P v ps n j s → (∀ x ∈ ps, x < N) → 1 ≤ n → n < 2 ^ 32 → j < 2 ^ 32 →
      Amt signImage s (offP c (accU (skipOK U.y) U.y U.cr) k l r (ps.map f) n j) (58 * ps.length + 13800 * (j + 1)) (LPost U F pt EB f ps n j s)
  | [], _, _, _, h, _, _, _, _, _, _ => absurd rfl h
  | x :: ps, 0, _, _, _, _, _, _, h, _, _ => by omega
  | x :: ps, n + 1, j, s, _, hpc, h, hx, _, hn, hj => by
    have g1 := g.E1; have g2 := g.E2; have g3 := g.F1; have g4 := g.F2; have g5 := g.E8; have g6 := g.N1
    have hM := roLo; have hTE : MS_TAB_END ≤ 2 ^ 24 := by decide
    have x1 := hx x (by simp)
    obtain ⟨u, su, pu, u1, u21, u8, ru, mu⟩ := lA_run s hpc EB x h.s9 h.s0 (by omega) (by omega)
    have mu' : MemEqOutside (offR F pt) s u := fun a _ => mu a
    have oc := h.oc
    have k1 : ∀ r, r ∉ [Reg.x1, .x7, .x8, .x21] → u.getReg r = s.getReg r := ru
    have ocu : OC U pt u := ⟨(k1 _ (by decide)).trans oc.t0, (k1 _ (by decide)).trans oc.a0, (k1 _ (by decide)).trans oc.a1, (k1 _ (by decide)).trans oc.a2, (k1 _ (by decide)).trans oc.a3,
      (k1 _ (by decide)).trans oc.a4, (k1 _ (by decide)).trans oc.a5, (k1 _ (by decide)).trans oc.a6, (k1 _ (by decide)).trans oc.a7, (k1 _ (by decide)).trans oc.s1,
      (k1 _ (by decide)).trans oc.s7, (k1 _ (by decide)).trans oc.s11⟩
    have one := oneSpec_SG u U F pt (EB + 24 * x) n j v (P x) pu g.up (h.fix.frame g.up g.pt g.F1 g.F2 mu') ocu g.pt ((mu _).trans h.pt) ((k1 _ (by decide)).trans h.sp) g.F8 g.F1 g.F2
      (by rw [u1]; decide) u21 (by omega) (by omega) (by omega) ⟨(mu _).trans (h.vs x x1).1, (mu _).trans (h.vs x x1).2.1, (h.vs x x1).2.2⟩ ⟨(mu _).trans h.fx.1, (mu _).trans h.fx.2.1, h.fx.2.2⟩
      ((k1 _ (by decide)).trans h.n) (by omega) ((mu _).trans h.j) hj
    have hc1 : cW1 = 13800 := rfl
    simp only [List.map_cons, offP, hq x x1]
    have hfin : ∀ (t : MachineState) (a : BitVec 256) (κ j1 : Nat), RegsPreserved offClob u t → MemEqOutside (offR F pt) u t → j1 ≤ j → κ ≤ 48 + 13800 * (j - j1) →
        t.pc = u.getReg .x1 → OC U pt t → t.getReg .x26 = BitVec.ofNat 64 n → ub t 120 = BitVec.ofNat 64 j1 →
        Amt signImage t (if (n + 1 == 1) = true then pure (.inl none) else offP c (accU (skipOK U.y) U.y U.cr) k l r (ps.map f) (n + 1 - 1) j1)
          (58 * (ps.length + 1) + 13800 * (j + 1) - 8 - κ) fun t' r' κ' m' => LPost U F pt EB f (x :: ps) (n + 1) j s t' r' (8 + (κ + κ')) (1 + m') := fun t a κ j1 rt mt hj1 hκ pt' oct t26 tj => by
      have rst : RegsPreserved luClob s t := fun r hr => by rw [rt r (fun h => hr (by simp [luClob, h])), ru.mono (c₂ := luClob) (by decide) r hr]
      have mst : MemEqOutside (offR F pt) s t := fun y hy => (mt y hy).trans (mu y)
      have t8 : t.getReg .x8 = BitVec.ofNat 64 (hd1 ps) := by rw [rt _ (by decide), u8, h.ch.1]
      have hps : ∀ y ∈ ps, y < 2 ^ 16 := fun y hy => (hx y (by simp [hy])).trans g6
      obtain ⟨w, kw, hkw, sw, pw, rw', mw⟩ := lB_run t (pt'.trans u1) n (hd1 ps) (by omega) (lt_of_le_of_lt (chain_hd hps) (by decide)) t26 t8
      have rsw : RegsPreserved luClob s w := fun r hr => (rw' r).trans (rst r hr)
      have msw : MemEqOutside (offR F pt) s w := fun y hy => (mw y).trans (mst y hy)
      have hb : 2 + (58 * ps.length + 13800 * (j1 + 1)) ≤ 58 * (ps.length + 1) + 13800 * (j + 1) - 8 - κ := bud hj1 hκ
      refine Amt.mono (Q := fun t' r' κ' m' => LPost U F pt EB f (x :: ps) (n + 1) j s t' r' (8 + (κ + κ')) (1 + m'))
        (Amt.steps (k1 := 2) (K := 58 * ps.length + 13800 * (j1 + 1)) sw hkw hkw ?_) hb (fun _ _ _ _ _ h => h)
      by_cases n0 : n = 0
      · rw [if_pos n0] at pw
        rw [if_pos (by simp [n0])]
        exact Amt.pure ⟨rsw, msw, pw, by omega, by omega⟩
      rw [if_neg n0] at pw
      rw [if_neg (by simp [n0]), Nat.add_sub_cancel]
      have ocw : OC U pt w := ⟨(rw' _).trans oct.t0, (rw' _).trans oct.a0, (rw' _).trans oct.a1, (rw' _).trans oct.a2, (rw' _).trans oct.a3, (rw' _).trans oct.a4, (rw' _).trans oct.a5, (rw' _).trans oct.a6,
        (rw' _).trans oct.a7, (rw' _).trans oct.s1, (rw' _).trans oct.s7, (rw' _).trans oct.s11⟩
      by_cases e : ps = []
      · subst e
        rw [if_pos (by rfl)] at pw
        simp only [List.map_nil, offP]
        exact Amt.pure ⟨rsw, msw, pw, (rw' _).trans t26, (mw _).trans tj, by omega, by omega, by simp, hj1, by omega⟩
      · rw [if_neg (by cases ps with | nil => exact absurd rfl e | cons y l => simp [hd1])] at pw
        have hl := h.next g hx rsw (by rw [rw', rt _ (by decide), u8]) msw ocw ((rw' _).trans t26) ((mw _).trans tj)
        refine (loop_run g hq ps n j1 w e pw hl (fun y hy => hx y (by simp [hy])) (by omega) (by omega) (by omega)).mono le_rfl fun t' r' κ' m' _ h' => ?_
        have := LPost.next (x := x) (κ1 := 8 + κ + 2) rsw msw hj1 (by omega) h'
        rwa [show 8 + (κ + (2 + κ')) = 8 + κ + 2 + κ' by omega]
    refine (Amt.steps (k1 := 8) (K := 58 * (ps.length + 1) + 13800 * (j + 1) - 8) su (by decide) (by decide) (Amt.bind one (by omega) ?_)).mono (by simp only [List.length_cons]; omega) (fun _ _ _ _ _ h => h)
    rintro t a κ m hκ ⟨rfl, rt, mt, H⟩
    cases hd : decodeHWotsTarget U.y U.cr a with
    | none =>
      rw [hd] at H
      obtain ⟨a1, a2, a3⟩ := accU_none (ok := skipOK U.y) hd j
      rw [a1, a2, a3]
      exact hfin t a κ j rt mt le_rfl (by omega) H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2
    | some ds =>
      rw [hd] at H
      obtain ⟨a1, a2⟩ := accU_some (ok := skipOK U.y) hd j
      have rst : RegsPreserved luClob s t := fun r hr => by rw [rt r (fun h => hr (by simp [luClob, h])), ru.mono (c₂ := luClob) (by decide) r hr]
      have mst : MemEqOutside (offR F pt) s t := fun y hy => (mt y hy).trans (mu y)
      rw [a1]
      by_cases ok : skipOK U.y ds = true
      · simp only [if_pos ok] at H ⊢
        exact Amt.pure ⟨rst, mst, H.1, by omega, by omega, ⟨x, by simp, rfl, by rw [rt _ (by decide), u21]⟩, ds, hd, ok, H.2.1⟩
      · obtain ⟨a3, a4⟩ := a2 (by simpa using ok)
        rw [a3, a4, if_neg ok]
        simp only [if_neg ok] at H
        by_cases j0 : j = 0
        · rw [if_pos j0] at H
          rw [if_pos (by simp [j0])]
          exact Amt.pure ⟨rst, mst, H, by omega, by omega⟩
        · rw [if_neg j0] at H
          rw [show (j == 0) = false by simpa using j0, Bool.false_or]
          exact hfin t a κ (j - 1) rt mt (by omega) (by omega) H.1 H.2.1 H.2.2.1 H.2.2.2

/-! ### Start -/

/-- Place of the partner's value after `st` half-steps of the root. -/
abbrev ptU (st : Nat) : Nat := if st % 2 = 1 then UB + 32 else UB + 16

theorem pA_run (s : MachineState) (hpc : s.pc = u1P 0) (A e st : Nat) (h24 : s.getReg .x24 = BitVec.ofNat 64 A) (hA : A % 8 = 0 ∧ A + 32 ≤ 2 ^ 24)
    (he : s.getMem (BitVec.ofNat 64 (A + 16)) = BitVec.ofNat 64 e) (hs : s.getMem (BitVec.ofNat 64 (A + 8)) = BitVec.ofNat 64 st) :
    ∃ t k, k ≤ 14 ∧ Steps signImage s k k t ∧ t.pc = u1P 14 ∧ t.getReg .x27 = BitVec.ofNat 64 UB ∧ t.getReg .x5 = BitVec.ofNat 64 (st % 2) ∧ t.getReg .x7 = BitVec.ofNat 64 e ∧
      t.getReg .x10 = BitVec.ofNat 64 (if st % 2 = 1 then e else 2 ^ 64 - 1) ∧ t.getReg .x11 = BitVec.ofNat 64 (if st % 2 = 1 then 2 ^ 64 - 1 else e) ∧
      t.getReg .x30 = BitVec.ofNat 64 (fixA (ptU st)) ∧ t.getReg .x31 = BitVec.ofNat 64 (ptU st) ∧ RegsPreserved [.x5, .x7, .x10, .x11, .x27, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e8 : s.getReg .x24 + 8#64 = BitVec.ofNat 64 (A + 8) := by rw [h24]; exact (BitVec.ofNat_add ..).symm
  have e16 : s.getReg .x24 + 16#64 = BitVec.ofNat 64 (A + 16) := by rw [h24]; exact (BitVec.ofNat_add ..).symm
  have sA : Steps signImage s 10 10 _ := u1_steps 0 10 pA (by decide) s hpc (by
    simp only [Result.obligs, pA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e8, e16, av (n := A + 8) (by omega) (by omega), av (n := A + 16) (by omega) (by omega), and_true])
  have a7 : (pA.res.toState s).getReg .x7 = BitVec.ofNat 64 e := by change s.getMem (s.getReg .x24 + 16#64) = _; rw [e16, he]
  have a10 : (pA.res.toState s).getReg .x10 = BitVec.ofNat 64 e := a7
  have a5 : (pA.res.toState s).getReg .x5 = BitVec.ofNat 64 (st % 2) := by change s.getMem (s.getReg .x24 + 8#64) &&& 1#64 = _; rw [e8, hs, and1]
  have aP : (pA.res.toState s).pc = if st % 2 = 1 then u1P 14 else u1P 10 := by
    have : (pA.res.toState s).pc = if ((pA.res.toState s).getReg .x5 != 0#64) = true then u1P 14 else u1P 10 := congrArg₂ (ite _) (by simp only [E.eval] <;> decide) (by simp only [E.eval] <;> decide)
    rw [this, a5]; exact if_congr (odd_ne st) rfl rfl
  have a27 : (pA.res.toState s).getReg .x27 = BitVec.ofNat 64 UB := by simp only [Result.toState_getReg, pA.res, RegFile.get, E.eval] <;> decide
  have a11 : (pA.res.toState s).getReg .x11 = BitVec.ofNat 64 (2 ^ 64 - 1) := by simp only [Result.toState_getReg, pA.res, RegFile.get, E.eval] <;> decide
  have a30 : (pA.res.toState s).getReg .x30 = BitVec.ofNat 64 (UB + 16) := by simp only [Result.toState_getReg, pA.res, RegFile.get, E.eval] <;> decide
  have a31 : (pA.res.toState s).getReg .x31 = BitVec.ofNat 64 (UB + 32) := by simp only [Result.toState_getReg, pA.res, RegFile.get, E.eval] <;> decide
  have aR : RegsPreserved [.x5, .x7, .x10, .x11, .x27, .x30, .x31] s (pA.res.toState s) := SymState.regsPreserved rfl s _
  have aM : ∀ a, (pA.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  generalize pA.res.toState s = u at *
  by_cases h : st % 2 = 1
  · simp only [ptU, if_pos h] at aP ⊢
    exact ⟨u, 10, by decide, sA, aP, a27, a5, a7, a10, a11, a30, a31, aR, aM⟩
  · simp only [ptU, if_neg h] at aP ⊢
    have sB : Steps signImage u 4 4 _ := u1_steps 10 4 pB (by decide) u aP (by simp [Result.obligs, pB.res, Oblig.all])
    have bR : RegsPreserved [.x10, .x11, .x30, .x31] u (pB.res.toState u) := SymState.regsPreserved rfl u _
    refine ⟨_, 14, le_rfl, sA.trans sB, by simp only [Result.toState_pc, pB.res, E.eval] <;> decide, (bR _ (by decide)).trans a27, (bR _ (by decide)).trans a5, (bR _ (by decide)).trans a7, ?_, ?_, ?_, ?_,
      fun r hr => by rw [bR.mono (c₂ := [.x5, .x7, .x10, .x11, .x27, .x30, .x31]) (by decide) r hr, aR r hr], fun a => (SymState.memEq_of_nil rfl u _ a).trans (aM a)⟩
    · simp only [Result.toState_getReg, pB.res, RegFile.get, E.eval] <;> decide
    · simp only [Result.toState_getReg, pB.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, a7]
    · simp only [Result.toState_getReg, pB.res, RegFile.get, E.eval, BinOp.eval, a27] <;> decide
    · simp only [Result.toState_getReg, pB.res, RegFile.get, E.eval, BinOp.eval, a27] <;> decide

/-- After `ms_kids`: base of the partners to s9, fixed entry to a0. -/
theorem pD_run (s : MachineState) (hpc : s.pc = u1P 15) (st : Nat) (h5 : s.getReg .x5 = BitVec.ofNat 64 (st % 2)) :
    ∃ t k, k ≤ 4 ∧ Steps signImage s k k t ∧ t.pc = u1P 19 ∧ t.getReg .x25 = (if st % 2 = 1 then s.getReg .x11 else s.getReg .x10) ∧
      t.getReg .x10 = (if st % 2 = 1 then s.getReg .x10 else s.getReg .x11) ∧ RegsPreserved [.x10, .x25] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have sD : Steps signImage s 2 2 _ := u1_steps 15 2 pD (by decide) s hpc (by simp [Result.obligs, pD.res, Oblig.all])
  have dP : (pD.res.toState s).pc = if st % 2 = 1 then u1P 19 else u1P 17 := by
    have : (pD.res.toState s).pc = if (s.getReg .x5 != 0#64) = true then u1P 19 else u1P 17 := congrArg₂ (ite _) (by simp only [E.eval] <;> decide) (by simp only [E.eval] <;> decide)
    rw [this, h5]; exact if_congr (odd_ne st) rfl rfl
  have d25 : (pD.res.toState s).getReg .x25 = s.getReg .x11 := by simp only [Result.toState_getReg, pD.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]
  have dR : RegsPreserved [.x25] s (pD.res.toState s) := SymState.regsPreserved rfl s _
  have dM : ∀ a, (pD.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  generalize pD.res.toState s = u at *
  by_cases h : st % 2 = 1
  · simp only [if_pos h] at dP ⊢
    exact ⟨u, 2, by decide, sD, dP, d25, dR _ (by decide), dR.mono (by decide), dM⟩
  · simp only [if_neg h] at dP ⊢
    have sE : Steps signImage u 2 2 _ := u1_steps 17 2 pE (by decide) u dP (by simp [Result.obligs, pE.res, Oblig.all])
    have eR : RegsPreserved [.x10, .x25] u (pE.res.toState u) := SymState.regsPreserved rfl u _
    refine ⟨_, 4, le_rfl, sD.trans sE, by simp only [Result.toState_pc, pE.res, E.eval] <;> decide, ?_, ?_,
      fun r hr => by rw [eR r hr, dR.mono (c₂ := [.x10, .x25]) (by decide) r hr], fun a => (SymState.memEq_of_nil rfl u _ a).trans (dM a)⟩
    · simp only [Result.toState_getReg, pE.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, dR .x10 (by decide)]
    · simp only [Result.toState_getReg, pE.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, dR .x11 (by decide)]

/-- The fixed value, the index and the place of the partner. -/
theorem pF_run (s : MachineState) (hpc : s.pc = u1P 19) (A q pt e : Nat) (hA : A % 8 = 0 ∧ A + 16 ≤ 2 ^ 24) (hq : q % 8 = 0 ∧ q + 16 ≤ 2 ^ 24)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 A) (h30 : s.getReg .x30 = BitVec.ofNat 64 q) (h31 : s.getReg .x31 = BitVec.ofNat 64 pt) (h7 : s.getReg .x7 = BitVec.ofNat 64 e)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) : ∃ t, Steps signImage s 6 6 t ∧ t.pc = u1P 25 ∧ RegsPreserved [.x5, .x6] s t ∧
    ∀ a, t.getMem a = if a = BitVec.ofNat 64 (UB + 136) then BitVec.ofNat 64 pt else if a = BitVec.ofNat 64 (UB + 128) then BitVec.ofNat 64 e else
      if a = BitVec.ofNat 64 (q + 8) then s.getMem (BitVec.ofNat 64 (A + 8)) else if a = BitVec.ofNat 64 q then s.getMem (BitVec.ofNat 64 A) else s.getMem a := by
  have e1 : s.getReg .x10 + 8#64 = BitVec.ofNat 64 (A + 8) := by rw [h10]; exact (BitVec.ofNat_add ..).symm
  have e2 : s.getReg .x30 + 8#64 = BitVec.ofNat 64 (q + 8) := by rw [h30]; exact (BitVec.ofNat_add ..).symm
  have e3 : s.getReg .x30 + 0#64 = BitVec.ofNat 64 q := by rw [h30, BitVec.add_zero]
  have e4 : s.getReg .x10 + 0#64 = BitVec.ofNat 64 A := by rw [h10, BitVec.add_zero]
  have sF : Steps signImage s 4 4 _ := u1_steps 19 4 pF (by decide) s hpc (by
    simp only [Result.obligs, pF.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e1, e2, e3, e4, av hA.1 (by omega), av hq.1 (by omega), av (n := A + 8) (by omega) (by omega),
      av (n := q + 8) (by omega) (by omega), and_true])
  have fP : (pF.res.toState s).pc = u1P 23 := by simp only [Result.toState_pc, pF.res, E.eval] <;> decide
  have fR : RegsPreserved [.x5, .x6] s (pF.res.toState s) := SymState.regsPreserved rfl s _
  have fM : ∀ a, (pF.res.toState s).getMem a = if a = BitVec.ofNat 64 (q + 8) then s.getMem (BitVec.ofNat 64 (A + 8)) else if a = BitVec.ofNat 64 q then s.getMem (BitVec.ofNat 64 A) else s.getMem a := fun a => by
    rw [← e1, ← e2, ← e3, ← h10]; rfl
  generalize pF.res.toState s = u at *
  have g27 := (fR .x27 (by decide)).trans h27
  refine ⟨_, sF.trans (u1_steps 23 2 pG (by decide) u fP ?_), by simp only [Result.toState_pc, pG.res, E.eval] <;> decide,
    fun r hr => (SymState.regsPreserved (clob := []) rfl u _ r (by simp)).trans (fR r hr), fun a => ?_⟩
  · simp only [Result.obligs, pG.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g27]; decide
  · rw [← fM a, ← ubA, ← ubA, ← g27, ← h31, ← h7, ← fR .x31 (by decide), ← fR .x7 (by decide)]; rfl

theorem pH_run (s : MachineState) (hpc : s.pc = u1P 25) (A : Nat) (h24 : s.getReg .x24 = BitVec.ofNat 64 A) (hA : A % 8 = 0 ∧ A + 32 ≤ 2 ^ 24) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) :
    ∃ t, Steps signImage s 3 3 t ∧ t.pc = SG_PC_u_const ∧ t.getReg .x1 = u1P 28 ∧ t.getReg .x8 = s.getMem (BitVec.ofNat 64 (A + 24)) ∧ t.getReg .x26 = ub s 112 ∧
      RegsPreserved [.x1, .x8, .x26] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e1 : s.getReg .x24 + 24#64 = BitVec.ofNat 64 (A + 24) := by rw [h24]; exact (BitVec.ofNat_add ..).symm
  refine ⟨_, u1_steps 25 3 pH (by decide) s hpc ?_, by simp only [Result.toState_pc, pH.res, E.eval] <;> decide, by simp only [Result.toState_getReg, pH.res, RegFile.get, E.eval] <;> decide, ?_, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.obligs, pH.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e1, av (n := A + 24) (by omega) (by omega), h27, and_true, true_and]; decide
  · change s.getMem (s.getReg .x24 + 24#64) = _; rw [e1]
  · change s.getMem (s.getReg .x27 + 112#64) = _; rw [h27, ubA]

theorem pC_run (s : MachineState) (hpc : s.pc = u1P 14) : ∃ t, Steps signImage s 1 1 t ∧ t.pc = ad SG_PC_ms_search 366 ∧ t.getReg .x1 = u1P 15 ∧ RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, u1_steps 14 1 pC (by decide) s hpc (by simp [Result.obligs, pC.res, Oblig.all]), by simp only [Result.toState_pc, pC.res, E.eval] <;> decide,
    by simp only [Result.toState_getReg, pC.res, RegFile.get, E.eval] <;> decide, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

/-! ### The two ways out -/

/-- s1, s5 and s7 of `ms_search` again: `tb` at `F + 104`, row 0 of the table. -/
theorem eA_run (s : MachineState) (hpc : s.pc = u1P 36) (A F tb n : Nat) (h24 : s.getReg .x24 = BitVec.ofNat 64 A) (hA : A % 8 = 0 ∧ A + 32 ≤ 2 ^ 24) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB)
    (h26 : s.getReg .x26 = BitVec.ofNat 64 n) (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (hF : F % 8 = 0 ∧ F + 112 ≤ 2 ^ 24) (ht : tb % 8 = 0 ∧ tb + 24 ≤ 2 ^ 24)
    (hm : s.getMem (BitVec.ofNat 64 (F + 104)) = BitVec.ofNat 64 tb) (n1 : F + 104 ≠ UB + 112) (n2 : F + 104 ≠ A + 24) (n3 : tb + 8 ≠ UB + 112 ∧ tb + 16 ≠ UB + 112) (n4 : tb + 8 ≠ A + 24 ∧ tb + 16 ≠ A + 24) :
    ∃ t, Steps signImage s 7 7 t ∧ t.pc = ad SG_PC_ms_search 48 ∧ t.getReg .x8 = 1#64 ∧ t.getReg .x9 = BitVec.ofNat 64 tb ∧ t.getReg .x21 = s.getMem (BitVec.ofNat 64 (tb + 8)) ∧
      t.getReg .x23 = s.getMem (BitVec.ofNat 64 (tb + 16)) ∧ RegsPreserved [.x8, .x9, .x21, .x23] s t ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (A + 24) then 0#64 else if a = BitVec.ofNat 64 (UB + 112) then BitVec.ofNat 64 n else s.getMem a := by
  have hB : UB = 0x4900 := rfl
  have e1 : s.getReg .x24 + 24#64 = BitVec.ofNat 64 (A + 24) := by rw [h24]; exact (BitVec.ofNat_add ..).symm
  have sA : Steps signImage s 2 2 _ := u1_steps 36 2 eA (by decide) s hpc (by
    simp only [Result.obligs, eA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e1, av (n := A + 24) (by omega) (by omega), h27, and_true, true_and]; decide)
  have aP : (eA.res.toState s).pc = u1P 38 := by simp only [Result.toState_pc, eA.res, E.eval] <;> decide
  have aR : ∀ r, (eA.res.toState s).getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have aM : ∀ a, (eA.res.toState s).getMem a = if a = BitVec.ofNat 64 (A + 24) then 0#64 else if a = BitVec.ofNat 64 (UB + 112) then BitVec.ofNat 64 n else s.getMem a := fun a => by
    rw [← e1, ← ubA, ← h27, ← h26]; rfl
  generalize eA.res.toState s = u at *
  have k : ∀ x, x < 2 ^ 64 → x ≠ A + 24 → x ≠ UB + 112 → u.getMem (BitVec.ofNat 64 x) = s.getMem (BitVec.ofNat 64 x) := fun x h0 h1 h2 => by
    rw [aM, if_neg (ofN_ne h0 (by omega) h1), if_neg (ofN_ne h0 (by omega) h2)]
  have f1 : u.getMem (u.getReg .x2 + 104#64) = BitVec.ofNat 64 tb := by
    rw [aR, h2, show BitVec.ofNat 64 F + 104#64 = BitVec.ofNat 64 (F + 104) from (BitVec.ofNat_add ..).symm, k _ (by omega) n2 n1, hm]
  have f0 : accessValid (u.getReg .x2 + 104#64) 8 = true := by
    rw [aR, h2, show BitVec.ofNat 64 F + 104#64 = BitVec.ofNat 64 (F + 104) from (BitVec.ofNat_add ..).symm]; exact av (by omega) (by omega)
  have t1 : BitVec.ofNat 64 tb + 8#64 = BitVec.ofNat 64 (tb + 8) := (BitVec.ofNat_add ..).symm
  have t2 : BitVec.ofNat 64 tb + 16#64 = BitVec.ofNat 64 (tb + 16) := (BitVec.ofNat_add ..).symm
  refine ⟨_, sA.trans (u1_steps 38 5 eB (by decide) u aP ?_), by simp only [Result.toState_pc, eB.res, E.eval] <;> decide, rfl, f1, ?_, ?_,
    fun r hr => (SymState.regsPreserved (clob := [.x8, .x9, .x21, .x23]) rfl u _ r hr).trans (aR r), fun a => (SymState.memEq_of_nil rfl u _ a).trans (aM a)⟩
  · simp only [Result.obligs, eB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, f0, f1, t1, t2, av (n := tb + 8) (by omega) (by omega), av (n := tb + 16) (by omega) (by omega), and_true]
  · change u.getMem (u.getMem (u.getReg .x2 + 104#64) + 8#64) = _; rw [f1, t1, k _ (by omega) n4.1 n3.1]
  · change u.getMem (u.getMem (u.getReg .x2 + 104#64) + 16#64) = _; rw [f1, t2, k _ (by omega) n4.2 n3.2]

theorem quot24 (x : Nat) (hx : x < 2 ^ 32) : rv64_divu (BitVec.ofNat 64 (24 * (x + 1))) 24#64 + 18446744073709551615#64 = BitVec.ofNat 64 x := by
  have : rv64_divu (BitVec.ofNat 64 (24 * (x + 1))) 24#64 = BitVec.ofNat 64 (x + 1) := by
    unfold rv64_divu
    rw [if_neg (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, bv_ofNat_toNat_of_lt (by omega : 24 * (x + 1) < 2 ^ 64), bv_ofNat_toNat_of_lt (by omega : x + 1 < 2 ^ 64)]
    exact Nat.mul_div_cancel_left (x + 1) (show 0 < 24 by decide)
  rw [this, ofN_dec]

/-- `u_hit` up to the stores: t1 = left entry, t0 = right entry. -/
theorem hA_run (s : MachineState) (hpc : s.pc = SG_PC_u_hit) (EB x e st : Nat) (hx : x < 2 ^ 32) (h25 : s.getReg .x25 + 24#64 = BitVec.ofNat 64 EB) (h21 : s.getReg .x21 = BitVec.ofNat 64 (EB + 24 * x))
    (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (he : ub s 128 = BitVec.ofNat 64 e) (hp : ub s 136 = BitVec.ofNat 64 (ptU st)) :
    ∃ t k c, k ≤ 11 ∧ c ≤ 70 ∧ Steps signImage s k c t ∧ t.pc = uhP 11 ∧ t.getReg .x6 = BitVec.ofNat 64 (prU st e x).1 ∧ t.getReg .x5 = BitVec.ofNat 64 (prU st e x).2 ∧
      RegsPreserved [.x5, .x6, .x7, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have d : s.getReg .x21 - s.getReg .x25 = BitVec.ofNat 64 (24 * (x + 1)) := by
    rw [h21, BitVec.ofNat_add, ← h25, show 24 * (x + 1) = 24 * x + 24 by omega, BitVec.ofNat_add]; bv_omega
  have m1 : s.getMem (s.getReg .x27 + 128#64) = BitVec.ofNat 64 e := by rw [h27, ubA]; exact he
  have m2 : s.getMem (s.getReg .x27 + 136#64) = BitVec.ofNat 64 (ptU st) := by rw [h27, ubA]; exact hp
  have sA := uh_steps 0 8 hA (by decide) s (hpc.trans (by decide)) (by simp only [Result.obligs, hA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h27]; decide)
  have hc : hA.res.steps = 8 ∧ hA.res.cycles ≤ 67 := by decide
  have a5 : (hA.res.toState s).getReg .x5 = BitVec.ofNat 64 x := by
    change rv64_divu (s.getReg .x21 - s.getReg .x25) 24#64 + 18446744073709551615#64 = _; rw [d, quot24 x hx]
  have a6 : (hA.res.toState s).getReg .x6 = BitVec.ofNat 64 e := m1
  have aP : (hA.res.toState s).pc = if st % 2 = 1 then uhP 11 else uhP 8 := by
    have : (hA.res.toState s).pc = if (s.getMem (s.getReg .x27 + 136#64) == s.getReg .x27 + 32#64) = true then uhP 11 else uhP 8 := congrArg₂ (ite _) (by simp only [E.eval] <;> decide) (by simp only [E.eval] <;> decide)
    rw [this, m2, h27, ubA]
    by_cases h : st % 2 = 1
    · simp only [ptU, if_pos h]; rfl
    · simp only [ptU, if_neg h]; rfl
  have aR : RegsPreserved [.x5, .x6, .x7, .x28] s (hA.res.toState s) := SymState.regsPreserved rfl s _
  have aM : ∀ a, (hA.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  generalize hA.res.toState s = u at *
  by_cases h : st % 2 = 1
  · simp only [prU, if_pos h] at aP ⊢
    exact ⟨u, _, _, by omega, by omega, sA, aP, a6, a5, aR, aM⟩
  · simp only [prU, if_neg h] at aP ⊢
    have sB : Steps signImage u 3 3 _ := uh_steps 8 3 hB (by decide) u aP (by simp [Result.obligs, hB.res, Oblig.all])
    refine ⟨_, _, _, by omega, by omega, sA.trans sB, by simp only [Result.toState_pc, hB.res, E.eval] <;> decide, ?_, ?_,
      fun r hr => (SymState.regsPreserved (clob := [.x5, .x6, .x7, .x28]) rfl u _ r hr).trans (aR r hr), fun a => (SymState.memEq_of_nil rfl u _ a).trans (aM a)⟩
    · simp only [Result.toState_getReg, hB.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, a5]
    · simp only [Result.toState_getReg, hB.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, a6]

/-- `u_hit` from the stores to its last jump. -/
theorem hC_run (s : MachineState) (hpc : s.pc = uhP 11) (H F tb : Nat) (h19 : s.getReg .x19 = BitVec.ofNat 64 H) (hH : H % 8 = 0 ∧ UB + 152 ≤ H) (hH2 : H + 128 ≤ F) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (hF8 : F % 8 = 0) (ht : tb % 8 = 0 ∧ tb + 24 ≤ 2 ^ 24) (hFt : F + 144 ≤ tb) (hw : ub s 144 = 0#64)
    (hm : s.getMem (BitVec.ofNat 64 (F + 104)) = BitVec.ofNat 64 tb) :
    ∃ t, Steps signImage s 9 9 t ∧ t.pc = uhP 20 ∧ t.getReg .x9 = BitVec.ofNat 64 tb ∧ t.getReg .x21 = s.getMem (BitVec.ofNat 64 (tb + 8)) ∧
      t.getReg .x23 = s.getMem (BitVec.ofNat 64 (tb + 16)) ∧ RegsPreserved [.x5, .x6, .x9, .x21, .x23] s t ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (UB + 144) then 1#64 else if a = BitVec.ofNat 64 (H + 120) then s.getReg .x5 else if a = BitVec.ofNat 64 (H + 88) then s.getReg .x6 else s.getMem a := by
  have hB' : UB = 0x4900 := rfl
  have e1 : s.getReg .x19 + 88#64 = BitVec.ofNat 64 (H + 88) := by rw [h19]; exact (BitVec.ofNat_add ..).symm
  have e2 : s.getReg .x19 + 120#64 = BitVec.ofNat 64 (H + 120) := by rw [h19]; exact (BitVec.ofNat_add ..).symm
  have sC : Steps signImage s 2 2 _ := uh_steps 11 2 hC (by decide) s hpc (by
    simp only [Result.obligs, hC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e1, e2, av (n := H + 88) (by omega) (by omega), av (n := H + 120) (by omega) (by omega), and_true])
  have cP : (hC.res.toState s).pc = uhP 13 := by simp only [Result.toState_pc, hC.res, E.eval] <;> decide
  have cR : ∀ r, (hC.res.toState s).getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have cM : ∀ a, (hC.res.toState s).getMem a = if a = BitVec.ofNat 64 (H + 120) then s.getReg .x5 else if a = BitVec.ofNat 64 (H + 88) then s.getReg .x6 else s.getMem a := fun a => by
    rw [← e1, ← e2]; rfl
  generalize hC.res.toState s = u at *
  have u27 := (cR .x27).trans h27
  have sD : Steps signImage u 1 1 _ := uh_steps 13 1 hD (by decide) u cP (by simp only [Result.obligs, hD.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u27]; decide)
  have dP : (hD.res.toState u).pc = uhP 14 := by simp only [Result.toState_pc, hD.res, E.eval] <;> decide
  have dR : RegsPreserved [.x5] u (hD.res.toState u) := SymState.regsPreserved rfl u _
  have dM : ∀ a, (hD.res.toState u).getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  have d5 : (hD.res.toState u).getReg .x5 = 0#64 := by
    change u.getMem (u.getReg .x27 + 144#64) = _
    rw [u27, ubA, cM, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_neg (ofN_ne (by omega) (by omega) (by omega))]; exact hw
  generalize hD.res.toState u = v at *
  have v27 := (dR .x27 (by decide)).trans u27
  have sE : Steps signImage v 2 2 _ := uh_steps 14 2 hE (by decide) v dP (by simp only [Result.obligs, hE.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, v27]; decide)
  have eP : (hE.res.toState v).pc = uhP 16 := by simp only [Result.toState_pc, hE.res, E.eval] <;> decide
  have eR : RegsPreserved [.x6] v (hE.res.toState v) := SymState.regsPreserved rfl v _
  have eM : ∀ a, (hE.res.toState v).getMem a = if a = BitVec.ofNat 64 (UB + 144) then 1#64 else v.getMem a := fun a => by rw [← ubA, ← v27]; rfl
  generalize hE.res.toState v = w at *
  have k : ∀ x, x < 2 ^ 64 → F ≤ x → w.getMem (BitVec.ofNat 64 x) = s.getMem (BitVec.ofNat 64 x) := fun x h0 h1 => by
    rw [eM, if_neg (ofN_ne h0 (by omega) (by omega)), dM, cM, if_neg (ofN_ne h0 (by omega) (by omega)), if_neg (ofN_ne h0 (by omega) (by omega))]
  have w2 : w.getReg .x2 + 104#64 = BitVec.ofNat 64 (F + 104) := by rw [eR _ (by decide), dR _ (by decide), cR, h2]; exact (BitVec.ofNat_add ..).symm
  have f1 : w.getMem (w.getReg .x2 + 104#64) = BitVec.ofNat 64 tb := by rw [w2, k _ (by omega) (by omega), hm]
  have f0 : accessValid (w.getReg .x2 + 104#64) 8 = true := by rw [w2]; exact av (by omega) (by omega)
  have t1 : BitVec.ofNat 64 tb + 8#64 = BitVec.ofNat 64 (tb + 8) := (BitVec.ofNat_add ..).symm
  have t2 : BitVec.ofNat 64 tb + 16#64 = BitVec.ofNat 64 (tb + 16) := (BitVec.ofNat_add ..).symm
  refine ⟨_, ((sC.trans sD).trans sE).trans (uh_steps 16 4 hQ (by decide) w eP ?_), ?_, f1, ?_, ?_, fun r hr => ?_, fun a => ?_⟩
  · simp only [Result.obligs, hQ.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, f0, f1, t1, t2, av (n := tb + 8) (by omega) (by omega), av (n := tb + 16) (by omega) (by omega), and_true]
  · simp only [Result.toState_pc, hQ.res, E.eval, BinOp.eval, CmpOp.eval, eR .x5 (by decide), d5] <;> decide
  · change w.getMem (w.getMem (w.getReg .x2 + 104#64) + 8#64) = _; rw [f1, t1, k _ (by omega) (by omega)]
  · change w.getMem (w.getMem (w.getReg .x2 + 104#64) + 16#64) = _; rw [f1, t2, k _ (by omega) (by omega)]
  · refine (SymState.regsPreserved (clob := [.x9, .x21, .x23]) rfl w _ r (fun h => hr (by revert h; cases r <;> decide))).trans ?_
    rw [eR r (fun h => hr (by revert h; cases r <;> decide)), dR r (fun h => hr (by revert h; cases r <;> decide)), cR]
  · rw [← cM a, ← dM a, ← eM a]; exact SymState.memEq_of_nil rfl w _ a

/-- The last jump of `u_hit`. -/
theorem hG_run (s : MachineState) (hpc : s.pc = uhP 20) : ∃ t, Steps signImage s 1 1 t ∧ t.pc = ad SG_PC_ms_search 69 ∧ (∀ r, t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, uh_steps 20 1 hG (by decide) s hpc (by simp [Result.obligs, hG.res, Oblig.all]), by simp only [Result.toState_pc, hG.res, E.eval] <;> decide,
    fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp), SymState.memEq_of_nil rfl s _⟩

/-! ### All together -/

/-- Memory of the offers without the two indices in the heap. -/
def u1R0 (F : Nat) : List (Nat × Nat) :=
  [(UB + 16, UB + 48), (UB + 64, UB + 96), (UB + 112, UB + 152), (0x1260, 0x1310), (Tab.sa 1 + 24, Tab.sa 1 + 32), (F - 48, F), (F + 136, F + 144)]

theorem u1R0_sub {T : Tab} {s t : MachineState} (h : MemEqOutside (u1R0 T.F) s t) : MemEqOutside (u1R T) s t := fun x hx => h x (by
  simp only [u1R0, u1R, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx ⊢; omega)

/-- No node has memory behind the tables. -/
theorem ownE {T : Tab} (h : TabOK T) {i a : Nat} (hi : i < 2 * T.tip0) (ho : Own T i a) : a < MS_TAB_END := (Own.rangeZ h hi ho).2

/-- Facts about the addresses of one call. -/
structure GU (T : Tab) (U : Up) : Prop where
  ok : TabOK T
  tu : TabU T
  up : UpOK U
  F : MS_TAB_END + 48 ≤ T.F
  F2 : T.F + 144 ≤ U.m
  tb : T.F + 144 ≤ T.tb
  hp : 0x5000 ≤ T.hp

theorem GU.nums {T : Tab} {U : Up} (g : GU T U) : T.F % 8 = 0 ∧ T.F + 144 ≤ U.m ∧ RODATA_LO + 512 ≤ 2 ^ 24 ∧ U.m + 128 ≤ 2 ^ 24 ∧ 0x200000 ≤ MS_TAB_END ∧ T.tb % 8 = 0 ∧ T.tb + 64 * (2 + T.extra) ≤ 2 ^ 24 ∧
    T.hp % 8 = 0 ∧ T.hp + 64 * T.tip0 ≤ 0x110000 ∧ 2 ≤ T.tip0 := by
  have h1 := g.up.m; have h2 := roLo; have h3 := g.F2; have h4 := tabE
  have h5 : T.tb + 64 * (2 + T.extra) ≤ 2 ^ 24 := g.ok.tb.2
  exact ⟨g.ok.F.1, by omega, by omega, by omega, h4, g.ok.tb.1, h5, g.ok.hp.1, g.ok.hp.2, g.ok.tip0.1⟩

/-- A word that the offers do not write. -/
theorem out1 {T : Tab} {U : Up} (g : GU T U) {s t : MachineState} (h : MemEqOutside (u1R T) s t) (a : Nat)
    (ha : UB + 96 ≤ a ∧ a < UB + 112 ∨ T.hp + 128 ≤ a ∧ a < Tab.sa 1 + 24 ∨ Tab.sa 1 + 32 ≤ a ∧ a < MS_TAB_END ∨ T.F ≤ a ∧ a < T.F + 136 ∨ T.F + 144 ≤ a ∧ a < 2 ^ 64) :
    t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
  have hB : UB = 0x4900 := rfl
  have h1 := g.nums; have h2 := g.F; have h3 := g.F2; have h4 := g.hp
  have hs : Tab.sa 1 = 0x110020 := rfl
  refine h _ ?_
  rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [u1R, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega

theorem GU.env {T : Tab} {U : Up} (g : GU T U) {s t : MachineState} (h : MemEqOutside (u1R T) s t) (e : Env T s) (hr : ∀ r ∈ [Reg.x2, .x18, .x19, .x20, .x22], t.getReg r = s.getReg r)
    (h21 : t.getReg .x21 = s.getMem (BitVec.ofNat 64 (T.tb + 8))) (h23 : t.getReg .x23 = s.getMem (BitVec.ofNat 64 (T.tb + 16))) : Env T t := by
  have h1 := g.nums; have h2 := g.F; have h3 := g.F2; have h4 := g.hp; have h5 := g.tb
  have hs : Tab.sa 1 = 0x110020 := rfl
  refine ⟨(hr _ (by decide)).trans e.sp, (hr _ (by decide)).trans e.s2, (hr _ (by decide)).trans e.s3, (hr _ (by decide)).trans e.s4, ?_, (hr _ (by decide)).trans e.s6, ?_, fun d hd k hk => ?_, ?_⟩
  · rw [h21, ← g.tu.r1]; exact e.tab 0 (by omega) 1 (by decide)
  · rw [h23, ← g.tu.r2]; exact e.tab 0 (by omega) 2 (by decide)
  · exact (out1 g h _ (by omega)).trans (e.tab d hd k hk)
  · apply e.inp.frame g.ok
    intro a lo up
    have := g.ok.stageSep
    have hB : UB = 0x4900 := rfl
    apply h
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [u1R, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    omega

theorem GU.own {T : Tab} {U : Up} (g : GU T U) {s t : MachineState} (h : MemEqOutside (u1R T) s t) (j a : Nat) (h2 : 2 ≤ j) (hj : j < 2 * T.tip0) (ho : Own T j a) :
    t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
  have hs : Tab.sa 1 = 0x110020 := rfl
  have h1 := ownE g.ok hj ho
  refine out1 g h a (.inr (.inr (.inl ⟨?_, h1⟩)))
  rcases ho with h | ⟨hN, h | h | h⟩
  · unfold Tab.sa at h ⊢; omega
  · have := (g.ok.eb j hN).2.2.1; omega
  · have := (g.ok.lb j hN).2.2.1; omega
  · have := (g.ok.ub j hN).2.2.1; omega

theorem GU.fix {T : Tab} {U : Up} (g : GU T U) {s t : MachineState} (h : MemEqOutside (u1R0 T.F) s t) (fx : UFix U s) : UFix U t := by
  have hB : UB = 0x4900 := rfl
  have h1 := g.nums; have h2 := g.F; have h3 := g.F2; have hy := g.up.y
  have hs : Tab.sa 1 = 0x110020 := rfl
  have k : ∀ n, (UB ≤ n ∧ n < UB + 16 ∨ UB + 48 ≤ n ∧ n < UB + 64 ∨ UB + 96 ≤ n ∧ n < UB + 112 ∨ 0x10000 ≤ n ∧ n < 0x110000 ∨ U.m ≤ n ∧ n < 2 ^ 64) →
      t.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n hn => h _ (by
    rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [u1R0, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
  refine ⟨(k _ (by omega)).trans fx.hd, (k _ (by omega)).trans fx.tree, (k _ (by omega)).trans fx.z6, (k _ (by omega)).trans fx.z7, (k _ (by omega)).trans fx.cr, (k _ (by omega)).trans fx.m, ?_, ?_⟩
  · intro i hi; rw [← fx.mt i hi, ← BitVec.ofNat_add]; exact k _ (by omega)
  · intro r hr x hx
    have h1 : dpA U.y ≤ 0x40000 ∧ 0x10000 ≤ dpA U.y := by unfold dpA; split <;> decide
    have h2 := (numU hy.2).2.2.2.2.2.2.2.2
    rw [← fx.dp r hr x hx]; exact k _ (by omega)

theorem ptU_cases (st : Nat) : st % 2 = 1 ∧ ptU st = UB + 32 ∧ fixA (ptU st) = UB + 16 ∨ st % 2 = 0 ∧ ptU st = UB + 16 ∧ fixA (ptU st) = UB + 32 := by
  rcases Nat.mod_two_eq_zero_or_one st with h | h
  · right; refine ⟨h, ?_, ?_⟩ <;> simp [ptU, h, fixA]
  · left; refine ⟨h, ?_, ?_⟩ <;> simp [ptU, h, fixA]

/-- `u1_offers` up to its loop. -/
theorem start_run (hb : SrAtSign signImage SG_PC_ms_search) {T : Tab} {U : Up} (g : GU T U) {β N0 n j : Nat} {tl tr : Tr} {h : HalfP} {s : MachineState} (hpc : s.pc = u1P 0)
    (e : Env T s) (hA : AtJ T s 1 0) (hH : HalfOK T β N0 tl tr 1 0 [] h s) (hu : UAt T U n j s) (x : Nat) (ps : List Nat)
    (hx : x < (if h.s % 2 = 1 then h.l else h.r).es.length) (w1 : s.getMem (BitVec.ofNat 64 (Tab.sa 1 + 16)) = BitVec.ofNat 64 x)
    (w2 : s.getMem (BitVec.ofNat 64 (Tab.sa 1 + 24)) = BitVec.ofNat 64 (hd1 ps)) (w3 : Chain 32 s (T.eb (2 + h.s % 2)) ps) (hps : ∀ y ∈ ps, y < (if h.s % 2 = 1 then h.r else h.l).es.length) :
    GP U T.F (ptU h.s) (T.eb (2 + h.s % 2)) (if h.s % 2 = 1 then h.r else h.l).es.length ∧
    ∃ t k c, k ≤ 59 ∧ c ≤ 59 ∧ Steps signImage s k c t ∧ t.pc = u1P 28 ∧ LP U T.F (ptU h.s) (T.eb (2 + h.s % 2)) (if h.s % 2 = 1 then h.r else h.l).es.length (if h.s % 2 = 1 then h.r else h.l).at'
      ((if h.s % 2 = 1 then h.l else h.r).at' x) ps n j t ∧ ub t 128 = BitVec.ofNat 64 x ∧ RegsPreserved (.x9 :: .x23 :: .x25 :: .x27 :: luClob) s t ∧ MemEqOutside (u1R0 T.F) s t ∧
      ∀ y, UB + 144 ≤ y → y < 2 ^ 64 → t.getMem (BitVec.ofNat 64 y) = s.getMem (BitVec.ofNat 64 y) := by
  have hB : UB = 0x4900 := rfl
  have hs : Tab.sa 1 = 0x110020 := rfl
  have h1 := g.nums; have h2 := g.F; have h3 := g.F2; have h4 := g.hp; have h5 := g.tb
  obtain ⟨n', ⟨⟨r8, r9⟩, r24, r25⟩, -⟩ := hA
  obtain ⟨-, l1, -, -, -, l6, l7⟩ := hH.lazy
  have nl := l6.nodeZ (by decide)
  have nr := l7.nodeZ (by decide)
  have N2 : T.Nd 2 := ⟨by omega, by omega⟩
  have N3 : T.Nd 3 := ⟨by omega, by omega⟩
  -- entries of a child lie in the tables
  have bd : ∀ i, T.Nd i → T.eb i % 8 = 0 ∧ 0x190000 ≤ T.eb i ∧ T.eb i + 24 * T.room i ≤ MS_TAB_END ∧ T.room i < 2 ^ 16 := fun i hi => by
    obtain ⟨-, b2, b3, -⟩ := g.ok.eb i hi
    obtain ⟨-, b5, b6⟩ := g.ok.cap i hi
    have := ownE (a := T.eb i + 24 * T.room i - 1) g.ok hi.2 (.inr ⟨hi, .inl ⟨by omega, by omega⟩⟩)
    exact ⟨b2, b3, by omega, b6⟩
  have b2 := bd 2 N2; have b3 := bd 3 N3
  have rl : h.l.es.length ≤ T.room 2 := nl.room
  have rr : h.r.es.length ≤ T.room 3 := nr.room
  have el : ∀ y < h.l.es.length, Val s (T.eb 2 + 24 * y) (h.l.at' y) := fun y hy => (nl.ents y hy).1
  have er : ∀ y < h.r.es.length, Val s (T.eb 3 + 24 * y) (h.r.at' y) := fun y hy => (nr.ents y hy).1
  -- one statement for both sides
  obtain ⟨EB, hEB⟩ : ∃ EB, EB = T.eb (2 + h.s % 2) := ⟨_, rfl⟩
  obtain ⟨EX, hEX⟩ : ∃ EX, EX = T.eb (3 - h.s % 2) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = if h.s % 2 = 1 then h.r else h.l := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = if h.s % 2 = 1 then h.l else h.r := ⟨_, rfl⟩
  rw [← hEB] at w3 ⊢
  rw [← hS] at hps ⊢
  rw [← hV] at hx ⊢
  have side : (EB % 8 = 0 ∧ 0x190000 ≤ EB ∧ EB + 24 * S.es.length ≤ MS_TAB_END ∧ S.es.length < 2 ^ 16) ∧ (EX % 8 = 0 ∧ 0x190000 ≤ EX ∧ EX + 24 * V.es.length ≤ MS_TAB_END) ∧
      (∀ y < S.es.length, Val s (EB + 24 * y) (S.at' y)) ∧ ∀ y < V.es.length, Val s (EX + 24 * y) (V.at' y) := by
    rcases Nat.mod_two_eq_zero_or_one h.s with h0 | h0
    · simp only [h0, Nat.zero_ne_one, if_false, Nat.add_zero, Nat.sub_zero] at hEB hEX hS hV
      subst hEB hEX hS hV
      exact ⟨by omega, by omega, el, er⟩
    · simp only [h0, if_true, Nat.reduceAdd, Nat.reduceSub] at hEB hEX hS hV
      subst hEB hEX hS hV
      exact ⟨by omega, by omega, er, el⟩
  obtain ⟨sb, sx, vb, vx⟩ := side
  have gp : GP U T.F (ptU h.s) EB S.es.length := ⟨g.up, by rcases ptU_cases h.s with h | h <;> omega, g.ok.F.1, by omega, h2, sb.1, by omega, sb.2.2.1, sb.2.2.2⟩
  refine ⟨gp, ?_⟩
  obtain ⟨a, ka, hka, sa, pa, a27, a5, a7, a10, a11, a30, a31, ra, ma⟩ := pA_run s hpc (Tab.sa 1) x h.s r24 (by omega) w1 l1
  obtain ⟨b, sb', pb, b1, rb, mb⟩ := pC_run a pa
  have rab : ∀ r, r ∉ [Reg.x1, .x5, .x7, .x10, .x11, .x27, .x30, .x31] → b.getReg r = s.getReg r := fun r hr => by
    rw [rb.mono (c₂ := [Reg.x1, .x5, .x7, .x10, .x11, .x27, .x30, .x31]) (by decide) r hr, ra.mono (c₂ := [Reg.x1, .x5, .x7, .x10, .x11, .x27, .x30, .x31]) (by decide) r hr]
  have mab : ∀ y, b.getMem y = s.getMem y := fun y => (mb y).trans (ma y)
  have eb' : Env T b := ⟨(rab _ (by decide)).trans e.sp, (rab _ (by decide)).trans e.s2, (rab _ (by decide)).trans e.s3, (rab _ (by decide)).trans e.s4, (rab _ (by decide)).trans e.s5,
    (rab _ (by decide)).trans e.s6, (rab _ (by decide)).trans e.s7, fun d hd k hk => (mab _).trans (e.tab d hd k hk), e.inp.frame g.ok (fun _ _ _ => mab _)⟩
  obtain ⟨d, ⟨kd, cd, hkd, hcd, sd⟩, d10, d11, pd, rd, md⟩ := shared_kids_spec hb.toSrShared g.ok b 1 _ _ pb eb' le_rfl (by omega) ⟨(rab _ (by decide)).trans r8, (rab _ (by decide)).trans r9⟩
    ((rb _ (by decide)).trans a10) ((rb _ (by decide)).trans a11)
  rw [b1, show u1P 15 &&& ~~~1#64 = u1P 15 by decide] at pd
  obtain ⟨f, kf, hkf, sf, pf, f25, f10, rf, mf⟩ := pD_run d pd h.s (by rw [rd _ (by decide), rb _ (by decide), a5])
  have f10' : f.getReg .x10 = BitVec.ofNat 64 (EX + 24 * x) := by
    rw [f10, d10, d11, hEX]
    rcases Nat.mod_two_eq_zero_or_one h.s with h0 | h0 <;> simp [h0]
  have f25' : f.getReg .x25 + 24#64 = BitVec.ofNat 64 EB := by
    have : f.getReg .x25 = BitVec.ofNat 64 (EB + 24 * (2 ^ 64 - 1)) := by
      rw [f25, d10, d11, hEB]
      rcases Nat.mod_two_eq_zero_or_one h.s with h0 | h0 <;> simp [h0]
    rw [this, BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 (24 * (2 ^ 64 - 1)) + 24#64 = 0#64 by decide, BitVec.add_zero]
  have rsf : ∀ r, r ∉ [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x25, .x27, .x28, .x29, .x30, .x31] → f.getReg r = s.getReg r := fun r hr => by
    rw [rf.mono (c₂ := [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x25, .x27, .x28, .x29, .x30, .x31]) (by decide) r hr,
      rd.mono (c₂ := [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x25, .x27, .x28, .x29, .x30, .x31]) (by decide) r hr]
    exact rab r (fun h => hr (by revert h; cases r <;> decide))
  have kaf : ∀ r ∈ [Reg.x7, .x27, .x30, .x31], f.getReg r = a.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> rw [rf _ (by decide), rd _ (by decide), rb _ (by decide)]
  have msf : ∀ y, f.getMem y = s.getMem y := fun y => by rw [mf, md, mab]
  have pc := ptU_cases h.s
  obtain ⟨p, hp⟩ : ∃ p, p = ptU h.s := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = fixA (ptU h.s) := ⟨_, rfl⟩
  obtain ⟨l, sl, pl, rl', ml⟩ := pF_run f pf (EX + 24 * x) q p x (by omega) (by omega) f10' (by rw [kaf _ (by decide), a30, hq]) (by rw [kaf _ (by decide), a31, hp]) (by rw [kaf _ (by decide), a7]) (by rw [kaf _ (by decide), a27])
  have l27 : l.getReg .x27 = BitVec.ofNat 64 UB := by rw [rl' _ (by decide), kaf _ (by decide), a27]
  have msl : MemEqOutside (u1R0 T.F) s l := fun y hy => by
    simp only [u1R0, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hy
    rw [ml, if_neg, if_neg, if_neg, if_neg, msf] <;> (rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hy; omega)
  have kl : ∀ y, y < 2 ^ 64 → (UB + 112 ≤ y ∧ y < UB + 128 ∨ UB + 144 ≤ y) → l.getMem (BitVec.ofNat 64 y) = s.getMem (BitVec.ofNat 64 y) := fun y y0 y1 => by
    rw [ml, if_neg (ofN_ne y0 (by omega) (by omega)), if_neg (ofN_ne y0 (by omega) (by omega)), if_neg (ofN_ne y0 (by omega) (by omega)), if_neg (ofN_ne y0 (by omega) (by omega)), msf]
  obtain ⟨o, so, po, o1, o8, o26, ro, mo⟩ := pH_run l pl (Tab.sa 1) (by rw [rl' _ (by decide), rsf _ (by decide)]; exact r24) (by omega) l27
  have mso : MemEqOutside (u1R0 T.F) s o := fun y hy => (mo y).trans (msl y hy)
  have l136 : ub l 136 = BitVec.ofNat 64 p := by rw [ub, ml, if_pos rfl]
  obtain ⟨t, st, pt, oc, rt, mt⟩ := const_run o po U p g.up ((ro _ (by decide)).trans l27) (g.fix mso hu.fix) ((mo _).trans l136)
  rw [o1, show u1P 28 &&& ~~~1#64 = u1P 28 by decide] at pt
  have mlt : ∀ y, t.getMem y = l.getMem y := fun y => (mt y).trans (mo y)
  have mst : MemEqOutside (u1R0 T.F) s t := fun y hy => (mlt y).trans (msl y hy)
  have kt := fun y y0 y1 => (mlt (BitVec.ofNat 64 y)).trans (kl y y0 y1)
  refine ⟨t, _, _, ?_, ?_, (((((sa.trans sb').trans sd).trans sf).trans sl).trans so).trans st, pt, ?_, ?_, ?_, mst, fun y y1 y0 => kt y y0 (.inr y1)⟩
  · omega
  · omega
  · rw [← hp]
    refine ⟨g.fix mst hu.fix, oc, ?_, ?_, ?_, ?_, ?_, (mlt _).trans l136, ?_, ?_, fun y hy => ?_⟩
    · rw [rt _ (by decide), ro _ (by decide), rl' _ (by decide), rsf _ (by decide), e.sp]
    · rw [rt _ (by decide), ro _ (by decide), rl' _ (by decide), f25']
    · rw [rt _ (by decide), o8, kl _ (by omega) (by omega), w2]
    · exact Chain.frameZ (n := S.es.length) (fun y hy => kt _ (by omega) (by omega)) ps hps w3
    · rw [hp, ← hq]
      refine ⟨?_, ?_, (vx x hx).2.2⟩
      · rw [mlt, ml, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_neg (ofN_ne (by omega) (by omega) (by omega)), if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl, msf]; exact (vx x hx).1
      · rw [mlt, ml, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl, msf]; exact (vx x hx).2.1
    · rw [rt _ (by decide), o26]; exact (kl _ (by omega) (by omega)).trans hu.n
    · exact (kt _ (by omega) (by omega)).trans hu.j
    · exact ⟨(kt _ (by omega) (by omega)).trans (vb y hy).1, (kt _ (by omega) (by omega)).trans (vb y hy).2.1, (vb y hy).2.2⟩
  · rw [ub, mlt, ml, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl]
  · intro r hr
    have h1 : r ∉ ucClob := fun h => hr (by revert h; cases r <;> decide)
    have h2 : r ∉ [Reg.x1, .x8, .x26] := fun h => hr (by revert h; cases r <;> decide)
    have h3 : r ∉ [Reg.x5, .x6] := fun h => hr (by revert h; cases r <;> decide)
    have h4 : r ∉ [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x25, .x27, .x28, .x29, .x30, .x31] := fun h => hr (by revert h; cases r <;> decide)
    rw [rt r h1, ro r h2, rl' r h3, rsf r h4]

/-- End of `u1_offers`. An accepted pair: at `acc`, with the own cycles `ex` for `u_hit`. -/
def U1Post (b fail acc : Word) (ex : Nat) (T : Tab) (U : Up) (β N n j : Nat) (tl tr : Tr) (h : HalfP) (s t : MachineState) (r : Option ((Nat × Nat) × BitVec 256) ⊕ (Nat × Nat)) (κ m : Nat) : Prop :=
  RegsPreserved allClob s t ∧ MemEqOutside (u1R T) s t ∧ t.getReg .x2 = BitVec.ofNat 64 T.F ∧ m ≤ n ∧
  match r with
  | .inr (n', j') => t.pc = ad b 48 ∧ Env T t ∧ AtJ T t 1 0 ∧ HalfOK T β N tl tr 1 0 [] { h with q := [] } t ∧ UAt T U n' j' t ∧ 1 ≤ n' ∧ n' + m = n ∧ m = h.q.length ∧ j' ≤ j ∧
      κ ≤ 66 + 58 * m + 13800 * (j - j')
  | .inl none => t.pc = fail ∧ κ ≤ 66 + 58 * m + 13800 * (j + 1)
  | .inl (some (p, a)) => t.pc = acc ∧ Env T t ∧ p ∈ h.q ∧ LazyAt T t (.join β N tl tr) 1 0 (.join [] h.l h.r h.s h.q) ∧ ub t 144 = 1#64 ∧
      t.getMem (BitVec.ofNat 64 (T.F + 104)) = BitVec.ofNat 64 T.tb ∧ t.getReg .x9 = BitVec.ofNat 64 T.tb ∧
      t.getMem (BitVec.ofNat 64 (T.hp + 88)) = BitVec.ofNat 64 p.1 ∧ t.getMem (BitVec.ofNat 64 (T.hp + 120)) = BitVec.ofNat 64 p.2 ∧
      (∃ ds, decodeHWotsTarget U.y U.cr a = some ds ∧ skipOK U.y ds = true ∧ WDigs t ds (htL U.y)) ∧ κ ≤ ex + 58 * m + 13800 * (j + 1)

theorem bud1 {L q j : Nat} (h : q = L) : 59 + (58 * L + 13800 * (j + 1) + 80) ≤ 150 + 58 * q + 13800 * (j + 1) := by
  generalize 13800 * (j + 1) = x; omega
/-- The 100 cycles between `cWd` and 13,800 pay for `u_hit`. -/
theorem bud2 (j : Nat) : 13800 * (j + 1) + 100 ≤ cWd * (j + 1) := by
  have : cWd * (j + 1) = 13800 * (j + 1) + 100 * (j + 1) := by rw [← Nat.add_mul]
  rw [this]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos j)) _

theorem lu_all : ∀ r, r ∉ allClob → r ∉ (.x9 :: .x23 :: .x25 :: .x27 :: luClob : List Reg) := by intro r; cases r <;> decide

/-- **All partners of a new entry**, with an accepted pair up to the last jump of `u_hit`. -/
theorem u1_run (hb : SrAtSign signImage SG_PC_ms_search) {T : Tab} {U : Up} (g : GU T U) {c : Ctx} {β N k n j : Nat} {tl tr : Tr} {h : HalfP} {s : MachineState} (hpc : s.pc = SG_PC_u1_offers)
    (hF : TopE.Sits T (.join β N tl tr) 1) (hc : ∀ v w, c.ask k 0 0 v w = wireHWots U.y U.tree U.lf 0 v w) (e : Env T s) (hA : AtJ T s 1 0) (hH : HalfOK T β N tl tr 1 0 [] h s) (hq : h.q ≠ [])
    (hu : UAt T U n j s) (hn : 1 ≤ n) (hn' : n < 2 ^ 32) (hj : j < 2 ^ 32) :
    Amt signImage s (offP c (accU (skipOK U.y) U.y U.cr) k h.l h.r h.q n j) (150 + 58 * h.q.length + 13800 * (j + 1))
      (U1Post SG_PC_ms_search ufP (uhP 20) 139 T U β N n j tl tr h s) := by
  have hB : UB = 0x4900 := rfl
  have hs : Tab.sa 1 = 0x110020 := rfl
  have h1 := g.nums; have h2 := g.F; have h3 := g.F2; have h4 := g.hp; have h5 := g.tb
  obtain ⟨l0, l1, ⟨x, ps, w0, w1, w2, w3⟩, l4, l5, l6, l7⟩ := hH.lazy
  have w3 : Chain 32 s (T.eb (2 + h.s % 2)) ps := w3
  have w0' : h.q = ps.map (prU h.s x) := w0
  have ne : ps ≠ [] := fun h' => hq (by rw [w0', h']; rfl)
  have hbd : x < (if h.s % 2 = 1 then h.l else h.r).es.length ∧ ∀ y ∈ ps, y < (if h.s % 2 = 1 then h.r else h.l).es.length := by
    have q1 : ∀ y ∈ ps, (prU h.s x y).1 < h.l.es.length ∧ (prU h.s x y).2 < h.r.es.length := fun y hy => l5 _ (by rw [w0']; exact List.mem_map_of_mem hy)
    obtain ⟨y0, hy0⟩ := List.exists_mem_of_ne_nil ps ne
    by_cases o : h.s % 2 = 1
    · simp only [prU, if_pos o] at q1 ⊢; exact ⟨(q1 y0 hy0).1, fun y hy => (q1 y hy).2⟩
    · simp only [prU, if_neg o] at q1 ⊢; exact ⟨(q1 y0 hy0).2, fun y hy => (q1 y hy).1⟩
  obtain ⟨gp, u, ku, cu, hku, hcu, su, pu, lp, u128, ru, mu, ku'⟩ := start_run hb g (hpc.trans (by decide)) e hA hH hu x ps hbd.1 w1 w2 w3 hbd.2
  obtain ⟨n0, ⟨⟨-, r9⟩, r24, -⟩, -⟩ := hA
  have pc := ptU_cases h.s
  have key := loop_run gp (c := c) (k := k) (l := h.l) (r := h.r) (f := prU h.s x) (fun y _ => (msgQ_ask hc h x y).symm) ps n j u ne pu lp hbd.2 hn hn' hj
  rw [← w0'] at key
  have len : h.q.length = ps.length := by rw [w0', List.length_map]
  rw [← bind_pure (offP c (accU (skipOK U.y) U.y U.cr) k h.l h.r h.q n j)]
  refine Amt.mono (Q := U1Post SG_PC_ms_search ufP (uhP 20) 139 T U β N n j tl tr h s) (Amt.steps (k1 := 59) (K := 58 * ps.length + 13800 * (j + 1) + 80) su hku hcu (Amt.bind key (Nat.le_add_right _ _) ?_)) (bud1 len)
    (fun _ _ _ _ _ h => h)
  rintro t r κ m hκ ⟨rt, mt, H⟩
  have mst : MemEqOutside (u1R0 T.F) s t := fun y hy => (mt y (by
    simp only [u1R0, offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hy ⊢; omega)).trans (mu y hy)
  have o2 := lp_out gp mt
  have rst : RegsPreserved (.x9 :: .x23 :: .x25 :: .x27 :: luClob) s t := fun r hr => by rw [rt r (fun h => hr (by simp [h])), ru r hr]
  have t2 : t.getReg .x2 = BitVec.ofNat 64 T.F := (rst _ (by decide)).trans e.sp
  have t27 : t.getReg .x27 = BitVec.ofNat 64 UB := (rt _ (by decide)).trans lp.oc.s11
  have kt : ∀ y, UB + 144 ≤ y → y < MS_TAB_END → t.getMem (BitVec.ofNat 64 y) = s.getMem (BitVec.ofNat 64 y) := fun y y1 y2 => (o2 y (by omega)).trans (ku' y y1 (by omega))
  have tw : ub t 144 = 0#64 := (kt _ (by omega) (by omega)).trans hu.w
  have tF : t.getMem (BitVec.ofNat 64 (T.F + 104)) = BitVec.ofNat 64 T.tb := (out1 g (u1R0_sub mst) _ (by omega)).trans hu.tb
  have tT : ∀ y, y < 64 * (2 + T.extra) → t.getMem (BitVec.ofNat 64 (T.tb + y)) = s.getMem (BitVec.ofNat 64 (T.tb + y)) := fun y hy => out1 g (u1R0_sub mst) _ (by omega)
  have row1 : T.row 1 = T.tb := by unfold Tab.row; rw [show Nat.log2 1 = 0 by decide]; rfl
  have sub : ∀ {v : MachineState}, MemEqOutside (u1R T) s v → LazyAt T v tl 2 (min ((h.s + 1) / 2) h.l.es.length) h.l ∧ LazyAt T v tr 3 (min (h.s / 2) h.r.es.length) h.r := fun {v} hv => by
    obtain ⟨-, -, -, -, -, f6, f7⟩ := hF
    exact ⟨LazyAt.frameLayout g.ok f6 (by decide) (fun i hi hi' a ha => g.own hv i a hi.geZ hi' ha) l6, LazyAt.frameLayout g.ok f7 (by decide) (fun i hi hi' a ha => g.own hv i a (by have := hi.geZ; omega) hi' ha) l7⟩
  rcases r with (_ | ⟨p, a⟩) | ⟨n', j'⟩
  · -- failed
    obtain ⟨pt, m1, m2⟩ := H
    exact Amt.pure ⟨fun r hr => rst r (lu_all r hr), u1R0_sub mst, t2, m1, pt, by omega⟩
  · -- accepted
    obtain ⟨pt, m1, m2, ⟨y, hy, rfl, t21⟩, ds, d1, d2, d3⟩ := H
    have hN := gp.N1
    have yb := hbd.2 y hy
    obtain ⟨v, kv, cv, hkv, hcv, sv, pv, v6, v5, rv, mv⟩ := hA_run t pt (T.eb (2 + h.s % 2)) y x h.s (by omega) (by rw [rt _ (by decide)]; exact lp.s9) t21 t27 ((o2 _ (by omega)).trans u128) ((o2 _ (by omega)).trans lp.pt)
    have v19 : v.getReg .x19 = BitVec.ofNat 64 T.hp := by rw [rv _ (by decide), rst _ (by decide), e.s3]
    obtain ⟨w, sw, pw, w9, w21, w23, rw', mw⟩ := hC_run v pv T.hp T.F T.tb v19 (by omega) (by omega) ((rv _ (by decide)).trans t27) ((rv _ (by decide)).trans t2) h1.1 (by omega) (by omega)
      ((mv _).trans tw) ((mv _).trans tF)
    rw [v5, v6] at mw
    have msw : MemEqOutside (u1R T) s w := fun z hz => by
      rw [mw, if_neg, if_neg, if_neg, mv, u1R0_sub mst z hz] <;>
        (simp only [u1R, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hz; rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hz; omega)
    have kw : ∀ z, z < 2 ^ 64 → z ≠ UB + 144 → z ≠ T.hp + 120 → z ≠ T.hp + 88 → w.getMem (BitVec.ofNat 64 z) = t.getMem (BitVec.ofNat 64 z) := fun z z0 z1 z2 z3 => by
      rw [mw, if_neg (ofN_ne z0 (by omega) z1), if_neg (ofN_ne z0 (by omega) z2), if_neg (ofN_ne z0 (by omega) z3), mv]
    have rsw : RegsPreserved (.x9 :: .x23 :: .x25 :: .x27 :: luClob) s w := fun r hr => by
      rw [rw' r (fun h => hr (by revert h; cases r <;> decide)), rv r (fun h => hr (by revert h; cases r <;> decide)), rst r hr]
    have ew : Env T w := g.env msw e (fun r hr => rsw r (by revert hr; cases r <;> decide)) (by rw [w21, mv, tT _ (by omega)]) (by rw [w23, mv, tT _ (by omega)])
    obtain ⟨s6, s7⟩ := sub msw
    have wL : LazyAt T w (.join β N tl tr) 1 0 (.join [] h.l h.r h.s h.q) := by
      refine ⟨fun h => absurd rfl h, ?_, ⟨x, ps, w0, ?_, ?_, ?_⟩, l4, l5, s6, s7⟩
      · rw [kw _ (by omega) (by omega) (by omega) (by omega), kt _ (by omega) (by omega)]; exact l1
      · rw [kw _ (by omega) (by omega) (by omega) (by omega), kt _ (by omega) (by omega)]; exact w1
      · rw [kw _ (by omega) (by omega) (by omega) (by omega), kt _ (by omega) (by omega)]; exact w2
      · have gE := gp.E2; have gE1 := gp.E1
        show Chain 32 w (T.eb (2 + h.s % 2)) ps
        exact Chain.frameZ (n := (if h.s % 2 = 1 then h.r else h.l).es.length) (fun z hz => by rw [kw _ (by omega) (by omega) (by omega) (by omega), kt _ (by omega) (by omega)]) ps hbd.2 w3
    refine (Amt.steps (k1 := 80) (K := 0) (sv.trans sw) (by omega) (by omega) (Amt.pure ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
    refine ⟨fun r hr => rsw r (lu_all r hr), msw, (rsw _ (by decide)).trans e.sp, m1, pw, ew, by rw [w0']; exact List.mem_map_of_mem hy, wL, by rw [ub, mw, if_pos rfl], ?_, w9, ?_, ?_, ⟨ds, d1, d2, fun i hi => ?_⟩, by omega⟩
    · rw [kw _ (by omega) (by omega) (by omega) (by omega), tF]
    · rw [mw, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl]
    · rw [mw, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl]
    · have hL := (numU g.up.y.2).2.1
      rw [← d3 i hi, show ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (0x1260 + 8 * i) from (BitVec.ofNat_add ..).symm]
      exact kw _ (by omega) (by omega) (by omega) (by omega)
  · -- go on
    obtain ⟨pt, t26, tj, m1, m2, m3, m4, m5⟩ := H
    obtain ⟨w, sw, pw, w8, w9, w21, w23, rw', mw⟩ := eA_run t pt (Tab.sa 1) T.F T.tb n' ((rst _ (by decide)).trans r24) (by omega) t27 t26 t2 (by omega) (by omega) tF (by omega) (by omega) (by omega) (by omega)
    have msw : MemEqOutside (u1R0 T.F) s w := fun z hz => by
      rw [mw, if_neg, if_neg, mst z hz] <;>
        (simp only [u1R0, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hz; rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hz; omega)
    have kw : ∀ z, z < 2 ^ 64 → z ≠ Tab.sa 1 + 24 → z ≠ UB + 112 → w.getMem (BitVec.ofNat 64 z) = t.getMem (BitVec.ofNat 64 z) := fun z z0 z1 z2 => by
      rw [mw, if_neg (ofN_ne z0 (by omega) z1), if_neg (ofN_ne z0 (by omega) z2)]
    have rsw : RegsPreserved (.x9 :: .x23 :: .x25 :: .x27 :: luClob) s w := fun r hr => by
      rw [rw' r (fun h => hr (by revert h; cases r <;> decide)), rst r hr]
    have ew : Env T w := g.env (u1R0_sub msw) e (fun r hr => rsw r (by revert hr; cases r <;> decide)) (by rw [w21, tT _ (by omega)]) (by rw [w23, tT _ (by omega)])
    obtain ⟨s6, s7⟩ := sub (u1R0_sub msw)
    refine (Amt.steps (k1 := 7) (K := 0) sw le_rfl le_rfl (Amt.pure ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
    refine ⟨fun r hr => rsw r (lu_all r hr), u1R0_sub msw, (rsw _ (by decide)).trans e.sp, by omega, pw, ew, ⟨(w.getReg .x25).toNat, ⟨⟨w8, by rw [w9, row1]⟩, (rsw _ (by decide)).trans r24, by simp⟩, fun h => absurd rfl h⟩,
      ⟨⟨fun h => absurd rfl h, ?_, ⟨x, [], rfl, ?_, by rw [mw, if_pos rfl]; rfl, trivial⟩, l4, fun _ h => absurd h List.not_mem_nil, s6, s7⟩, hH.ll, hH.lr, hH.el, hH.er⟩,
      ⟨g.fix msw hu.fix, by rw [ub, mw, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl], (kw _ (by omega) (by omega) (by omega)).trans tj, (kw _ (by omega) (by omega) (by omega)).trans tw,
        (kw _ (by omega) (by omega) (by omega)).trans tF⟩, m1, by omega, by omega, m4, by omega⟩
    · rw [kw _ (by omega) (by omega) (by omega), kt _ (by omega) (by omega)]; exact l1
    · rw [kw _ (by omega) (by omega) (by omega), kt _ (by omega) (by omega)]; exact w1

/-- **All partners of a new entry**, up to the twin check (word 69): the last jump of `u_hit` added. -/
theorem u1Spec_SG (hb : SrAtSign signImage SG_PC_ms_search) : U1Spec signImage SG_PC_ms_search SG_PC_u1_offers ufP := by
  intro s T U c β N k n j tl tr h hpc hT hT' hF hU h1 h2 h3 h4 hc e hA hH hq hu hn hn' hj
  have bj := bud2 j
  have key := u1_run hb (g := ⟨hT, hT', hU, h1, h2, h3, h4⟩) hpc hF hc e hA hH hq hu hn hn' hj
  rw [← bind_pure (offP c (accU (skipOK U.y) U.y U.cr) k h.l h.r h.q n j)]
  generalize hX : cWd * (j + 1) = X at bj ⊢
  generalize hY : 13800 * (j + 1) = Y at bj key
  refine Amt.bind key (by omega) ?_
  rintro t r κ m hκ ⟨a1, a2, a3, a4, H⟩
  rcases r with (_ | ⟨p, a⟩) | ⟨n', j'⟩
  · exact Amt.pure ⟨a1, a2, a3, a4, H.1, by have := H.2; rw [hY] at this; omega⟩
  · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, ⟨ds, d1, d2, d3⟩, b10⟩ := H
    rw [hY] at b10
    obtain ⟨w, sw, pw, rw', mw⟩ := hG_run t b1
    have ew : Env T w := ⟨(rw' _).trans b2.sp, (rw' _).trans b2.s2, (rw' _).trans b2.s3, (rw' _).trans b2.s4, (rw' _).trans b2.s5, (rw' _).trans b2.s6, (rw' _).trans b2.s7,
      fun d hd k hk => (mw _).trans (b2.tab d hd k hk), b2.inp.frame hT (fun _ _ _ => mw _)⟩
    refine (Amt.steps (k1 := 1) (K := 0) sw le_rfl le_rfl (Amt.pure ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
    exact ⟨fun r hr => (rw' r).trans (a1 r hr), fun x hx => (mw x).trans (a2 x hx), (rw' _).trans a3, a4, pw, ew, b3, LazyAt.frameLayout hT hF le_rfl (fun _ _ _ _ _ => mw _) b4, (mw _).trans b5, (mw _).trans b6,
      (rw' _).trans b7, (mw _).trans b8, (mw _).trans b9, ⟨ds, d1, d2, fun i hi => (mw _).trans (d3 i hi)⟩, by omega⟩
  · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := H
    exact Amt.pure ⟨a1, a2, a3, a4, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) _)⟩

theorem srAtU : SrAtSign signImage SG_PC_ms_search := TopE.srAt_sign

/-- `U1Spec` without hypotheses. -/
theorem u1Spec : U1Spec signImage SG_PC_ms_search SG_PC_u1_offers ufP := u1Spec_SG srAtU

/-! ### Cold VM (`ColdSteps`) lift of `u_hit` (`SG_PC_u_hit`) -/

section HybridCold

open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe

theorem uh_cold (i n : Nat) {r : Result} (h : symRun {} (uhC i n) (uhP i) 60 = some r)
    (hin : i + n ≤ CODE_u_hit.length) (s : MachineState) (hpc : s.pc = uhP i) (ho : r.obligsSafe s)
    (hcs : symRunConstSafe {} (uhC i n) (uhP i) 60 SymState.init = true := by decide)
    (hcold : coldRangeBool (uhP i) (uhC i n).length = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_cold_sound h (CodeAt.sub codeAt_SG_u_hit i n hin) s hpc ho hcs hcold

/-- Cold `u_hit` up to the stores (`SG_PC_u_hit` → `uhP 11`). -/
theorem hA_run_cold (s : MachineState) (hpc : s.pc = SG_PC_u_hit) (EB x e st : Nat) (hx : x < 2 ^ 32)
    (h25 : s.getReg .x25 + 24#64 = BitVec.ofNat 64 EB) (h21 : s.getReg .x21 = BitVec.ofNat 64 (EB + 24 * x))
    (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (he : ub s 128 = BitVec.ofNat 64 e) (hp : ub s 136 = BitVec.ofNat 64 (ptU st)) :
    ∃ t k c, k ≤ 11 ∧ c ≤ 70 ∧ ColdSteps s k c t ∧ t.pc = uhP 11 ∧
      t.getReg .x6 = BitVec.ofNat 64 (prU st e x).1 ∧ t.getReg .x5 = BitVec.ofNat 64 (prU st e x).2 ∧
      RegsPreserved [.x5, .x6, .x7, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have d : s.getReg .x21 - s.getReg .x25 = BitVec.ofNat 64 (24 * (x + 1)) := by
    rw [h21, BitVec.ofNat_add, ← h25, show 24 * (x + 1) = 24 * x + 24 by omega, BitVec.ofNat_add]; bv_omega
  have m1 : s.getMem (s.getReg .x27 + 128#64) = BitVec.ofNat 64 e := by rw [h27, ubA]; exact he
  have m2 : s.getMem (s.getReg .x27 + 136#64) = BitVec.ofNat 64 (ptU st) := by rw [h27, ubA]; exact hp
  have sA := uh_cold 0 8 hA (by decide) s (hpc.trans (by decide)) (by simp only [Result.obligsSafe, hA.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h27]; decide)
  have hc : hA.res.steps = 8 ∧ hA.res.cycles ≤ 67 := by decide
  have a5 : (hA.res.toState s).getReg .x5 = BitVec.ofNat 64 x := by
    change rv64_divu (s.getReg .x21 - s.getReg .x25) 24#64 + 18446744073709551615#64 = _; rw [d, quot24 x hx]
  have a6 : (hA.res.toState s).getReg .x6 = BitVec.ofNat 64 e := m1
  have aP : (hA.res.toState s).pc = if st % 2 = 1 then uhP 11 else uhP 8 := by
    have : (hA.res.toState s).pc = if (s.getMem (s.getReg .x27 + 136#64) == s.getReg .x27 + 32#64) = true then uhP 11 else uhP 8 := congrArg₂ (ite _) (by simp only [E.eval] <;> decide) (by simp only [E.eval] <;> decide)
    rw [this, m2, h27, ubA]
    by_cases h : st % 2 = 1
    · simp only [ptU, if_pos h]; rfl
    · simp only [ptU, if_neg h]; rfl
  have aR : RegsPreserved [.x5, .x6, .x7, .x28] s (hA.res.toState s) := SymState.regsPreserved rfl s _
  have aM : ∀ a, (hA.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  generalize hA.res.toState s = u at *
  by_cases h : st % 2 = 1
  · simp only [prU, if_pos h] at aP ⊢
    exact ⟨u, _, _, by omega, by omega, sA, aP, a6, a5, aR, aM⟩
  · simp only [prU, if_neg h] at aP ⊢
    have sB : ColdSteps u 3 3 _ := uh_cold 8 3 hB (by decide) u aP (by simp [Result.obligsSafe, hB.res, Oblig.allSafe])
    refine ⟨_, _, _, by omega, by omega, sA.trans sB, by simp only [Result.toState_pc, hB.res, E.eval] <;> decide, ?_, ?_,
      fun r hr => (SymState.regsPreserved (clob := [.x5, .x6, .x7, .x28]) rfl u _ r hr).trans (aR r hr), fun a => (SymState.memEq_of_nil rfl u _ a).trans (aM a)⟩
    · simp only [Result.toState_getReg, hB.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, a5]
    · simp only [Result.toState_getReg, hB.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, a6]

/-- Cold `u_hit` from the stores to its last jump (`uhP 11` → `uhP 20`). -/
theorem hC_run_cold (s : MachineState) (hpc : s.pc = uhP 11) (H F tb : Nat)
    (h19 : s.getReg .x19 = BitVec.ofNat 64 H) (hH : H % 8 = 0 ∧ UB + 152 ≤ H) (hH2 : H + 128 ≤ F)
    (hH_safe : H + 128 ≤ VM_LO) (hF_safe : F + 144 ≤ VM_LO ∨ VM_HI ≤ F) (ht_safe : tb + 24 ≤ VM_LO ∨ VM_HI ≤ tb)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (hF8 : F % 8 = 0)
    (ht : tb % 8 = 0 ∧ tb + 24 ≤ 2 ^ 24) (hFt : F + 144 ≤ tb) (hw : ub s 144 = 0#64)
    (hm : s.getMem (BitVec.ofNat 64 (F + 104)) = BitVec.ofNat 64 tb) :
    ∃ t, ColdSteps s 9 9 t ∧ t.pc = uhP 20 ∧ t.getReg .x9 = BitVec.ofNat 64 tb ∧ t.getReg .x21 = s.getMem (BitVec.ofNat 64 (tb + 8)) ∧
      t.getReg .x23 = s.getMem (BitVec.ofNat 64 (tb + 16)) ∧ RegsPreserved [.x5, .x6, .x9, .x21, .x23] s t ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (UB + 144) then 1#64 else if a = BitVec.ofNat 64 (H + 120) then s.getReg .x5 else if a = BitVec.ofNat 64 (H + 88) then s.getReg .x6 else s.getMem a := by
  have hB' : UB = 0x4900 := rfl
  have e1 : s.getReg .x19 + 88#64 = BitVec.ofNat 64 (H + 88) := by rw [h19]; exact (BitVec.ofNat_add ..).symm
  have e2 : s.getReg .x19 + 120#64 = BitVec.ofNat 64 (H + 120) := by rw [h19]; exact (BitVec.ofNat_add ..).symm
  have sC : ColdSteps s 2 2 _ := uh_cold 11 2 hC (by decide) s hpc (by
    simp only [Result.obligsSafe, hC.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, e1, e2,
      avSafe (n := H + 88) (by omega) (by omega) (Or.inl (by omega)),
      avSafe (n := H + 120) (by omega) (by omega) (Or.inl (by omega)), and_true])
  have cP : (hC.res.toState s).pc = uhP 13 := by simp only [Result.toState_pc, hC.res, E.eval] <;> decide
  have cR : ∀ r, (hC.res.toState s).getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have cM : ∀ a, (hC.res.toState s).getMem a = if a = BitVec.ofNat 64 (H + 120) then s.getReg .x5 else if a = BitVec.ofNat 64 (H + 88) then s.getReg .x6 else s.getMem a := fun a => by
    rw [← e1, ← e2]; rfl
  generalize hC.res.toState s = u at *
  have u27 := (cR .x27).trans h27
  have sD : ColdSteps u 1 1 _ := uh_cold 13 1 hD (by decide) u cP (by simp only [Result.obligsSafe, hD.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, u27]; decide)
  have dP : (hD.res.toState u).pc = uhP 14 := by simp only [Result.toState_pc, hD.res, E.eval] <;> decide
  have dR : RegsPreserved [.x5] u (hD.res.toState u) := SymState.regsPreserved rfl u _
  have dM : ∀ a, (hD.res.toState u).getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  have d5 : (hD.res.toState u).getReg .x5 = 0#64 := by
    change u.getMem (u.getReg .x27 + 144#64) = _
    rw [u27, ubA, cM, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_neg (ofN_ne (by omega) (by omega) (by omega))]; exact hw
  generalize hD.res.toState u = v at *
  have v27 := (dR .x27 (by decide)).trans u27
  have sE : ColdSteps v 2 2 _ := uh_cold 14 2 hE (by decide) v dP (by simp only [Result.obligsSafe, hE.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, v27]; decide)
  have eP : (hE.res.toState v).pc = uhP 16 := by simp only [Result.toState_pc, hE.res, E.eval] <;> decide
  have eR : RegsPreserved [.x6] v (hE.res.toState v) := SymState.regsPreserved rfl v _
  have eM : ∀ a, (hE.res.toState v).getMem a = if a = BitVec.ofNat 64 (UB + 144) then 1#64 else v.getMem a := fun a => by rw [← ubA, ← v27]; rfl
  generalize hE.res.toState v = w at *
  have k : ∀ x, x < 2 ^ 64 → F ≤ x → w.getMem (BitVec.ofNat 64 x) = s.getMem (BitVec.ofNat 64 x) := fun x h0 h1 => by
    rw [eM, if_neg (ofN_ne h0 (by omega) (by omega)), dM, cM, if_neg (ofN_ne h0 (by omega) (by omega)), if_neg (ofN_ne h0 (by omega) (by omega))]
  have w2 : w.getReg .x2 + 104#64 = BitVec.ofNat 64 (F + 104) := by rw [eR _ (by decide), dR _ (by decide), cR, h2]; exact (BitVec.ofNat_add ..).symm
  have f1 : w.getMem (w.getReg .x2 + 104#64) = BitVec.ofNat 64 tb := by rw [w2, k _ (by omega) (by omega), hm]
  have f0 : safeAccessValid (w.getReg .x2 + 104#64) 8 = true := by
    rw [w2]; exact avSafe (by omega) (by omega) (by rcases hF_safe with h1 | h2 <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
  have t1 : BitVec.ofNat 64 tb + 8#64 = BitVec.ofNat 64 (tb + 8) := (BitVec.ofNat_add ..).symm
  have t2 : BitVec.ofNat 64 tb + 16#64 = BitVec.ofNat 64 (tb + 16) := (BitVec.ofNat_add ..).symm
  refine ⟨_, ((sC.trans sD).trans sE).trans (uh_cold 16 4 hQ (by decide) w eP ?_), ?_, f1, ?_, ?_, fun r hr => ?_, fun a => ?_⟩
  · simp only [Result.obligsSafe, hQ.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, f0, f1, t1, t2,
      avSafe (n := tb + 8) (by omega) (by omega) (by rcases ht_safe with h1 | h2 <;> [exact Or.inl (by omega); exact Or.inr (by omega)]),
      avSafe (n := tb + 16) (by omega) (by omega) (by rcases ht_safe with h1 | h2 <;> [exact Or.inl (by omega); exact Or.inr (by omega)]), and_true]
  · simp only [Result.toState_pc, hQ.res, E.eval, BinOp.eval, CmpOp.eval, eR .x5 (by decide), d5] <;> decide
  · change w.getMem (w.getMem (w.getReg .x2 + 104#64) + 8#64) = _; rw [f1, t1, k _ (by omega) (by omega)]
  · change w.getMem (w.getMem (w.getReg .x2 + 104#64) + 16#64) = _; rw [f1, t2, k _ (by omega) (by omega)]
  · refine (SymState.regsPreserved (clob := [.x9, .x21, .x23]) rfl w _ r (fun h => hr (by revert h; cases r <;> decide))).trans ?_
    rw [eR r (fun h => hr (by revert h; cases r <;> decide)), dR r (fun h => hr (by revert h; cases r <;> decide)), cR]
  · rw [← cM a, ← dM a, ← eM a]; exact SymState.memEq_of_nil rfl w _ a

/-- Cold last jump of `u_hit` (`uhP 20` → `ad SG_PC_ms_search 69`). -/
theorem hG_run_cold (s : MachineState) (hpc : s.pc = uhP 20) :
    ∃ t, ColdSteps s 1 1 t ∧ t.pc = ad SG_PC_ms_search 69 ∧ (∀ r, t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, uh_cold 20 1 hG (by decide) s hpc (by simp [Result.obligsSafe, hG.res, Oblig.allSafe]), by simp only [Result.toState_pc, hG.res, E.eval] <;> decide,
    fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp), SymState.memEq_of_nil rfl s _⟩

/-- Combined cold `u_hit` (`SG_PC_u_hit` → `ad SG_PC_ms_search 69`, `k ≤ 21`, `cyc ≤ 80`). -/
theorem u_hit_cold (s : MachineState) (hpc : s.pc = SG_PC_u_hit) (EB x e st H F tb : Nat)
    (hx : x < 2 ^ 32) (h25 : s.getReg .x25 + 24#64 = BitVec.ofNat 64 EB) (h21 : s.getReg .x21 = BitVec.ofNat 64 (EB + 24 * x))
    (h19 : s.getReg .x19 = BitVec.ofNat 64 H) (hH : H % 8 = 0 ∧ UB + 152 ≤ H) (hH2 : H + 128 ≤ F)
    (hH_safe : H + 128 ≤ VM_LO) (hF_safe : F + 144 ≤ VM_LO ∨ VM_HI ≤ F) (ht_safe : tb + 24 ≤ VM_LO ∨ VM_HI ≤ tb)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (hF8 : F % 8 = 0)
    (ht : tb % 8 = 0 ∧ tb + 24 ≤ 2 ^ 24) (hFt : F + 144 ≤ tb)
    (he : ub s 128 = BitVec.ofNat 64 e) (hp : ub s 136 = BitVec.ofNat 64 (ptU st))
    (hw : ub s 144 = 0#64) (hm : s.getMem (BitVec.ofNat 64 (F + 104)) = BitVec.ofNat 64 tb) :
    ∃ t k cyc, k ≤ 21 ∧ cyc ≤ 80 ∧ ColdSteps s k cyc t ∧ t.pc = ad SG_PC_ms_search 69 ∧
      t.getReg .x9 = BitVec.ofNat 64 tb ∧
      t.getReg .x21 = s.getMem (BitVec.ofNat 64 (tb + 8)) ∧
      t.getReg .x23 = s.getMem (BitVec.ofNat 64 (tb + 16)) ∧
      RegsPreserved [.x5, .x6, .x7, .x9, .x21, .x23, .x28] s t ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (UB + 144) then 1#64
        else if a = BitVec.ofNat 64 (H + 120) then BitVec.ofNat 64 (prU st e x).2
        else if a = BitVec.ofNat 64 (H + 88) then BitVec.ofNat 64 (prU st e x).1
        else s.getMem a := by
  obtain ⟨u, ku, cu, hku, hcu, su, pu, u6, u5, ru, mu⟩ := hA_run_cold s hpc EB x e st hx h25 h21 h27 he hp
  obtain ⟨v, sv, pv, v9, v21, v23, rv, mv⟩ := hC_run_cold u pu H F tb
    ((ru _ (by decide)).trans h19) hH hH2 hH_safe hF_safe ht_safe
    ((ru _ (by decide)).trans h27) ((ru _ (by decide)).trans h2) hF8 ht hFt
    ((mu _).trans hw) ((mu _).trans hm)
  obtain ⟨t, st', pt, rt, mt⟩ := hG_run_cold v pv
  refine ⟨t, ku + 9 + 1, cu + 9 + 1, by omega, by omega, (su.trans sv).trans st', pt,
    (rt _).trans v9, (rt _).trans (v21.trans (mu _)), (rt _).trans (v23.trans (mu _)),
    fun r hr => ?_, fun a => ?_⟩
  · rw [rt r, rv r (fun h => hr (by revert h; cases r <;> decide)), ru r (fun h => hr (by revert h; cases r <;> decide))]
  · rw [mt a, mv a, u5, u6, mu a]

end HybridCold

/-! ### Native `emuSignImage` kernels: `ms_kids_emu` and `u1_offers_emu` -/

section HybridNative

open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe

/-! #### 1. `ms_kids_emu` (`NAT_PC_ms_kids`, 12w) -/

shrincs_block kdNatS := symRun {} (NAT_CODE_ms_kids.take 11) 0x1000#64 11

private theorem t24Nat (k : Nat) :
    BitVec.ofNat 64 k * 24#64 = BitVec.ofNat 64 (24 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod_mod, Nat.mod_mul_mod, Nat.mul_comm]

/-- Native `ms_kids` on `emuSignImage` at `NAT_PC_ms_kids` (`12` instructions, `21` cycles). -/
theorem ms_kids_emu {T : Tab} (h : TabOK T) {s : MachineState} {i x y : Nat}
    (hpc : s.pc = NAT_PC_ms_kids) (e : Env T s) (h1 : 1 ≤ i) (h2 : i < T.tip0)
    (hA : AtN T s i) (r10 : s.getReg .x10 = BitVec.ofNat 64 x) (r11 : s.getReg .x11 = BitVec.ofNat 64 y) :
    ∃ t, Steps emuSignImage s 12 21 t ∧
      t.getReg .x10 = BitVec.ofNat 64 (T.eb (2 * i) + 24 * x) ∧
      t.getReg .x11 = BitVec.ofNat 64 (T.eb (2 * i + 1) + 24 * y) ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved [.x6, .x10, .x11, .x28, .x29] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have hc : CodeAt emuSignImage NAT_PC_ms_kids NAT_CODE_ms_kids := codeAt_NAT_ms_kids
  have hN := kidNd h1 h2 0 (by omega)
  have hN' := kidNd h1 h2 1 (by omega)
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have v0 : Ok (BitVec.ofNat 64 (T.row (2 * i + 0) + 8 * 0)) := by
    have := h.tb; have := log2_lt h hN; unfold Tab.row; exact ok (by omega) (by omega)
  have v1 : Ok (BitVec.ofNat 64 (T.row (2 * i + 0) + 8 * 1)) := by
    have := h.tb; have := log2_lt h hN; unfold Tab.row; exact ok (by omega) (by omega)
  have w0 : s.getMem (BitVec.ofNat 64 (T.row (2 * i + 0) + 8 * 0)) = T.w (2 * i + 0).log2 0 :=
    rowW h e hN (by omega)
  have w1 : s.getMem (BitVec.ofNat 64 (T.row (2 * i + 0) + 8 * 1)) = T.w (2 * i + 0).log2 1 :=
    rowW h e hN (by omega)
  rw [row_kid h1 (by omega), show T.row i + 64 + 8 * 0 = T.row i + 64 by omega, ← ad8, ← hA.2] at v0 w0
  rw [row_kid h1 (by omega), show T.row i + 64 + 8 * 1 = T.row i + 72 by omega, ← ad8, ← hA.2] at v1 w1
  have r := symRun_reloc kdNatS rfl (CodeAt.sub hc 0 11 (by decide)) s (hpc.trans (BitVec.add_zero _).symm)
    (by simp only [Result.obligs, kdNatS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, and_true]; exact ⟨v0, v1⟩)
  have p : kdNatS.res.pc.eval s + (NAT_PC_ms_kids + BitVec.ofNat 64 (4 * 0) - 0x1000#64) =
      NAT_PC_ms_kids + BitVec.ofNat 64 (4 * 11) := by
    dsimp only [kdNatS.res, E.eval]; decide
  have el : (2 * i + 1).log2 = (2 * i + 0).log2 := by
    rw [log2_half (by omega), log2_half (by omega : 2 ≤ 2 * i + 0)]; congr 2; omega
  have b0 := (h.eb _ hN).1
  have b1 := (h.eb _ hN').1
  rw [el] at b1
  have o1 : BitVec.ofNat 64 (2 * i + 1) = BitVec.ofNat 64 (2 * i) + 1#64 := (ad8 _ 1).symm
  rw [Nat.add_zero] at b0 w0 w1 b1
  have hret := Steps.of_ret hc 11 rfl (kdNatS.res.st.toState s (kdNatS.res.pc.eval s + (NAT_PC_ms_kids + BitVec.ofNat 64 (4 * 0) - 0x1000#64))) p
  refine ⟨_, r.trans hret, ?_, ?_, rfl, SymState.regsPreserved (clob := [.x6, .x10, .x11, .x28, .x29]) rfl s _, fun _ => rfl⟩
  · change (s.getReg .x8 <<< 1 * s.getMem (s.getReg .x9 + 72#64) + s.getMem (s.getReg .x9 + 64#64)) + s.getReg .x10 * 24#64 = _
    rw [w0, w1, hA.1, r10, t24Nat, shl1, BitVec.mul_comm, b0, ad8]
  · change (s.getReg .x8 <<< 1 * s.getMem (s.getReg .x9 + 72#64) + s.getMem (s.getReg .x9 + 64#64)) + s.getReg .x11 * 24#64 + s.getMem (s.getReg .x9 + 72#64) = _
    rw [w0, w1, hA.1, r11, t24Nat, shl1, ← ad8, ← b1, o1, BitVec.mul_add, BitVec.mul_one, BitVec.mul_comm]
    ac_rfl

/-! #### 2. Native `u1_offers` (`NAT_CODE_u1_offers`, 72w + `ms_u_fail` + `cb_exit_ms`) -/

abbrev nu1P (i : Nat) : Word := NAT_PC_u1_offers + BitVec.ofNat 64 (4 * i)
abbrev nu1C (i n : Nat) : List (BitVec 32) := (NAT_CODE_u1_offers.drop i).take n

theorem nu1_steps (i n : Nat) {r : Result} (h : symRun {} (nu1C i n) (nu1P i) 60 = some r)
    (hin : i + n ≤ NAT_CODE_u1_offers.length) (s : MachineState)
    (hpc : s.pc = nu1P i) (ho : r.obligs s) :
    Steps emuSignImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (CodeAt.sub codeAt_NAT_u1_offers i n hin) s hpc ho

shrincs_block npA := symRun {} (nu1C 0 6) (nu1P 0) 60
shrincs_block npB := symRun {} (nu1C 6 3) (nu1P 6) 60
shrincs_block npC := symRun {} (nu1C 9 1) (nu1P 9) 60
shrincs_block npD := symRun {} (nu1C 10 2) (nu1P 10) 60
shrincs_block npE := symRun {} (nu1C 12 2) (nu1P 12) 60
shrincs_block npF := symRun {} (nu1C 14 5) (nu1P 14) 60
shrincs_block npG := symRun {} (nu1C 19 2) (nu1P 19) 60
shrincs_block npH := symRun {} (nu1C 21 4) (nu1P 21) 60
shrincs_block nlPre := symRun {} (nu1C 25 9) (nu1P 25) 60
shrincs_block noB := symRun {} (nu1C 35 16) (nu1P 35) 60
shrincs_block noC := symRun {} (nu1C 51 1) (nu1P 51) 60
shrincs_block noD := symRun {} (nu1C 52 1) (nu1P 52) 60
shrincs_block noE := symRun {} (nu1C 53 5) (nu1P 53) 60
shrincs_block noG := symRun {} (nu1C 58 1) (nu1P 58) 60
shrincs_block noH := symRun {} (nu1C 59 2) (nu1P 59) 60
shrincs_block noW := symRun {} (nu1C 61 2) (nu1P 61) 60
shrincs_block nlB := symRun {} (nu1C 63 1) (nu1P 63) 60
shrincs_block nlC := symRun {} (nu1C 64 1) (nu1P 64) 60
shrincs_block neA := symRun {} (nu1C 65 2) (nu1P 65) 60
shrincs_block neB := symRun {} (nu1C 67 5) (nu1P 67) 60
shrincs_block nfA := symRun {} NAT_CODE_ms_u_fail NAT_PC_ms_u_fail 10

/-- Host VM invariants preserved across native `u1_offers_emu` and its `vm_cb` callbacks. -/
structure U1HostInv (h : MachineState) : Prop where
  uops : UopsAt h
  cb0 : h.getMem SG_CB_REGS = 0#64
  vmRegs : h.getMem 0xfd9118#64 = SG_VM_REGS
  s4Base : h.getMem 0xfd9128#64 = SG_PC_S4_BASE

/-- Host VM window memory outside `[0xfd9000, 0xfd9108)` is unchanged. -/
def HostVmKeep (h h' : MachineState) : Prop :=
  ∀ a : Word, ¬SafeWord a → (a.toNat < 0xfd9000 ∨ 0xfd9108 ≤ a.toNat) → h'.getMem a = h.getMem a

theorem HostVmKeep.refl (h : MachineState) : HostVmKeep h h := fun _ _ _ => rfl
theorem HostVmKeep.trans {h1 h2 h3 : MachineState} (a : HostVmKeep h1 h2) (b : HostVmKeep h2 h3) :
    HostVmKeep h1 h3 := fun w hns ho => (b w hns ho).trans (a w hns ho)

theorem U1HostInv.keep {h h' : MachineState} (hi : U1HostInv h) (hk : HostVmKeep h h')
    (hcb0 : h'.getMem SG_CB_REGS = 0#64) : U1HostInv h' where
  uops := fun idx u hidx hu => by
    have hns : ¬SafeWord (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx)) := by
      unfold SafeWord VM_LO VM_HI
      simp only [SG_VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have ho : (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx)).toNat < 0xfd9000 ∨
        0xfd9108 ≤ (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx)).toNat := Or.inl (by
      simp only [SG_VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    exact (hk _ hns ho).trans (hi.uops idx u hidx hu)
  cb0 := hcb0
  vmRegs := (hk 0xfd9118#64 (by unfold SafeWord VM_LO VM_HI; decide) (Or.inr (by decide))).trans hi.vmRegs
  s4Base := (hk 0xfd9128#64 (by unfold SafeWord VM_LO VM_HI; decide) (Or.inr (by decide))).trans hi.s4Base

/-- Combined guest `SafeWord` memory framing outside `rs` + host VM window framing. -/
def SafeMemOut (rs : List (Nat × Nat)) (h h' : MachineState) : Prop :=
  (∀ a : Word, SafeWord a → (∀ r ∈ rs, a.toNat < r.1 ∨ r.2 ≤ a.toNat) → h'.getMem a = h.getMem a) ∧
  HostVmKeep h h' ∧
  h'.getMem SG_CB_REGS = 0#64

theorem SafeMemOut.refl {rs : List (Nat × Nat)} {h : MachineState} (hcb : h.getMem SG_CB_REGS = 0#64) :
    SafeMemOut rs h h := ⟨fun _ _ _ => rfl, HostVmKeep.refl h, hcb⟩

theorem SafeMemOut.trans {rs : List (Nat × Nat)} {h1 h2 h3 : MachineState}
    (a : SafeMemOut rs h1 h2) (b : SafeMemOut rs h2 h3) : SafeMemOut rs h1 h3 :=
  ⟨fun w hw ho => (b.1 w hw ho).trans (a.1 w hw ho), a.2.1.trans b.2.1, b.2.2⟩

theorem SafeMemOut.of_memEq {rs : List (Nat × Nat)} {h h' : MachineState}
    (hm : MemEqOutside rs h h') (hrs : ∀ r ∈ rs, r.2 ≤ VM_LO ∨ VM_HI ≤ r.1)
    (hcb : h.getMem SG_CB_REGS = 0#64) : SafeMemOut rs h h' := by
  have hns_out : ∀ a : Word, ¬SafeWord a → ∀ r ∈ rs, a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
    intro a hns r hr
    unfold SafeWord at hns
    have := hrs r hr; omega
  exact ⟨fun a _ ho => hm a ho, fun a hns _ => hm a (hns_out a hns),
    (hm SG_CB_REGS (hns_out SG_CB_REGS (by unfold SafeWord VM_LO VM_HI SG_CB_REGS; decide))).trans hcb⟩

theorem SafeMemOut.of_eq {rs : List (Nat × Nat)} {h h' : MachineState}
    (hm : ∀ a, h'.getMem a = h.getMem a) (hcb : h.getMem SG_CB_REGS = 0#64) : SafeMemOut rs h h' :=
  ⟨fun a _ _ => hm a, fun a _ _ => hm a, (hm _).trans hcb⟩

private theorem offR_safe {F pt : Nat} (hp : pt = UB + 16 ∨ pt = UB + 32) (hF_hi : VM_HI + 48 ≤ F) :
    ∀ r ∈ offR F pt, r.2 ≤ VM_LO ∨ VM_HI ≤ r.1 := by
  have hB : UB = 0x4900 := rfl
  intro r hr
  simp only [offR, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | (left; unfold VM_LO; omega) | (right; omega)

private theorem u1R0_safe {F : Nat} (hF_hi : VM_HI + 48 ≤ F) :
    ∀ r ∈ u1R0 F, r.2 ≤ VM_LO ∨ VM_HI ≤ r.1 := by
  have hB : UB = 0x4900 := rfl
  have hs : Tab.sa 1 = 0x110020 := rfl
  intro r hr
  simp only [u1R0, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | (left; unfold VM_LO; omega) | (right; omega)

private theorem u1R_safe {T : Tab} (hH : T.hp + 128 ≤ VM_LO) (hF_hi : VM_HI + 48 ≤ T.F) :
    ∀ r ∈ u1R T, r.2 ≤ VM_LO ∨ VM_HI ≤ r.1 := by
  have hB : UB = 0x4900 := rfl
  have hs : Tab.sa 1 = 0x110020 := rfl
  intro r hr
  simp only [u1R, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | (left; unfold VM_LO at *; omega) | (right; unfold VM_HI at *; omega)

private theorem safeWord_nat {n : Nat} (hn : n < 2 ^ 24) (hs : n < VM_LO ∨ VM_HI ≤ n) :
    SafeWord (BitVec.ofNat 64 n) := by
  rw [SafeWord, bv_ofNat_toNat_of_lt (by omega)]; exact hs

private theorem safeMem_to_memEq_u1R {T : Tab} {s t : MachineState}
    (hH : T.hp + 128 ≤ VM_LO) (hF_hi : VM_HI + 48 ≤ T.F)
    (hm : ∀ a : Word, SafeWord a → (∀ r ∈ u1R T, a.toNat < r.1 ∨ r.2 ≤ a.toNat) → t.getMem a = s.getMem a)
    (a : Nat) (ha : a < 2 ^ 24) (hsa : a < VM_LO ∨ VM_HI ≤ a)
    (ho : ∀ r ∈ u1R T, a < r.1 ∨ r.2 ≤ a) :
    t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) :=
  hm _ (safeWord_nat ha hsa) fun r hr => by rw [bv_ofNat_toNat_of_lt (by omega)]; exact ho r hr

/-- Registers preserved across every native `u1_offers` loop iteration (all in `cbSaveRegs` and `cbOutRegs ∪ cbKeepOutRegs`). -/
def nLoopKeep : List Reg := [.x2, .x18, .x19, .x20, .x22, .x24, .x25, .x27]

/-- Registers preserved across full native `u1_offers` (`nStart` + `nLoop` + `nEnd`). -/
def nU1Keep : List Reg := [.x2, .x18, .x19, .x20, .x22, .x24]

private theorem lhu0_shl17 (w : Word) :
    ((extractHalfword w 0).zeroExtend 64) <<< 17 = (w <<< 48) >>> 31 := by
  apply BitVec.eq_of_toNat_eq
  have := w.isLt
  simp [extractHalfword, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

private theorem av2 {n : Nat} (h8 : n % 8 = 0) (hn : n + 8 ≤ 2 ^ 24) :
    accessValid (BitVec.ofNat 64 n) 2 = true :=
  accessValid_of_nat _ 2 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)

private theorem ptU_xor48 (st : Nat) :
    BitVec.ofNat 64 (ptU st) ^^^ 48#64 = BitVec.ofNat 64 (fixA (ptU st)) := by
  rcases ptU_cases st with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;> rw [h2, h1] <;> decide

/-- Native partner setup + `ecall` preparation (`[28..36]` -> `[37]`). -/
private theorem nlPre_run (s : MachineState) (hpc : s.pc = nu1P 25) (EB x pt : Nat)
    (h9 : s.getReg .x25 + 24#64 = BitVec.ofNat 64 EB) (h0 : s.getReg .x8 = BitVec.ofNat 64 (x + 1))
    (h16 : s.getReg .x16 = BitVec.ofNat 64 pt)
    (h8 : EB % 8 = 0) (hE : EB + 24 * x + 24 ≤ 2 ^ 24) (hp : pt % 8 = 0 ∧ pt + 16 ≤ 2 ^ 24) :
    ∃ t, Steps emuSignImage s 9 12 t ∧ t.pc = nu1P 34 ∧
      t.getReg .x21 = BitVec.ofNat 64 (EB + 24 * x) ∧
      t.getReg .x8 = BitVec.ofNat 64 (fld 32 s EB x) ∧
      t.getReg .x26 = s.getReg .x26 + 18446744073709551615#64 ∧
      RegsPreserved [.x7, .x8, .x21, .x26, .x28, .x29] s t ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (pt + 8) then s.getMem (BitVec.ofNat 64 (EB + 24 * x + 8))
        else if a = BitVec.ofNat 64 pt then s.getMem (BitVec.ofNat 64 (EB + 24 * x)) else s.getMem a := by
  have he : s.getReg .x8 * 24#64 + s.getReg .x25 = BitVec.ofNat 64 (EB + 24 * x) := by
    rw [h0, show BitVec.ofNat 64 (x + 1) * 24#64 = BitVec.ofNat 64 (24 * x) + 24#64 by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_add]; omega,
      BitVec.add_assoc, BitVec.add_comm 24#64, h9, ← BitVec.ofNat_add, Nat.add_comm]
  have e8 : BitVec.ofNat 64 (EB + 24 * x) + 8#64 = BitVec.ofNat 64 (EB + 24 * x + 8) := (BitVec.ofNat_add ..).symm
  have e16 : BitVec.ofNat 64 (EB + 24 * x) + 16#64 = BitVec.ofNat 64 (EB + 24 * x + 16) := (BitVec.ofNat_add ..).symm
  have e20 : BitVec.ofNat 64 (EB + 24 * x) + 20#64 = BitVec.ofNat 64 (EB + 24 * x + 20) := (BitVec.ofNat_add ..).symm
  have ep8 : BitVec.ofNat 64 pt + 8#64 = BitVec.ofNat 64 (pt + 8) := (BitVec.ofNat_add ..).symm
  have hst : Steps emuSignImage s 9 12 (nlPre.res.toState s) :=
    nu1_steps 25 9 nlPre (by decide) s hpc (by
      simp only [Result.obligs, nlPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        he, h16, e8, e20, ep8, BitVec.add_zero]
      have v20 : accessValid (BitVec.ofNat 64 (EB + 24 * x + 20)) 2 = true :=
        accessValid_of_nat _ 2 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
          (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      have al : (BitVec.ofNat 64 (EB + 24 * x)).toNat % 8 = 0 := by rw [bv_ofNat_toNat_of_lt (by omega)]; omega
      repeat' apply And.intro
      all_goals first | trivial | exact al | exact v20 | exact av (by omega) (by omega))
  refine ⟨nlPre.res.toState s, hst, by simp only [Result.toState_pc, nlPre.res, E.eval]; decide,
    by simp only [Result.toState_getReg, nlPre.res, RegFile.get, E.eval, BinOp.eval, he],
    ?_, rfl, SymState.regsPreserved rfl s _, fun a => ?_⟩
  · change (extractHalfword (s.getMem (s.getReg .x8 * 24#64 + s.getReg .x25 + 16#64)) 2).zeroExtend 64 = _
    rw [lhu2, he, e16, fld32]; rfl
  · simp only [Result.toState_getMem, nlPre.res, memEval, Addr.eval, E.eval, BinOp.eval, he, h16, e8, ep8, BitVec.add_zero]

/-- Native Barrett 144-bit division (`[38..60]` -> `[61]`). -/
private theorem nDiv_run (s : MachineState) (hpc : s.pc = nu1P 35) (ly A : Nat) (w0 w1 w2 : Word)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 A) (hA : A % 8 = 0 ∧ A + 24 ≤ 2 ^ 24)
    (m0 : s.getMem (BitVec.ofNat 64 A) = w0) (m1 : s.getMem (BitVec.ofNat 64 (A + 8)) = w1)
    (m2 : s.getMem (BitVec.ofNat 64 (A + 16)) = w2)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 (N_HTX ly % 2 ^ 64))
    (h14 : s.getReg .x14 = BitVec.ofNat 64 (N_HTX ly / 2 ^ 64))
    (h15 : s.getReg .x15 = BitVec.ofNat 64 (htBarrettM ly)) :
    let X : Nat := w0.toNat + w1.toNat * 2 ^ 64 + (w2.toNat % 2 ^ 16) * 2 ^ 128
    ∃ t k c, k ≤ 23 ∧ c ≤ 35 ∧ Steps emuSignImage s k c t ∧ t.pc = nu1P 58 ∧
      X / N_HTX ly < 2 ^ 64 ∧ t.getReg .x30 = BitVec.ofNat 64 (X / N_HTX ly) ∧
      t.getReg .x28 = BitVec.ofNat 64 (X % N_HTX ly % 2 ^ 64) ∧
      t.getReg .x29 = BitVec.ofNat 64 (X % N_HTX ly / 2 ^ 64) ∧
      RegsPreserved [.x6, .x7, .x28, .x29, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  intro X
  obtain ⟨q, R, hq, hX, hR, hN, eQ, er0, er1⟩ := div_est ly w0 w1 w2
  have hX : q * N_HTX ly + R = X := hX
  have e8 : BitVec.ofNat 64 A + 8#64 = BitVec.ofNat 64 (A + 8) := (BitVec.ofNat_add ..).symm
  have e16 : BitVec.ofNat 64 A + 16#64 = BitVec.ofNat 64 (A + 16) := (BitVec.ofNat_add ..).symm
  have hNp := nHtx_pos ly
  set N := N_HTX ly
  have sB : Steps emuSignImage s 16 28 (noB.res.toState s) :=
    nu1_steps 35 16 noB (by decide) s hpc (by
      simp only [Result.obligs, noB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h12, e8, e16, BitVec.add_zero]
      repeat' apply And.intro
      all_goals first | trivial | (rw [bv_ofNat_toNat_of_lt (by omega)]; omega) | exact av2 (n := A + 16) (by omega) (by omega) | exact av (n := A) (by omega) (by omega) | exact av (n := A + 8) (by omega) (by omega))
  have u30 : (noB.res.toState s).getReg .x30 = BitVec.ofNat 64 q := by
    simp only [Result.toState_getReg, noB.res, RegFile.get, E.eval, UnOp.eval, LoadKind.fromWord, BinOp.eval, BitVec.reduceToNat, Nat.reduceMod, Nat.reduceDiv, h12, h15, e8, e16, m1, m2, lhu0_shl17]; exact eQ
  have u28 : (noB.res.toState s).getReg .x28 = BitVec.ofNat 64 (R % 2 ^ 64) := by
    simp only [Result.toState_getReg, noB.res, RegFile.get, E.eval, UnOp.eval, LoadKind.fromWord, BinOp.eval, BitVec.reduceToNat, Nat.reduceMod, Nat.reduceDiv, h12, h13, h15, e8, e16, m0, m1, m2, lhu0_shl17]; exact er0
  have u29 : (noB.res.toState s).getReg .x29 = BitVec.ofNat 64 (R / 2 ^ 64) := by
    simp only [Result.toState_getReg, noB.res, RegFile.get, E.eval, UnOp.eval, LoadKind.fromWord, BinOp.eval, BitVec.reduceToNat, Nat.reduceMod, Nat.reduceDiv, h12, h13, h14, h15, e8, e16, m0, m1, m2, lhu0_shl17]; exact er1
  have up : (noB.res.toState s).pc = if (BitVec.ofNat 64 (R / 2 ^ 64)).ult (BitVec.ofNat 64 (N / 2 ^ 64)) = true then nu1P 58 else nu1P 51 := by
    rw [← u29, ← h14]; exact congrArg₂ (ite _) (by simp only [E.eval]; decide) (by simp only [E.eval]; decide)
  have ur : RegsPreserved [.x6, .x7, .x28, .x29, .x30, .x31] s (noB.res.toState s) := SymState.regsPreserved rfl s _
  have um : ∀ a, (noB.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  generalize noB.res.toState s = u at *
  have hRh : R / 2 ^ 64 < 2 ^ 64 := by omega
  have hNh : N / 2 ^ 64 < 2 ^ 64 := by omega
  have hRl : R % 2 ^ 64 < 2 ^ 64 := by omega
  have hNl : N % 2 ^ 64 < 2 ^ 64 := by omega
  simp only [BitVec.ult, bv_ofNat_toNat_of_lt hRh, bv_ofNat_toNat_of_lt hNh, decide_eq_true_eq] at up
  have fin : ∀ (qF RF : Nat), RF < N → qF * N + RF = X → X / N = qF ∧ X % N = RF := fun qF RF h h' => by
    have : X = N * qF + RF := by rw [← h', Nat.mul_comm]
    exact ⟨by rw [this, Nat.mul_add_div hNp, Nat.div_eq_of_lt h, Nat.add_zero], by rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt h]⟩
  have small : ∀ (v : MachineState) (k c : Nat), R < N → k ≤ 23 → c ≤ 35 → Steps emuSignImage s k c v → v.pc = nu1P 58 →
      (∀ r, v.getReg r = u.getReg r) → (∀ a, v.getMem a = u.getMem a) →
      ∃ t k c, k ≤ 23 ∧ c ≤ 35 ∧ Steps emuSignImage s k c t ∧ t.pc = nu1P 58 ∧ X / N < 2 ^ 64 ∧ t.getReg .x30 = BitVec.ofNat 64 (X / N) ∧
        t.getReg .x28 = BitVec.ofNat 64 (X % N % 2 ^ 64) ∧ t.getReg .x29 = BitVec.ofNat 64 (X % N / 2 ^ 64) ∧
        RegsPreserved [.x6, .x7, .x28, .x29, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a :=
    fun v k c h hk hc sv pv rv mv => by
      obtain ⟨f1, f2⟩ := fin q R h hX
      exact ⟨v, k, c, hk, hc, sv, pv, by omega, by rw [rv, u30, f1], by rw [rv, u28, f2], by rw [rv, u29, f2],
        fun r hr => (rv r).trans (ur r hr), fun a => (mv a).trans (um a)⟩
  have big : ∀ (v : MachineState) (k c : Nat), N ≤ R → k ≤ 18 → c ≤ 30 → Steps emuSignImage s k c v → v.pc = nu1P 53 →
      (∀ r, v.getReg r = u.getReg r) → (∀ a, v.getMem a = u.getMem a) →
      ∃ t k c, k ≤ 23 ∧ c ≤ 35 ∧ Steps emuSignImage s k c t ∧ t.pc = nu1P 58 ∧ X / N < 2 ^ 64 ∧ t.getReg .x30 = BitVec.ofNat 64 (X / N) ∧
        t.getReg .x28 = BitVec.ofNat 64 (X % N % 2 ^ 64) ∧ t.getReg .x29 = BitVec.ofNat 64 (X % N / 2 ^ 64) ∧
        RegsPreserved [.x6, .x7, .x28, .x29, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := fun v k c h hk hc sv pv rv mv => by
    obtain ⟨f1, f2⟩ := fin (q + 1) (R - N) (by omega) (by rw [Nat.add_mul, Nat.one_mul]; omega)
    obtain ⟨d0, d1⟩ := div_sub h (by omega)
    have v28 := (rv .x28).trans u28; have v29 := (rv .x29).trans u29; have v30 := (rv .x30).trans u30
    have v13 := ((rv .x13).trans (ur _ (by decide))).trans h13; have v14 := ((rv .x14).trans (ur _ (by decide))).trans h14
    have sE : Steps emuSignImage v 5 5 _ := nu1_steps 53 5 noE (by decide) v pv (by simp [Result.obligs, noE.res, Oblig.all])
    have rE : RegsPreserved [.x6, .x7, .x28, .x29, .x30, .x31] v (noE.res.toState v) := SymState.regsPreserved rfl v _
    refine ⟨_, _, _, by omega, by omega, sv.trans sE, by simp only [Result.toState_pc, noE.res, E.eval]; decide, by omega, ?_, ?_, ?_,
      fun r hr => (rE r hr).trans ((rv r).trans (ur r hr)), fun a => (SymState.memEq_of_nil rfl v _ a).trans ((mv a).trans (um a))⟩
    · simp only [Result.toState_getReg, noE.res, RegFile.get, E.eval, BinOp.eval, v30, f1]; exact (BitVec.ofNat_add ..).symm
    · simp only [Result.toState_getReg, noE.res, RegFile.get, E.eval, BinOp.eval, v28, v13, f2]; exact d0
    · simp only [Result.toState_getReg, noE.res, RegFile.get, E.eval, BinOp.eval, v28, v29, v13, v14, f2]; exact d1
  by_cases c1 : R / 2 ^ 64 < N / 2 ^ 64
  · rw [if_pos c1] at up
    exact small u 16 28 (by omega) (by decide) (by decide) sB up (fun _ => rfl) fun _ => rfl
  rw [if_neg c1] at up
  have sC : Steps emuSignImage u 1 1 _ := nu1_steps 51 1 noC (by decide) u up (by simp [Result.obligs, noC.res, Oblig.all])
  have pC : (noC.res.toState u).pc = if R / 2 ^ 64 = N / 2 ^ 64 then nu1P 52 else nu1P 53 := by
    have h14' := (ur .x14 (by decide)).trans h14
    simp only [Result.toState_pc, noC.res, E.eval, CmpOp.eval, u29, h14', bne_iff_ne]
    by_cases c2 : R / 2 ^ 64 = N / 2 ^ 64
    · rw [if_pos c2, if_neg (by rw [c2]; exact fun h => h rfl)]; decide
    · rw [if_neg c2, if_pos (ofN_ne hRh hNh c2)]; decide
  have rC : ∀ r, (noC.res.toState u).getReg r = u.getReg r := fun r => SymState.regsPreserved (clob := []) rfl u _ r (by simp)
  have mC : ∀ a, (noC.res.toState u).getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  generalize noC.res.toState u = v at *
  by_cases c2 : R / 2 ^ 64 = N / 2 ^ 64
  · rw [if_pos c2] at pC
    have sD : Steps emuSignImage v 1 1 _ := nu1_steps 52 1 noD (by decide) v pC (by simp [Result.obligs, noD.res, Oblig.all])
    have pD : (noD.res.toState v).pc = if R % 2 ^ 64 < N % 2 ^ 64 then nu1P 58 else nu1P 53 := by
      have h13' := ((rC .x13).trans (ur .x13 (by decide))).trans h13
      simp only [Result.toState_pc, noD.res, E.eval, CmpOp.eval, (rC .x28).trans u28, h13', BitVec.ult,
        bv_ofNat_toNat_of_lt hRl, bv_ofNat_toNat_of_lt hNl, decide_eq_true_eq]
      by_cases c3 : R % 2 ^ 64 < N % 2 ^ 64
      · rw [if_pos c3, if_pos c3]; decide
      · rw [if_neg c3, if_neg c3]; decide
    have rD : ∀ r, (noD.res.toState v).getReg r = v.getReg r := fun r => SymState.regsPreserved (clob := []) rfl v _ r (by simp)
    have mD : ∀ a, (noD.res.toState v).getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
    generalize noD.res.toState v = w at *
    by_cases c3 : R % 2 ^ 64 < N % 2 ^ 64
    · rw [if_pos c3] at pD
      exact small w 18 30 (by omega) (by decide) (by decide) ((sB.trans sC).trans sD) pD (fun r => (rD r).trans (rC r)) fun a => (mD a).trans (mC a)
    · rw [if_neg c3] at pD
      exact big w 18 30 (by omega) (by decide) (by decide) ((sB.trans sC).trans sD) pD (fun r => (rD r).trans (rC r)) fun a => (mD a).trans (mC a)
  · rw [if_neg c2] at pC
    exact big v 17 29 (by omega) (by decide) (by decide) (sB.trans sC) pC rC mC

/-- Native quotient tests (`[61..63]` -> `nu1P 61` on hit, `nu1P 63` on miss). -/
private theorem nTest_run (s : MachineState) (hpc : s.pc = nu1P 58) (Q lim T cr : Nat)
    (hQ : Q < 2 ^ 64) (hl : lim < 2 ^ 64) (hT : 0 < T ∧ T < 2 ^ 64) (hc : cr < 2 ^ 64)
    (h30 : s.getReg .x30 = BitVec.ofNat 64 Q) (h9 : s.getReg .x9 = BitVec.ofNat 64 lim)
    (h23 : s.getReg .x23 = BitVec.ofNat 64 T) (h17 : s.getReg .x17 = BitVec.ofNat 64 cr) :
    ∃ t k c, k ≤ 3 ∧ c ≤ 6 ∧ Steps emuSignImage s k c t ∧
      t.pc = (if Q < lim ∧ Q % T = cr then nu1P 61 else nu1P 63) ∧
      RegsPreserved [.x6] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have sG : Steps emuSignImage s 1 1 _ := nu1_steps 58 1 noG (by decide) s hpc (by simp [Result.obligs, noG.res, Oblig.all])
  have pG : (noG.res.toState s).pc = if Q < lim then nu1P 59 else nu1P 63 := by
    simp only [Result.toState_pc, noG.res, E.eval, CmpOp.eval, h30, h9, BitVec.ult, bv_ofNat_toNat_of_lt hQ, bv_ofNat_toNat_of_lt hl]
    by_cases c : Q < lim
    · rw [if_pos c, if_neg (by simp [c])]; decide
    · rw [if_neg c, if_pos (by simp [c])]; decide
  have rG : ∀ r, (noG.res.toState s).getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have mG : ∀ a, (noG.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  generalize noG.res.toState s = u at *
  by_cases c1 : Q < lim
  · rw [if_pos c1] at pG
    have sH : Steps emuSignImage u 2 5 _ := nu1_steps 59 2 noH (by decide) u pG (by simp [Result.obligs, noH.res, Oblig.all])
    have rem : rv64_remu (BitVec.ofNat 64 Q) (BitVec.ofNat 64 T) = BitVec.ofNat 64 (Q % T) := by
      unfold rv64_remu
      rw [if_neg (by rw [beq_iff_eq]; exact ofN_ne hT.2 (by decide) (by omega))]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_umod, bv_ofNat_toNat_of_lt hQ, bv_ofNat_toNat_of_lt hT.2, bv_ofNat_toNat_of_lt (lt_of_lt_of_le (Nat.mod_lt Q hT.1) hT.2.le)]
    refine ⟨_, 3, 6, le_rfl, le_rfl, sG.trans sH, ?_,
      fun r hr => (SymState.regsPreserved (clob := [.x6]) rfl u _ r hr).trans (rG r),
      fun a => (SymState.memEq_of_nil rfl u _ a).trans (mG a)⟩
    simp only [Result.toState_pc, noH.res, E.eval, BinOp.eval, CmpOp.eval, rG, h30, h23, h17, rem, bne_iff_ne]
    by_cases c2 : Q % T = cr
    · rw [if_neg (by rw [c2]; exact fun h => h rfl), if_pos ⟨c1, c2⟩]; decide
    · rw [if_pos (ofN_ne (lt_of_lt_of_le (Nat.mod_lt Q hT.1) hT.2.le) hc c2), if_neg (fun h => c2 h.2)]; decide
  · rw [if_neg c1] at pG
    exact ⟨u, 1, 1, by decide, by decide, sG, by rw [if_neg (fun h => c1 h.1)]; exact pG, fun r _ => rG r, mG⟩

/-- Native fail path (`NAT_PC_ms_u_fail` -> `NAT_PC_cb_exit_ms` -> `SG_PC_NAT_RET`, 6 steps/cyc). -/
private theorem nFail_run (s : MachineState) (hpc : s.pc = NAT_PC_ms_u_fail) :
    ∃ t, Steps emuSignImage s 6 6 t ∧ t.pc = SG_PC_NAT_RET ∧ t.getReg .x10 = 0#64 ∧
      t.getReg .x8 = 0xfce000#64 ∧ t.getReg .x9 = s.getMem 0xfd9118#64 ∧
      t.getReg .x20 = s.getMem 0xfd9128#64 ∧ ∀ a, t.getMem a = s.getMem a := by
  have s1 : Steps emuSignImage s 1 1 (nfA.res.toState s) :=
    symRun_sound nfA codeAt_NAT_ms_u_fail s hpc (by simp [Result.obligs, nfA.res, Oblig.all])
  set u := nfA.res.toState s
  have pu : u.pc = NAT_PC_cb_exit_ms := by simp only [u, Result.toState_pc, nfA.res, E.eval]
  have s2 : Steps emuSignImage u 5 5 (b_nat_cb_exit_ms.res.toState u) :=
    symRun_sound b_nat_cb_exit_ms codeAt_NAT_cb_exit_ms u pu (by simp [Result.obligs, b_nat_cb_exit_ms.res, Oblig.all])
  set t := b_nat_cb_exit_ms.res.toState u
  refine ⟨t, s1.trans s2, ?_, rfl, rfl, ?_, ?_, fun _ => rfl⟩
  · simp only [t, Result.toState_pc, b_nat_cb_exit_ms.res, E.eval]; decide
  · simp only [t, u, Result.toState_getReg, b_nat_cb_exit_ms.res, RegFile.get, E.eval, Addr.eval, memEval]; rfl
  · simp only [t, u, Result.toState_getReg, b_nat_cb_exit_ms.res, RegFile.get, E.eval, Addr.eval, memEval]; rfl

/-- Native loop-end branch (`[66..67]`: `n = 0` -> `NAT_PC_ms_u_fail`, `q = 0` -> `nu1P 65`, else `nu1P 25`). -/
private theorem nlB_run (s : MachineState) (hpc : s.pc = nu1P 63) (n q : Nat)
    (hn : n < 2 ^ 64) (hq : q < 2 ^ 64) (h26 : s.getReg .x26 = BitVec.ofNat 64 n) (h8 : s.getReg .x8 = BitVec.ofNat 64 q) :
    ∃ t k, k ≤ 2 ∧ Steps emuSignImage s k k t ∧
      t.pc = (if n = 0 then NAT_PC_ms_u_fail else if q = 0 then nu1P 65 else nu1P 25) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a := by
  have sB : Steps emuSignImage s 1 1 _ := nu1_steps 63 1 nlB (by decide) s hpc (by simp [Result.obligs, nlB.res, Oblig.all])
  have pB : (nlB.res.toState s).pc = if n = 0 then NAT_PC_ms_u_fail else nu1P 64 := by
    simp only [Result.toState_pc, nlB.res, E.eval, CmpOp.eval, h26, beq_iff_eq]
    by_cases c : n = 0
    · subst c; simp
    · rw [if_neg c, if_neg (ofN_ne hn (by decide) c)]; decide
  have rB : ∀ r, (nlB.res.toState s).getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have mB : ∀ a, (nlB.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  generalize nlB.res.toState s = u at *
  by_cases c : n = 0
  · exact ⟨u, 1, by decide, sB, by rw [pB, if_pos c, if_pos c], rB, mB⟩
  rw [if_neg c] at pB
  have sC : Steps emuSignImage u 1 1 _ := nu1_steps 64 1 nlC (by decide) u pB (by simp [Result.obligs, nlC.res, Oblig.all])
  refine ⟨_, 2, le_rfl, sB.trans sC, ?_, fun r => (SymState.regsPreserved (clob := []) rfl u _ r (by simp)).trans (rB r),
    fun a => (SymState.memEq_of_nil rfl u _ a).trans (mB a)⟩
  simp only [Result.toState_pc, nlC.res, E.eval, CmpOp.eval, rB, h8, bne_iff_ne, if_neg c]
  by_cases d : q = 0
  · rw [if_pos d, if_neg (by rw [d]; exact fun h => h rfl)]; decide
  · rw [if_neg d, if_pos (ofN_ne hq (by decide) d)]; decide

/-- Native continue epilogue (`[68..74]` -> `NAT_PC_ms_search_u + 4 * 29`). -/
private theorem neA_run (s : MachineState) (hpc : s.pc = nu1P 65) (A F tb n : Nat)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 A) (hA : A % 8 = 0 ∧ A + 32 ≤ 2 ^ 24)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (h26 : s.getReg .x26 = BitVec.ofNat 64 n)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (hF : F % 8 = 0 ∧ F + 112 ≤ 2 ^ 24)
    (ht : tb % 8 = 0 ∧ tb + 24 ≤ 2 ^ 24) (hm : s.getMem (BitVec.ofNat 64 (F + 104)) = BitVec.ofNat 64 tb)
    (n1 : F + 104 ≠ UB + 112) (n2 : F + 104 ≠ A + 24)
    (n3 : tb + 8 ≠ UB + 112 ∧ tb + 16 ≠ UB + 112) (n4 : tb + 8 ≠ A + 24 ∧ tb + 16 ≠ A + 24) :
    ∃ t, Steps emuSignImage s 7 7 t ∧ t.pc = NAT_PC_ms_search_u + BitVec.ofNat 64 (4 * 29) ∧
      t.getReg .x8 = 1#64 ∧ t.getReg .x9 = BitVec.ofNat 64 tb ∧
      t.getReg .x21 = s.getMem (BitVec.ofNat 64 (tb + 8)) ∧
      t.getReg .x23 = s.getMem (BitVec.ofNat 64 (tb + 16)) ∧
      RegsPreserved [.x8, .x9, .x21, .x23] s t ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (A + 24) then 0#64 else if a = BitVec.ofNat 64 (UB + 112) then BitVec.ofNat 64 n else s.getMem a := by
  have hB : UB = 0x4900 := rfl
  have e1 : s.getReg .x24 + 24#64 = BitVec.ofNat 64 (A + 24) := by rw [h24]; exact (BitVec.ofNat_add ..).symm
  have sA : Steps emuSignImage s 2 2 _ := nu1_steps 65 2 neA (by decide) s hpc (by
    simp only [Result.obligs, neA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e1, av (n := A + 24) (by omega) (by omega), h27, and_true, true_and]; decide)
  have aP : (neA.res.toState s).pc = nu1P 67 := by simp only [Result.toState_pc, neA.res, E.eval]; decide
  have aR : ∀ r, (neA.res.toState s).getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have aM : ∀ a, (neA.res.toState s).getMem a = if a = BitVec.ofNat 64 (A + 24) then 0#64 else if a = BitVec.ofNat 64 (UB + 112) then BitVec.ofNat 64 n else s.getMem a := fun a => by
    rw [← e1, ← ubA, ← h27, ← h26]; rfl
  generalize neA.res.toState s = u at *
  have k : ∀ x, x < 2 ^ 64 → x ≠ A + 24 → x ≠ UB + 112 → u.getMem (BitVec.ofNat 64 x) = s.getMem (BitVec.ofNat 64 x) := fun x h0 h1 h2 => by
    rw [aM, if_neg (ofN_ne h0 (by omega) h1), if_neg (ofN_ne h0 (by omega) h2)]
  have f1 : u.getMem (u.getReg .x2 + 104#64) = BitVec.ofNat 64 tb := by
    rw [aR, h2, show BitVec.ofNat 64 F + 104#64 = BitVec.ofNat 64 (F + 104) from (BitVec.ofNat_add ..).symm, k _ (by omega) n2 n1, hm]
  have f0 : accessValid (u.getReg .x2 + 104#64) 8 = true := by
    rw [aR, h2, show BitVec.ofNat 64 F + 104#64 = BitVec.ofNat 64 (F + 104) from (BitVec.ofNat_add ..).symm]; exact av (by omega) (by omega)
  have t1 : BitVec.ofNat 64 tb + 8#64 = BitVec.ofNat 64 (tb + 8) := (BitVec.ofNat_add ..).symm
  have t2 : BitVec.ofNat 64 tb + 16#64 = BitVec.ofNat 64 (tb + 16) := (BitVec.ofNat_add ..).symm
  refine ⟨_, sA.trans (nu1_steps 67 5 neB (by decide) u aP ?_), by simp only [Result.toState_pc, neB.res, E.eval]; decide, rfl, f1, ?_, ?_,
    fun r hr => (SymState.regsPreserved (clob := [.x8, .x9, .x21, .x23]) rfl u _ r hr).trans (aR r),
    fun a => (SymState.memEq_of_nil rfl u _ a).trans (aM a)⟩
  · simp only [Result.obligs, neB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, f0, f1, t1, t2,
      av (n := tb + 8) (by omega) (by omega), av (n := tb + 16) (by omega) (by omega), and_true]
  · change u.getMem (u.getMem (u.getReg .x2 + 104#64) + 8#64) = _; rw [f1, t1, k _ (by omega) n4.1 n3.1]
  · change u.getMem (u.getMem (u.getReg .x2 + 104#64) + 16#64) = _; rw [f1, t2, k _ (by omega) n4.2 n3.2]

/-- The parity survives a pair pop. In the odd case the left member is already in a0. -/
def OfferInputs (s : MachineState) (st : Nat) : Prop :=
  s.getReg .x5 = BitVec.ofNat 64 (st % 2) ∧
    (st % 2 = 1 → s.getReg .x10 = s.getMem (BitVec.ofNat 64 (Tab.sa 1 + 16)))

/-- Native prologue (`[0..24]` + `cb_ret_bridge` on `const_run_cold` -> `nu1P 25`). -/
private theorem nStart_run {T : Tab} {U : Up} (g : GU T U) (hF_hi : VM_HI + 48 ≤ T.F)
    {β N0 n j : Nat} {tl tr : Tr} {h : HalfP} {s : MachineState}
    (hpc : s.pc = NAT_PC_u1_offers) (hInv : U1HostInv s) (inputs : OfferInputs s h.s)
    (e : Env T s) (hA : AtJ T s 1 0) (hH : HalfOK T β N0 tl tr 1 0 [] h s) (hu : UAt T U n j s)
    (x : Nat) (ps : List Nat)
    (hx : x < (if h.s % 2 = 1 then h.l else h.r).es.length)
    (w1 : s.getMem (BitVec.ofNat 64 (Tab.sa 1 + 16)) = BitVec.ofNat 64 x)
    (w2 : s.getMem (BitVec.ofNat 64 (Tab.sa 1 + 24)) = BitVec.ofNat 64 (hd1 ps))
    (w3 : Chain 32 s (T.eb (2 + h.s % 2)) ps)
    (hps : ∀ y ∈ ps, y < (if h.s % 2 = 1 then h.r else h.l).es.length) :
    GP U T.F (ptU h.s) (T.eb (2 + h.s % 2)) (if h.s % 2 = 1 then h.r else h.l).es.length ∧
    SimRun emuSignImage s (pure ()) 385 (fun t _ c =>
      c.cycles ≤ 388 ∧ c.blocks = 0 ∧ c.calls = 0 ∧
      t.pc = nu1P 25 ∧ U1HostInv t ∧
      LP U T.F (ptU h.s) (T.eb (2 + h.s % 2)) (if h.s % 2 = 1 then h.r else h.l).es.length
        (if h.s % 2 = 1 then h.r else h.l).at' ((if h.s % 2 = 1 then h.l else h.r).at' x) ps n j t ∧
      ub t 128 = BitVec.ofNat 64 x ∧
      (∀ r ∈ nU1Keep, t.getReg r = s.getReg r) ∧
      SafeMemOut (u1R0 T.F) s t ∧
      ∀ y, UB + 144 ≤ y → y < 2 ^ 24 → (y < VM_LO ∨ VM_HI ≤ y) →
        t.getMem (BitVec.ofNat 64 y) = s.getMem (BitVec.ofNat 64 y)) := by
  have hB : UB = 0x4900 := rfl
  have hs : Tab.sa 1 = 0x110020 := rfl
  have h1 := g.nums; have h2 := g.F; have h3 := g.F2; have h4 := g.hp; have h5 := g.tb
  obtain ⟨n', ⟨⟨r8, r9⟩, r24, r25⟩, -⟩ := hA
  obtain ⟨-, l1, -, -, -, l6, l7⟩ := hH.lazy
  have nl := l6.nodeZ (by decide); have nr := l7.nodeZ (by decide)
  have N2 : T.Nd 2 := ⟨by omega, by omega⟩; have N3 : T.Nd 3 := ⟨by omega, by omega⟩
  have bd : ∀ i, T.Nd i → T.eb i % 8 = 0 ∧ 0x190000 ≤ T.eb i ∧ T.eb i + 24 * T.room i ≤ MS_TAB_END ∧ T.room i < 2 ^ 16 := fun i hi => by
    obtain ⟨-, b2, b3, -⟩ := g.ok.eb i hi; obtain ⟨-, b5, b6⟩ := g.ok.cap i hi
    have := ownE (a := T.eb i + 24 * T.room i - 1) g.ok hi.2 (.inr ⟨hi, .inl ⟨by omega, by omega⟩⟩)
    exact ⟨b2, b3, by omega, b6⟩
  have b2 := bd 2 N2; have b3 := bd 3 N3
  have rl : h.l.es.length ≤ T.room 2 := nl.room; have rr : h.r.es.length ≤ T.room 3 := nr.room
  have el : ∀ y < h.l.es.length, Val s (T.eb 2 + 24 * y) (h.l.at' y) := fun y hy => (nl.ents y hy).1
  have er : ∀ y < h.r.es.length, Val s (T.eb 3 + 24 * y) (h.r.at' y) := fun y hy => (nr.ents y hy).1
  obtain ⟨EB, hEB⟩ : ∃ EB, EB = T.eb (2 + h.s % 2) := ⟨_, rfl⟩
  obtain ⟨EX, hEX⟩ : ∃ EX, EX = T.eb (3 - h.s % 2) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = if h.s % 2 = 1 then h.r else h.l := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = if h.s % 2 = 1 then h.l else h.r := ⟨_, rfl⟩
  rw [← hEB] at w3 ⊢; rw [← hS] at hps ⊢; rw [← hV] at hx ⊢
  have side : (EB % 8 = 0 ∧ 0x190000 ≤ EB ∧ EB + 24 * S.es.length ≤ MS_TAB_END ∧ S.es.length < 2 ^ 16) ∧
      (EX % 8 = 0 ∧ 0x190000 ≤ EX ∧ EX + 24 * V.es.length ≤ MS_TAB_END) ∧
      (∀ y < S.es.length, Val s (EB + 24 * y) (S.at' y)) ∧ ∀ y < V.es.length, Val s (EX + 24 * y) (V.at' y) := by
    rcases Nat.mod_two_eq_zero_or_one h.s with h0 | h0
    · simp only [h0, Nat.zero_ne_one, if_false, Nat.add_zero, Nat.sub_zero] at hEB hEX hS hV
      subst hEB hEX hS hV; exact ⟨by omega, by omega, el, er⟩
    · simp only [h0, if_true, Nat.reduceAdd, Nat.reduceSub] at hEB hEX hS hV
      subst hEB hEX hS hV; exact ⟨by omega, by omega, er, el⟩
  obtain ⟨sb, sx, vb, vx⟩ := side
  have gp : GP U T.F (ptU h.s) EB S.es.length :=
    ⟨g.up, by rcases ptU_cases h.s with h | h <;> omega, g.ok.F.1, by omega, h2, sb.1, by omega, sb.2.2.1, sb.2.2.2⟩
  refine ⟨gp, ?_⟩
  -- [0..8]: npA + optional npB
  have e16 : s.getReg .x24 + 16#64 = BitVec.ofNat 64 (Tab.sa 1 + 16) := by rw [r24]; exact (BitVec.ofNat_add ..).symm
  have sA : Steps emuSignImage s 6 6 (npA.res.toState s) :=
    nu1_steps 0 6 npA (by decide) s (hpc.trans (by decide)) (by
      simp only [Result.obligs, npA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e16,
        av (n := Tab.sa 1 + 16) (by omega) (by omega), and_true])
  have a7 : (npA.res.toState s).getReg .x7 = BitVec.ofNat 64 x := by change s.getMem (s.getReg .x24 + 16#64) = _; rw [e16, w1]
  have a10 : h.s % 2 = 1 → (npA.res.toState s).getReg .x10 = BitVec.ofNat 64 x := by
    intro hodd
    change s.getReg .x10 = _
    exact (inputs.2 hodd).trans w1
  have a5 : (npA.res.toState s).getReg .x5 = BitVec.ofNat 64 (h.s % 2) := by
    exact inputs.1
  have aP : (npA.res.toState s).pc = if h.s % 2 = 1 then nu1P 9 else nu1P 6 := by
    have : (npA.res.toState s).pc = if ((npA.res.toState s).getReg .x5 != 0#64) = true then nu1P 9 else nu1P 6 :=
      congrArg₂ (ite _) (by simp only [E.eval]; decide) (by simp only [E.eval]; decide)
    rw [this, a5]; exact if_congr (odd_ne h.s) rfl rfl
  have a27 : (npA.res.toState s).getReg .x27 = BitVec.ofNat 64 UB := by simp only [Result.toState_getReg, npA.res, RegFile.get, E.eval]
  have a11 : (npA.res.toState s).getReg .x11 = BitVec.ofNat 64 (2 ^ 64 - 1) := by simp only [Result.toState_getReg, npA.res, RegFile.get, E.eval]; decide
  have a31 : (npA.res.toState s).getReg .x31 = BitVec.ofNat 64 (UB + 32) := by simp only [Result.toState_getReg, npA.res, RegFile.get, E.eval]
  have aR : RegsPreserved [.x5, .x7, .x10, .x11, .x27, .x31] s (npA.res.toState s) := SymState.regsPreserved rfl s _
  have aM : ∀ y, (npA.res.toState s).getMem y = s.getMem y := SymState.memEq_of_nil rfl s _
  have hAB : ∃ a ka, ka ≤ 9 ∧ Steps emuSignImage s ka ka a ∧ a.pc = nu1P 9 ∧
      a.getReg .x27 = BitVec.ofNat 64 UB ∧ a.getReg .x5 = BitVec.ofNat 64 (h.s % 2) ∧
      a.getReg .x7 = BitVec.ofNat 64 x ∧
      a.getReg .x10 = BitVec.ofNat 64 (if h.s % 2 = 1 then x else 2 ^ 64 - 1) ∧
      a.getReg .x11 = BitVec.ofNat 64 (if h.s % 2 = 1 then 2 ^ 64 - 1 else x) ∧
      a.getReg .x31 = BitVec.ofNat 64 (ptU h.s) ∧
      RegsPreserved [.x5, .x7, .x10, .x11, .x27, .x31] s a ∧ ∀ y, a.getMem y = s.getMem y := by
    generalize npA.res.toState s = u at *
    by_cases ho : h.s % 2 = 1
    · simp only [ptU, if_pos ho] at aP ⊢
      exact ⟨u, 6, by decide, sA, aP, a27, a5, a7, a10 ho, a11, a31, aR, aM⟩
    · simp only [ptU, if_neg ho] at aP ⊢
      have sB : Steps emuSignImage u 3 3 _ := nu1_steps 6 3 npB (by decide) u aP (by simp [Result.obligs, npB.res, Oblig.all])
      have bR : RegsPreserved [.x10, .x11, .x31] u (npB.res.toState u) := SymState.regsPreserved rfl u _
      refine ⟨_, 9, le_rfl, sA.trans sB, by simp only [Result.toState_pc, npB.res, E.eval]; decide,
        (bR _ (by decide)).trans a27, (bR _ (by decide)).trans a5, (bR _ (by decide)).trans a7, ?_, ?_, ?_,
        fun r hr => (bR.mono (c₂ := [.x5, .x7, .x10, .x11, .x27, .x31]) (by decide) r hr).trans (aR r hr),
        fun y => (SymState.memEq_of_nil rfl u _ y).trans (aM y)⟩
      · simp only [Result.toState_getReg, npB.res, RegFile.get, E.eval]; decide
      · simp only [Result.toState_getReg, npB.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, a7]
      · simp only [Result.toState_getReg, npB.res, RegFile.get, E.eval, BinOp.eval, a27]; decide
  obtain ⟨a, ka, hka, sa, pa, a27', a5', a7', a10', a11', a31', ra, ma⟩ := hAB
  -- [9]: jal ra, NAT_PC_ms_kids + ms_kids_emu
  have sb' : Steps emuSignImage a 1 1 (npC.res.toState a) :=
    nu1_steps 9 1 npC (by decide) a pa (by simp [Result.obligs, npC.res, Oblig.all])
  set b := npC.res.toState a
  have pb : b.pc = NAT_PC_ms_kids := by simp only [b, Result.toState_pc, npC.res, E.eval]
  have b1 : b.getReg .x1 = nu1P 10 := by simp only [b, Result.toState_getReg, npC.res, RegFile.get, E.eval]; decide
  have rb : RegsPreserved [.x1] a b := SymState.regsPreserved rfl a _
  have mb : ∀ y, b.getMem y = a.getMem y := SymState.memEq_of_nil rfl a _
  have rab : ∀ r, r ∉ [Reg.x1, .x5, .x7, .x10, .x11, .x27, .x31] → b.getReg r = s.getReg r := fun r hr => by
    rw [rb.mono (c₂ := [Reg.x1, .x5, .x7, .x10, .x11, .x27, .x31]) (by decide) r hr,
      ra.mono (c₂ := [Reg.x1, .x5, .x7, .x10, .x11, .x27, .x31]) (by decide) r hr]
  have mab : ∀ y, b.getMem y = s.getMem y := fun y => (mb y).trans (ma y)
  have eb' : Env T b := ⟨(rab _ (by decide)).trans e.sp, (rab _ (by decide)).trans e.s2, (rab _ (by decide)).trans e.s3,
    (rab _ (by decide)).trans e.s4, (rab _ (by decide)).trans e.s5, (rab _ (by decide)).trans e.s6, (rab _ (by decide)).trans e.s7,
    fun d hd k hk => (mab _).trans (e.tab d hd k hk), e.inp.frame g.ok (fun _ _ _ => mab _)⟩
  obtain ⟨d, sd, d10, d11, pd, rd, md⟩ :=
    ms_kids_emu g.ok pb eb' le_rfl (by omega) ⟨(rab _ (by decide)).trans r8, (rab _ (by decide)).trans r9⟩
      ((rb _ (by decide)).trans a10') ((rb _ (by decide)).trans a11')
  rw [b1, show nu1P 10 &&& ~~~1#64 = nu1P 10 by decide] at pd
  -- [10..13]: npD + optional npE
  have hDE : ∃ f kf, kf ≤ 4 ∧ Steps emuSignImage d kf kf f ∧ f.pc = nu1P 14 ∧
      f.getReg .x25 = (if h.s % 2 = 1 then d.getReg .x11 else d.getReg .x10) ∧
      f.getReg .x10 = (if h.s % 2 = 1 then d.getReg .x10 else d.getReg .x11) ∧
      RegsPreserved [.x10, .x25] d f ∧ ∀ y, f.getMem y = d.getMem y := by
    have sD : Steps emuSignImage d 2 2 _ := nu1_steps 10 2 npD (by decide) d pd (by simp [Result.obligs, npD.res, Oblig.all])
    have d5 : d.getReg .x5 = BitVec.ofNat 64 (h.s % 2) := (rd _ (by decide)).trans ((rb _ (by decide)).trans a5')
    have dP : (npD.res.toState d).pc = if h.s % 2 = 1 then nu1P 14 else nu1P 12 := by
      have : (npD.res.toState d).pc = if (d.getReg .x5 != 0#64) = true then nu1P 14 else nu1P 12 :=
        congrArg₂ (ite _) (by simp only [E.eval]; decide) (by simp only [E.eval]; decide)
      rw [this, d5]; exact if_congr (odd_ne h.s) rfl rfl
    have d25 : (npD.res.toState d).getReg .x25 = d.getReg .x11 := by
      simp only [Result.toState_getReg, npD.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]
    have dR : RegsPreserved [.x25] d (npD.res.toState d) := SymState.regsPreserved rfl d _
    have dM : ∀ y, (npD.res.toState d).getMem y = d.getMem y := SymState.memEq_of_nil rfl d _
    generalize npD.res.toState d = u at *
    by_cases ho : h.s % 2 = 1
    · simp only [if_pos ho] at dP ⊢
      exact ⟨u, 2, by decide, sD, dP, d25, dR _ (by decide), dR.mono (by decide), dM⟩
    · simp only [if_neg ho] at dP ⊢
      have sE : Steps emuSignImage u 2 2 _ := nu1_steps 12 2 npE (by decide) u dP (by simp [Result.obligs, npE.res, Oblig.all])
      have eR : RegsPreserved [.x10, .x25] u (npE.res.toState u) := SymState.regsPreserved rfl u _
      refine ⟨_, 4, le_rfl, sD.trans sE, by simp only [Result.toState_pc, npE.res, E.eval]; decide, ?_, ?_,
        fun r hr => (eR r hr).trans (dR.mono (c₂ := [.x10, .x25]) (by decide) r hr),
        fun y => (SymState.memEq_of_nil rfl u _ y).trans (dM y)⟩
      · simp only [Result.toState_getReg, npE.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, dR .x10 (by decide)]
      · simp only [Result.toState_getReg, npE.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, dR .x11 (by decide)]
  obtain ⟨f, kf, hkf, sf, pf, f25, f10, rf, mf⟩ := hDE
  have f10' : f.getReg .x10 = BitVec.ofNat 64 (EX + 24 * x) := by
    rw [f10, d10, d11, hEX]; rcases Nat.mod_two_eq_zero_or_one h.s with h0 | h0 <;> simp [h0]
  have f25' : f.getReg .x25 + 24#64 = BitVec.ofNat 64 EB := by
    have : f.getReg .x25 = BitVec.ofNat 64 (EB + 24 * (2 ^ 64 - 1)) := by
      rw [f25, d10, d11, hEB]; rcases Nat.mod_two_eq_zero_or_one h.s with h0 | h0 <;> simp [h0]
    rw [this, BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 (24 * (2 ^ 64 - 1)) + 24#64 = 0#64 by decide, BitVec.add_zero]
  have rsf : ∀ r, r ∉ [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x25, .x27, .x28, .x29, .x31] → f.getReg r = s.getReg r := fun r hr => by
    rw [rf.mono (c₂ := [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x25, .x27, .x28, .x29, .x31]) (by decide) r hr,
      rd.mono (c₂ := [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x25, .x27, .x28, .x29, .x31]) (by decide) r hr]
    exact rab r (fun h => hr (by revert h; cases r <;> decide))
  have kaf : ∀ r ∈ [Reg.x7, .x27, .x31], f.getReg r = a.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> rw [rf _ (by decide), rd _ (by decide), rb _ (by decide)]
  have msf : ∀ y, f.getMem y = s.getMem y := fun y => by rw [mf, md, mab]
  -- [14..20]: npF (5w) + npG (2w)
  have hpcU := ptU_cases h.s
  obtain ⟨p, hp⟩ : ∃ p, p = ptU h.s := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = fixA (ptU h.s) := ⟨_, rfl⟩
  have f31 : f.getReg .x31 = BitVec.ofNat 64 p := by rw [kaf _ (by decide), a31', hp]
  have f7 : f.getReg .x7 = BitVec.ofNat 64 x := by rw [kaf _ (by decide), a7']
  have f27 : f.getReg .x27 = BitVec.ofNat 64 UB := by rw [kaf _ (by decide), a27']
  have fxor : f.getReg .x31 ^^^ 48#64 = BitVec.ofNat 64 q := by rw [f31, hp, hq]; exact ptU_xor48 h.s
  have fe1 : BitVec.ofNat 64 (EX + 24 * x) + 8#64 = BitVec.ofNat 64 (EX + 24 * x + 8) := (BitVec.ofNat_add ..).symm
  have fe2 : BitVec.ofNat 64 q + 8#64 = BitVec.ofNat 64 (q + 8) := (BitVec.ofNat_add ..).symm
  have sF : Steps emuSignImage f 5 5 (npF.res.toState f) :=
    nu1_steps 14 5 npF (by decide) f pf (by
      simp only [Result.obligs, npF.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        f10', fxor, fe1, fe2, BitVec.add_zero,
        av (n := EX + 24 * x) (by omega) (by omega), av (n := EX + 24 * x + 8) (by omega) (by omega),
        av (n := q) (by omega) (by omega), av (n := q + 8) (by omega) (by omega), and_true])
  set f1 := npF.res.toState f
  have pf1 : f1.pc = nu1P 19 := by simp only [f1, Result.toState_pc, npF.res, E.eval]; decide
  have rf1 : RegsPreserved [.x5, .x6, .x30] f f1 := SymState.regsPreserved rfl f _
  have mf1 : ∀ y, f1.getMem y = if y = BitVec.ofNat 64 (q + 8) then f.getMem (BitVec.ofNat 64 (EX + 24 * x + 8))
      else if y = BitVec.ofNat 64 q then f.getMem (BitVec.ofNat 64 (EX + 24 * x)) else f.getMem y := fun y => by
    simp only [f1, Result.toState_getMem, npF.res, memEval, Addr.eval, E.eval, BinOp.eval, f10', fxor, fe1, fe2, BitVec.add_zero]
  have f1_27 : f1.getReg .x27 = BitVec.ofNat 64 UB := (rf1 _ (by decide)).trans f27
  have sG : Steps emuSignImage f1 2 2 (npG.res.toState f1) :=
    nu1_steps 19 2 npG (by decide) f1 pf1 (by
      simp only [Result.obligs, npG.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, f1_27]; decide)
  set l := npG.res.toState f1
  have pl : l.pc = nu1P 21 := by simp only [l, Result.toState_pc, npG.res, E.eval]; decide
  have rl' : RegsPreserved [.x5, .x6, .x30] f l :=
    fun r hr => (SymState.regsPreserved (clob := []) rfl f1 _ r (by simp)).trans (rf1 r hr)
  have ml : ∀ y, l.getMem y = if y = BitVec.ofNat 64 (UB + 136) then BitVec.ofNat 64 p
      else if y = BitVec.ofNat 64 (UB + 128) then BitVec.ofNat 64 x
      else if y = BitVec.ofNat 64 (q + 8) then s.getMem (BitVec.ofNat 64 (EX + 24 * x + 8))
      else if y = BitVec.ofNat 64 q then s.getMem (BitVec.ofNat 64 (EX + 24 * x)) else s.getMem y := fun y => by
    simp only [l, Result.toState_getMem, npG.res, memEval, Addr.eval, E.eval, f1_27, ubA,
      (rf1 .x31 (by decide)).trans f31, (rf1 .x7 (by decide)).trans f7, mf1, msf]
  have l27 : l.getReg .x27 = BitVec.ofNat 64 UB := (rl' _ (by decide)).trans f27
  have msl : MemEqOutside (u1R0 T.F) s l := fun y hy => by
    simp only [u1R0, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hy
    rw [ml, if_neg, if_neg, if_neg, if_neg] <;> (rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hy; omega)
  have kl : ∀ y, y < 2 ^ 64 → (UB + 112 ≤ y ∧ y < UB + 128 ∨ UB + 144 ≤ y) → l.getMem (BitVec.ofNat 64 y) = s.getMem (BitVec.ofNat 64 y) := fun y y0 y1 => by
    rw [ml, if_neg (ofN_ne y0 (by omega) (by omega)), if_neg (ofN_ne y0 (by omega) (by omega)),
      if_neg (ofN_ne y0 (by omega) (by omega)), if_neg (ofN_ne y0 (by omega) (by omega))]
  -- [21..24]: npH (4w -> NAT_PC_vm_cb_enter)
  have l24 : l.getReg .x24 = BitVec.ofNat 64 (Tab.sa 1) := (rl' _ (by decide)).trans ((rsf _ (by decide)).trans r24)
  have le24 : l.getReg .x24 + 24#64 = BitVec.ofNat 64 (Tab.sa 1 + 24) := by rw [l24]; exact (BitVec.ofNat_add ..).symm
  have sH : Steps emuSignImage l 4 4 (npH.res.toState l) :=
    nu1_steps 21 4 npH (by decide) l pl (by
      simp only [Result.obligs, npH.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, le24, l27,
        av (n := Tab.sa 1 + 24) (by omega) (by omega), and_true, true_and]; decide)
  set o := npH.res.toState l
  have po : o.pc = NAT_PC_vm_cb_enter := by simp only [o, Result.toState_pc, npH.res, E.eval]
  have o1 : o.getReg .x1 = nu1P 25 := by simp only [o, Result.toState_getReg, npH.res, RegFile.get, E.eval]; decide
  have o5 : o.getReg .x5 = BitVec.ofNat 64 (2 ^ 64 - 1105) := by simp only [o, Result.toState_getReg, npH.res, RegFile.get, E.eval]; decide
  have o8 : o.getReg .x8 = BitVec.ofNat 64 (hd1 ps) := by
    change l.getMem (l.getReg .x24 + 24#64) = _; rw [le24, kl _ (by omega) (by omega), w2]
  have o26 : o.getReg .x26 = BitVec.ofNat 64 n := by
    change l.getMem (l.getReg .x27 + 112#64) = _; rw [l27, ubA, kl _ (by omega) (by omega)]; exact hu.n
  have ro : RegsPreserved [.x1, .x5, .x8, .x26] l o := SymState.regsPreserved rfl l _
  have mo : ∀ y, o.getMem y = l.getMem y := SymState.memEq_of_nil rfl l _
  have mso : MemEqOutside (u1R0 T.F) s o := fun y hy => (mo y).trans (msl y hy)
  have hsm_so : SafeMemOut (u1R0 T.F) s o := SafeMemOut.of_memEq mso (u1R0_safe hF_hi) hInv.cb0
  have hInv_o : U1HostInv o := hInv.keep hsm_so.2.1 hsm_so.2.2
  -- Callback into cold `u_const` via `cb_ret_bridge`
  have ht0 : 0xfd4000#64 + (o.getReg .x5 <<< 3) = 0xfce000#64 + (SG_PC_u_const <<< 1) := by rw [o5]; decide
  set g0 := cbGuestInitAt o SG_PC_u_const
  have hg0_27 : g0.getReg .x27 = BitVec.ofNat 64 UB :=
    (cbGuestInit_getReg_saved o SG_PC_u_const CB_RET_SLOT (by decide)).trans ((ro _ (by decide)).trans l27)
  have hg0_136 : ub g0 136 = BitVec.ofNat 64 p := by rw [ub, cbGuestInit_getMem, mo, ml, if_pos rfl]
  have hg0_fx : UFix U g0 := g.fix mso hu.fix
  obtain ⟨g1, hcs, hg1_pc, hg1_oc, hg1_r, hg1_m⟩ :=
    const_run_cold g0 rfl U p g.up (Or.inr (by omega)) hg0_27 hg0_fx hg0_136
  have hg1_pc' : g1.pc = CB_RET_SLOT := hg1_pc.trans (by rw [cbGuestInit_ra]; decide)
  have hhyb : HybRunAt SG_CB_REGS g0 (pure ()) 273 (fun g' _ c =>
      g'.pc = CB_RET_SLOT ∧ g' = g1 ∧ c.cycles ≤ 273 ∧ c.blocks = 0 ∧ c.calls = 0) :=
    (HybRunAt.of_cold_steps (Or.inr rfl) hcs).conseq (by decide) fun _ _ _ ⟨heq, _, hcy, hb, hca⟩ _ =>
      ⟨heq ▸ hg1_pc', heq, by omega, hb, hca⟩
  have hcb := cb_ret_bridge po ht0 hInv_o.uops hInv_o.cb0 hInv_o.s4Base hhyb
  have hpre_st : Steps emuSignImage s (ka + 1 + 12 + kf + 5 + 2 + 4) (ka + 1 + 21 + kf + 5 + 2 + 4) o :=
    ((((((sa.trans sb').trans sd).trans sf).trans sF).trans sG).trans sH)
  refine (SimRun.steps_then hpre_st hcb).conseq (by omega) ?_
  rintro t _ c ⟨c', ⟨g', c_in, ⟨hg1_eq, hc_cy, hc_b, hc_ca⟩, hst', hcy', hb', hca',
    ht_pc, ht_out, ht_keep, ht_safe, ht_vm, ht_cb0⟩, _, hceq⟩ _
  subst hg1_eq
  have hsm_ot : SafeMemOut (u1R0 T.F) o t :=
    ⟨fun w hw _ => (ht_safe w hw).trans (hg1_m w), ht_vm, ht_cb0⟩
  have hsm_st : SafeMemOut (u1R0 T.F) s t := hsm_so.trans hsm_ot
  have hInv_t : U1HostInv t := hInv_o.keep ht_vm ht_cb0
  have hmem_t : ∀ y, y < 2 ^ 24 → (y < VM_LO ∨ VM_HI ≤ y) → t.getMem (BitVec.ofNat 64 y) = l.getMem (BitVec.ofNat 64 y) := fun y hy hs' =>
    ((ht_safe _ (safeWord_nat hy hs')).trans (hg1_m _)).trans (mo _)
  have hkt : ∀ y, y < 2 ^ 24 → (y < VM_LO ∨ VM_HI ≤ y) → (UB + 112 ≤ y ∧ y < UB + 128 ∨ UB + 144 ≤ y) →
      t.getMem (BitVec.ofNat 64 y) = s.getMem (BitVec.ofNat 64 y) := fun y hy hs' hy' =>
    (hmem_t y hy hs').trans (kl y (by omega) hy')
  have ht_g0 : ∀ r ∈ cbOutRegs, r ∉ ucClob → r ∈ cbSaveRegs → t.getReg r = o.getReg r := fun r hr hnu hrs =>
    (ht_out r hr).trans ((hg1_r r hnu).trans (cbGuestInit_getReg_saved o SG_PC_u_const CB_RET_SLOT hrs))
  have ht_nU1 : ∀ r ∈ nU1Keep, t.getReg r = s.getReg r := fun r hr => by
    have hso : o.getReg r = s.getReg r := by
      have h1' : r ∉ [Reg.x1, .x5, .x8, .x26] := by revert hr; cases r <;> decide
      have h2' : r ∉ [Reg.x5, .x6, .x30] := by revert hr; cases r <;> decide
      have h3' : r ∉ [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x25, .x27, .x28, .x29, .x31] := by revert hr; cases r <;> decide
      rw [ro r h1', rl' r h2', rsf r h3']
    simp only [nU1Keep, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (ht_g0 .x2 (by decide) (by decide) (by decide)).trans hso
    · exact (ht_g0 .x18 (by decide) (by decide) (by decide)).trans hso
    · exact (ht_keep .x19 (by decide)).trans hso
    · exact (ht_g0 .x20 (by decide) (by decide) (by decide)).trans hso
    · exact (ht_keep .x22 (by decide)).trans hso
    · exact (ht_g0 .x24 (by decide) (by decide) (by decide)).trans hso
  have hoc_t : OC U p t :=
    ⟨(ht_out .x5 (by decide)).trans hg1_oc.t0, (ht_out .x10 (by decide)).trans hg1_oc.a0,
     (ht_out .x11 (by decide)).trans hg1_oc.a1, (ht_out .x12 (by decide)).trans hg1_oc.a2,
     (ht_out .x13 (by decide)).trans hg1_oc.a3, (ht_out .x14 (by decide)).trans hg1_oc.a4,
     (ht_out .x15 (by decide)).trans hg1_oc.a5, (ht_out .x16 (by decide)).trans hg1_oc.a6,
     (ht_out .x17 (by decide)).trans hg1_oc.a7, (ht_out .x9 (by decide)).trans hg1_oc.s1,
     (ht_out .x23 (by decide)).trans hg1_oc.s7, (ht_keep .x27 (by decide)).trans ((ro _ (by decide)).trans l27)⟩
  have hfix_t : UFix U t := by
    have k : ∀ n, (UB ≤ n ∧ n < UB + 16 ∨ UB + 48 ≤ n ∧ n < UB + 64 ∨ UB + 96 ≤ n ∧ n < UB + 112 ∨ 0x10000 ≤ n ∧ n < 0x110000 ∨ U.m ≤ n ∧ n < 2 ^ 24) →
        t.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n hn => by
      have hns : n < VM_LO ∨ VM_HI ≤ n := by unfold VM_LO VM_HI at *; omega
      exact hsm_st.1 _ (safeWord_nat (by omega) hns) (by
        rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [u1R0, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
    have hR := roLo; have hmm := g.up.m; have hy := g.up.y
    refine ⟨(k _ (by omega)).trans hu.fix.hd, (k _ (by omega)).trans hu.fix.tree,
      (k _ (by omega)).trans hu.fix.z6, (k _ (by omega)).trans hu.fix.z7,
      (k _ (by omega)).trans hu.fix.cr, (k _ (by omega)).trans hu.fix.m, ?_, ?_⟩
    · intro i hi; rw [← hu.fix.mt i hi, ← BitVec.ofNat_add]; exact k _ (by omega)
    · intro r hr y hy'
      have hdp : dpA U.y ≤ 0x40000 ∧ 0x10000 ≤ dpA U.y := by unfold dpA; split <;> decide
      have hv := (numU hy.2).2.2.2.2.2.2.2.2
      rw [← hu.fix.dp r hr y hy']; exact k _ (by omega)
  have hTE_lo : MS_TAB_END ≤ VM_LO := by decide
  refine ⟨by simp only [ExecCost.add, hceq] at *; omega,
    by simp only [ExecCost.add, hceq, hb', hc_b],
    by simp only [ExecCost.add, hceq, hca', hc_ca],
    ht_pc.trans (by rw [o1]; decide), hInv_t, ?_, ?_, ht_nU1, hsm_st, fun y hy1 hy2 hy3 => hkt y hy2 hy3 (.inr hy1)⟩
  · rw [← hp]
    refine ⟨hfix_t, hoc_t, (ht_nU1 .x2 (by decide)).trans e.sp,
      by rw [ht_keep .x25 (by decide), ro _ (by decide), rl' _ (by decide)]; exact f25',
      (ht_g0 .x8 (by decide) (by decide) (by decide)).trans o8,
      Chain.frameZ (n := S.es.length) (fun y hy => hkt _ (by omega) (Or.inl (by omega)) (by omega)) ps hps w3,
      ?_, ?_, (ht_keep .x26 (by decide)).trans o26,
      (hkt _ (by omega) (Or.inl (by unfold VM_LO; omega)) (by omega)).trans hu.j,
      fun y hy => ⟨(hkt _ (by omega) (Or.inl (by omega)) (by omega)).trans (vb y hy).1,
        (hkt _ (by omega) (Or.inl (by omega)) (by omega)).trans (vb y hy).2.1, (vb y hy).2.2⟩⟩
    · rw [hp, ← hq]
      refine ⟨?_, ?_, (vx x hx).2.2⟩
      · rw [hmem_t _ (by omega) (Or.inl (by unfold VM_LO; omega)), ml,
          if_neg (ofN_ne (by omega) (by omega) (by omega)), if_neg (ofN_ne (by omega) (by omega) (by omega)),
          if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl]; exact (vx x hx).1
      · rw [hmem_t _ (by omega) (Or.inl (by unfold VM_LO; omega)), ml,
          if_neg (ofN_ne (by omega) (by omega) (by omega)), if_neg (ofN_ne (by omega) (by omega) (by omega)),
          if_pos rfl]; exact (vx x hx).2.1
    · rw [ub, hmem_t _ (by omega) (Or.inl (by unfold VM_LO; omega)), ml, if_pos rfl]
  · rw [ub, hmem_t _ (by omega) (Or.inl (by unfold VM_LO; omega)), ml,
      if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl]

/-- Hybrid cycle budget per refused/accepted `u_word` callback (`20 * 9920 + 12570 + 90 = 211060`). -/
abbrev cWdHyb : Nat := 211060

/-- Loop postcondition for native `u1_offers` (`[28..67]`). -/
private def NLPost (U : Up) (F pt EB : Nat) (f : Nat → Nat × Nat) (ps : List Nat) (n j : Nat)
    (K_hit C_hit K_fail C_fail : Nat)
    (P_hit : (Nat × Nat) → BitVec 256 → MachineState → Prop)
    (s t : MachineState) (r : Option ((Nat × Nat) × BitVec 256) ⊕ (Nat × Nat)) (c : ExecCost) : Prop :=
  c.blocks = c.calls ∧ c.calls ≤ n ∧ HostVmKeep s t ∧ t.getMem SG_CB_REGS = 0#64 ∧
  match r with
  | .inr (n', j') =>
      t.pc = nu1P 65 ∧ U1HostInv t ∧ (∀ r ∈ nLoopKeep, t.getReg r = s.getReg r) ∧
      SafeMemOut (offR F pt) s t ∧ t.getReg .x26 = BitVec.ofNat 64 n' ∧ ub t 120 = BitVec.ofNat 64 j' ∧
      1 ≤ n' ∧ n' + c.calls = n ∧ c.calls = ps.length ∧ j' ≤ j ∧
      c.steps ≤ 38 * c.calls + cWdHyb * (j - j') ∧
      c.cycles ≤ 55 * c.calls + cWdHyb * (j - j') + ORACLE_QUERY_RISCV_CYCLES * c.calls
  | .inl none =>
      t.pc = SG_PC_NAT_RET ∧ t.getReg .x10 = 0#64 ∧
      t.getReg .x8 = 0xfce000#64 ∧ t.getReg .x9 = SG_VM_REGS ∧ t.getReg .x20 = SG_PC_S4_BASE ∧
      SafeMemOut (offR F pt) s t ∧
      c.cycles ≤ 6 + 55 * c.calls + cWdHyb * (j + 1) + (20 * K_fail + C_fail) + ORACLE_QUERY_RISCV_CYCLES * c.calls
  | .inl (some (p, a)) =>
      t.pc = SG_PC_NAT_RET ∧
      t.getReg .x8 = 0xfce000#64 ∧ t.getReg .x9 = SG_VM_REGS ∧ t.getReg .x20 = SG_PC_S4_BASE ∧
      (∃ g_end, P_hit p a g_end ∧ t.getReg .x10 = g_end.getReg .x10 ∧
        ∀ w : Word, SafeWord w → t.getMem w = g_end.getMem w) ∧
      c.cycles ≤ 55 * c.calls + cWdHyb * (j + 1) + C_hit + ORACLE_QUERY_RISCV_CYCLES * c.calls

private theorem lp_out_safe {U : Up} {F pt EB N : Nat} (g : GP U F pt EB N) (hF_hi : VM_HI + 48 ≤ F)
    {s t : MachineState} (hm : SafeMemOut (offR F pt) s t) (a : Nat)
    (ha : (UB + 128 ≤ a ∧ a < F - 48 ∨ fixA pt ≤ a ∧ a < fixA pt + 16))
    (hsa : a < VM_LO ∨ VM_HI ≤ a) :
    t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
  have hB : UB = 0x4900 := rfl
  have h1 := g.F2; have h2 := roLo; have h3 := g.up.m; have h4 := g.up.y; have h5 := g.F1; have h6 := tabE
  have hfa : fixA pt = UB + 16 ∧ pt = UB + 32 ∨ fixA pt = UB + 32 ∧ pt = UB + 16 := by
    rcases g.pt with h | h <;> rw [h]
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
  refine hm.1 _ (safeWord_nat (by omega) hsa) ?_
  rw [bv_ofNat_toNat_of_lt (by omega)]
  simp only [offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega

private theorem ufix_frame_safe {U : Up} {F pt : Nat} {s t : MachineState} (hU : UpOK U)
    (h : UFix U s) (hp : pt = UB + 16 ∨ pt = UB + 32) (hF : MS_TAB_END + 48 ≤ F) (hF2 : F + 144 ≤ U.m)
    (hF_hi : VM_HI + 48 ≤ F) (hm : SafeMemOut (offR F pt) s t) : UFix U t := by
  have hB : UB = 0x4900 := rfl
  have hE := tabE; have hR := roLo; have hy := hU.y; have hmm := hU.m
  have g : ∀ n, (n < 0x1260 ∨ UB ≤ n ∧ n < UB + 16 ∨ UB + 48 ≤ n ∧ n < UB + 64 ∨ UB + 96 ≤ n ∧ n < UB + 120 ∨ 0x10000 ≤ n ∧ n < 0x200000 ∨ U.m ≤ n ∧ n < 2 ^ 24) →
      t.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n hn => by
    have hns : n < VM_LO ∨ VM_HI ≤ n := by unfold VM_LO VM_HI at *; omega
    exact hm.1 _ (safeWord_nat (by omega) hns) (by
      rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
  refine ⟨(g _ (by omega)).trans h.hd, (g _ (by omega)).trans h.tree, (g _ (by omega)).trans h.z6,
    (g _ (by omega)).trans h.z7, (g _ (by omega)).trans h.cr, (g _ (by omega)).trans h.m, ?_, ?_⟩
  · intro i hi; rw [← h.mt i hi, ← BitVec.ofNat_add]; exact g _ (by omega)
  · intro k hk x hx
    have h1 : dpA U.y ≤ 0x40000 ∧ 0x10000 ≤ dpA U.y := by unfold dpA; split <;> decide
    have h2 := (numU hy.2).2.2.2.2.2.2.2.2
    rw [← h.dp k hk x hx]; exact g _ (by omega)

private theorem lp_next_safe {U : Up} {F pt EB N : Nat} {P : Nat → Node} {v : Node}
    (g : GP U F pt EB N) (hF_hi : VM_HI + 48 ≤ F) {x : Nat} {ps : List Nat} {n j n' j' : Nat}
    {s t : MachineState} (h : LP U F pt EB N P v (x :: ps) n j s) (hx : ∀ y ∈ x :: ps, y < N)
    (hr : ∀ r ∈ nLoopKeep, t.getReg r = s.getReg r) (h8 : t.getReg .x8 = BitVec.ofNat 64 (fld 32 s EB x))
    (hm : SafeMemOut (offR F pt) s t) (oc : OC U pt t)
    (hn : t.getReg .x26 = BitVec.ofNat 64 n') (hj : ub t 120 = BitVec.ofNat 64 j') :
    LP U F pt EB N P v ps n' j' t := by
  have hB : UB = 0x4900 := rfl
  have g1 := g.E1; have g2 := g.E2; have g3 := g.F1; have g4 := g.F2
  have hTE_lo : MS_TAB_END ≤ VM_LO := by decide
  have hfx_lo : fixA pt + 16 ≤ VM_LO := by rcases g.pt with h' | h' <;> rw [h'] <;> decide
  have o := lp_out_safe g hF_hi hm
  refine ⟨ufix_frame_safe g.up h.fix g.pt g.F1 g.F2 hF_hi hm, oc,
    (hr .x2 (by decide)).trans h.sp, by rw [hr .x25 (by decide)]; exact h.s9, by rw [h8, h.ch.1],
    Chain.frameZ (n := N) (fun y hy => o _ (by omega) (Or.inl (by omega))) ps (fun y hy => hx y (by simp [hy])) h.ch.2,
    ⟨(o _ (by omega) (Or.inl (by omega))).trans h.fx.1,
     (o _ (by omega) (Or.inl (by omega))).trans h.fx.2.1, h.fx.2.2⟩,
    (o (UB + 136) (by have := tabE; omega) (Or.inl (by unfold VM_LO; omega))).trans h.pt, hn, hj,
    fun y hy => ⟨(o _ (by omega) (Or.inl (by omega))).trans (h.vs y hy).1,
      (o _ (by omega) (Or.inl (by omega))).trans (h.vs y hy).2.1, (h.vs y hy).2.2⟩⟩

private theorem nLoop_bud_steps {L j j1 : Nat} (hj : j1 ≤ j) (X : Nat) :
    (38 * L + cWdHyb * (j1 + 1) + X) + (38 + cWdHyb * (j - j1)) ≤ 38 * (L + 1) + cWdHyb * (j + 1) + X := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_sub_cancel_left]
  have e : cWdHyb * (j1 + d + 1) = cWdHyb * (j1 + 1) + cWdHyb * d := by ring
  rw [e]; omega

private theorem simBind {s : MachineState} {α β : Type}
    {i₁ : OracleComp HashSpec α} {i₂ : α → OracleComp HashSpec β} {m₁ m₂ : Nat}
    {P₁ : MachineState → α → ExecCost → Prop} {Q : MachineState → β → ExecCost → Prop}
    (h₁ : SimRun emuSignImage s i₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ → SimRun emuSignImage t (i₂ a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) :
    SimRun emuSignImage s (i₁ >>= i₂) (m₁ + m₂) Q :=
  (SimRun.bind h₁ h₂).conseq le_rfl fun _ _ _ ⟨_, _, _, _, _, _, hq, _, hceq⟩ _ => hceq ▸ hq

private theorem nLoop_run {U : Up} {F pt EB N : Nat} {P : Nat → Node} {v : Node}
    (g : GP U F pt EB N) (hF_hi : VM_HI + 48 ≤ F)
    {c : Ctx} {k : Nat} {l r : PSt} {f : Nat → Nat × Nat}
    (hq : ∀ x < N, c.ask k 0 0 (l.at' (f x).1) (r.at' (f x).2) = msgQ U pt v (P x))
    {K_hit C_hit K_fail C_fail : Nat}
    {P_hit : (Nat × Nat) → BitVec 256 → MachineState → Prop}
    (s0 : MachineState) (ps0 : List Nat)
    (hHit : ∀ (x : Nat) (a : BitVec 256) (ds : List Nat) (g_hit : MachineState),
      x < N → x ∈ ps0 → decodeHWotsTarget U.y U.cr a = some ds → skipOK U.y ds = true →
      g_hit.pc = SG_PC_u_hit →
      g_hit.getReg .x21 = BitVec.ofNat 64 (EB + 24 * x) →
      (∀ reg ∈ nLoopKeep, g_hit.getReg reg = s0.getReg reg) →
      (∀ w : Word, SafeWord w → (∀ rng ∈ offR F pt, w.toNat < rng.1 ∨ rng.2 ≤ w.toNat) → g_hit.getMem w = s0.getMem w) →
      WDigs g_hit ds (htL U.y) →
      HybRunAt SG_CB_REGS g_hit (pure ()) K_hit (fun g_end _ c =>
        c.cycles ≤ C_hit ∧ c.blocks = 0 ∧ c.calls = 0 ∧ g_end.pc = SG_CB_EXIT_PC ∧ P_hit (f x) a g_end))
    (hFail : ∀ (g_fail : MachineState),
      g_fail.pc = ufP →
      g_fail.getReg .x2 = BitVec.ofNat 64 F →
      (∀ w : Word, SafeWord w → (∀ rng ∈ offR F pt, w.toNat < rng.1 ∨ rng.2 ≤ w.toNat) → g_fail.getMem w = s0.getMem w) →
      ∃ g_end kf cf, kf ≤ K_fail ∧ cf ≤ C_fail ∧ ColdSteps g_fail kf cf g_end ∧
        g_end.pc = SG_CB_EXIT_PC ∧ g_end.getReg .x10 = 0#64 ∧ ∀ w, g_end.getMem w = g_fail.getMem w) :
    ∀ (ps : List Nat) (n j : Nat) (s : MachineState),
      ps ≠ [] → s.pc = nu1P 25 → U1HostInv s →
      (∀ reg ∈ nLoopKeep, s.getReg reg = s0.getReg reg) →
      SafeMemOut (offR F pt) s0 s →
      LP U F pt EB N P v ps n j s → (∀ x ∈ ps, x < N) → (∀ x ∈ ps, x ∈ ps0) → 1 ≤ n → n < 2 ^ 32 → j < 2 ^ 32 →
      SimRun emuSignImage s (offP c (accU (skipOK U.y) U.y U.cr) k l r (ps.map f) n j)
        (38 * ps.length + cWdHyb * (j + 1) + max K_hit (21 * K_fail) + 10)
        (NLPost U F pt EB f ps n j K_hit C_hit K_fail C_fail P_hit s)
  | [], _, _, _, h, _, _, _, _, _, _, _, _, _, _ => absurd rfl h
  | x :: ps, 0, _, _, _, _, _, _, _, _, _, _, h, _, _ => by omega
  | x :: ps, n + 1, j, s, _, hpc, hInv, hr0, hsm_s0, h, hx, hx0, _, hn, hj => by
    have g1 := g.E1; have g2 := g.E2; have g3 := g.F1; have g4 := g.F2; have g5 := g.E8; have g6 := g.N1
    have hM := roLo
    have hTE : MS_TAB_END ≤ 2 ^ 24 := by decide
    have hTE_lo : MS_TAB_END ≤ VM_LO := by decide
    have hB : UB = 0x4900 := rfl
    have x1 := hx x (by simp)
    have hpt_al : pt % 8 = 0 ∧ pt + 16 ≤ 2 ^ 24 := by rcases g.pt with h' | h' <;> rw [h'] <;> decide
    obtain ⟨u, su, pu, u21, u8, u26, ru, mu⟩ := nlPre_run s hpc EB x pt h.s9 h.s0 h.oc.a6 (by omega) (by omega) hpt_al
    have hu_n : u.getReg .x26 = BitVec.ofNat 64 n := by rw [u26, h.n, ofN_dec]
    have hmu_out : MemEqOutside (offR F pt) s u := fun y hy => by
      simp only [offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hy
      rw [mu, if_neg, if_neg] <;> (rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hy; omega)
    have hsm_su : SafeMemOut (offR F pt) s u := SafeMemOut.of_memEq hmu_out (offR_safe g.pt hF_hi) hInv.cb0
    have hInv_u : U1HostInv u := hInv.keep hsm_su.2.1 hsm_su.2.2
    have hfix_u : UFix U u := h.fix.frame g.up g.pt g.F1 g.F2 hmu_out
    have hoc_u : OC U pt u :=
      ⟨(ru _ (by decide)).trans h.oc.t0, (ru _ (by decide)).trans h.oc.a0, (ru _ (by decide)).trans h.oc.a1,
       (ru _ (by decide)).trans h.oc.a2, (ru _ (by decide)).trans h.oc.a3, (ru _ (by decide)).trans h.oc.a4,
       (ru _ (by decide)).trans h.oc.a5, (ru _ (by decide)).trans h.oc.a6, (ru _ (by decide)).trans h.oc.a7,
       (ru _ (by decide)).trans h.oc.s1, (ru _ (by decide)).trans h.oc.s7, (ru _ (by decide)).trans h.oc.s11⟩
    have hfx_u : Val u (fixA pt) v := by
      have o := lp_out g hmu_out
      exact ⟨(o _ (by omega)).trans h.fx.1, (o _ (by omega)).trans h.fx.2.1, h.fx.2.2⟩
    have hv_u : Val u pt (P x) := by
      have hne : BitVec.ofNat 64 pt ≠ BitVec.ofNat 64 (pt + 8) := ofN_ne (by omega) (by omega) (by omega)
      exact ⟨by rw [mu, if_neg hne, if_pos rfl]; exact (h.vs x x1).1,
        by rw [mu, if_pos rfl]; exact (h.vs x x1).2.1, (h.vs x x1).2.2⟩
    -- Native ECALL at `nu1P 34`
    have hf : fetch emuSignImage u = some (.base .ECALL) :=
      (CodeAt.fetch_at codeAt_NAT_u1_offers 34 0x00000073#32 rfl u pu).trans decode_ecall
    have hv_hash : hashArgumentsValid u = true :=
      hashArgumentsValid_of u (BitVec.ofNat 64 UB) (BitVec.ofNat 64 (UB + 64)) 1 hoc_u.a0 hoc_u.a1 hoc_u.a2 le_rfl
        (by decide) (by decide) (by decide) (by decide)
    have hq_u : hashInput u = msgQ U pt v (P x) :=
      msg_input u U pt v (P x) g.up hfix_u g.pt hoc_u.a0 hoc_u.a1 hv_u hfx_u
    -- Continuation after reaching `nu1P 63` (from either miss or refused `u_word`)
    have hfin : ∀ (t : MachineState) (j1 : Nat) (c_pre : ExecCost),
        t.pc = nu1P 63 → U1HostInv t →
        (∀ reg ∈ nLoopKeep, t.getReg reg = s.getReg reg) →
        SafeMemOut (offR F pt) s t →
        OC U pt t → t.getReg .x8 = BitVec.ofNat 64 (fld 32 s EB x) →
        t.getReg .x26 = BitVec.ofNat 64 n → ub t 120 = BitVec.ofNat 64 j1 →
        j1 ≤ j → c_pre.blocks = 1 → c_pre.calls = 1 →
        c_pre.steps ≤ 36 + cWdHyb * (j - j1) →
        c_pre.cycles ≤ 53 + cWdHyb * (j - j1) + ORACLE_QUERY_RISCV_CYCLES →
        SimRun emuSignImage t
          (if (n + 1 == 1) = true then pure (.inl none) else offP c (accU (skipOK U.y) U.y U.cr) k l r (ps.map f) (n + 1 - 1) j1)
          (38 * ps.length + cWdHyb * (j1 + 1) + max K_hit (21 * K_fail) + 12)
          (fun t' r' c_post => NLPost U F pt EB f (x :: ps) (n + 1) j K_hit C_hit K_fail C_fail P_hit s t' r' (c_pre.add c_post)) :=
      fun t j1 c_pre pt' hInv_t r_st hsm_st oc_t t8 t26 tj hj1 hcb1 hcc1 hst_p hcy_p => by
        have hps : ∀ y ∈ ps, y < 2 ^ 16 := fun y hy => (hx y (by simp [hy])).trans g6
        have t8' : t.getReg .x8 = BitVec.ofNat 64 (hd1 ps) := by rw [t8, h.ch.1]
        obtain ⟨w, kw, hkw, sw, pw, rw', mw⟩ :=
          nlB_run t pt' n (hd1 ps) (by omega) (lt_of_le_of_lt (chain_hd hps) (by decide)) t26 t8'
        have hsm_sw : SafeMemOut (offR F pt) s w := hsm_st.trans (SafeMemOut.of_eq mw hInv_t.cb0)
        have hInv_w : U1HostInv w := hInv.keep hsm_sw.2.1 hsm_sw.2.2
        have r_sw : ∀ reg ∈ nLoopKeep, w.getReg reg = s.getReg reg := fun reg hreg => (rw' reg).trans (r_st reg hreg)
        by_cases n0 : n = 0
        · rw [if_pos n0] at pw
          rw [if_pos (by simp [n0])]
          obtain ⟨z, sz, pz, z10, z8, z9, z20, mz⟩ := nFail_run w pw
          have hsm_sz : SafeMemOut (offR F pt) s z := hsm_sw.trans (SafeMemOut.of_eq mz hInv_w.cb0)
          refine (SimRun.of_steps_val (Sum.inl none : Option ((Nat × Nat) × BitVec 256) ⊕ (Nat × Nat)) (sw.trans sz)).conseq (by omega) ?_
          rintro _ _ _ ⟨rfl, rfl, hc_eq⟩ _
          refine ⟨by simp [ExecCost.add, hc_eq, hcb1, hcc1], by simp [ExecCost.add, hc_eq, hcc1], hsm_sz.2.1, hsm_sz.2.2,
            pz, z10, z8, z9.trans hInv_w.vmRegs, z20.trans hInv_w.s4Base, hsm_sz, ?_⟩
          have hmul : cWdHyb * (j - j1) ≤ cWdHyb * (j + 1) := Nat.mul_le_mul_left _ (by omega)
          simp only [ExecCost.add, hc_eq, hcc1, Nat.add_zero, Nat.mul_one]; omega
        · rw [if_neg n0] at pw
          rw [if_neg (by simp [n0]), Nat.add_sub_cancel]
          have ocw : OC U pt w :=
            ⟨(rw' _).trans oc_t.t0, (rw' _).trans oc_t.a0, (rw' _).trans oc_t.a1, (rw' _).trans oc_t.a2,
             (rw' _).trans oc_t.a3, (rw' _).trans oc_t.a4, (rw' _).trans oc_t.a5, (rw' _).trans oc_t.a6,
             (rw' _).trans oc_t.a7, (rw' _).trans oc_t.s1, (rw' _).trans oc_t.s7, (rw' _).trans oc_t.s11⟩
          by_cases e : ps = []
          · subst e
            rw [if_pos (by rfl)] at pw
            simp only [List.map_nil, offP]
            refine (SimRun.of_steps_val (Sum.inr (n, j1) : Option ((Nat × Nat) × BitVec 256) ⊕ (Nat × Nat)) sw).conseq (by omega) ?_
            rintro _ _ _ ⟨rfl, rfl, hc_eq⟩ _
            refine ⟨by simp [ExecCost.add, hc_eq, hcb1, hcc1], by simp [ExecCost.add, hc_eq, hcc1],
              hsm_sw.2.1, hsm_sw.2.2, pw, hInv_w, r_sw, hsm_sw, (rw' _).trans t26, (mw _).trans tj,
              by omega, by simp [ExecCost.add, hc_eq, hcc1], by simp [ExecCost.add, hc_eq, hcc1], hj1,
              by simp only [ExecCost.add, hc_eq, hcc1, Nat.add_zero, Nat.mul_one]; omega,
              by simp only [ExecCost.add, hc_eq, hcc1, Nat.add_zero, Nat.mul_one]; omega⟩
          · rw [if_neg (by cases ps with | nil => exact absurd rfl e | cons y l => simp [hd1])] at pw
            have hl := lp_next_safe g hF_hi h hx r_sw ((rw' _).trans t8) hsm_sw ocw ((rw' _).trans t26) ((mw _).trans tj)
            have hrec := nLoop_run g hF_hi hq s0 ps0 hHit hFail ps n j1 w e pw hInv_w
              (fun reg hreg => (r_sw reg hreg).trans (hr0 reg hreg)) (hsm_s0.trans hsm_sw) hl
              (fun y hy => hx y (by simp [hy])) (fun y hy => hx0 y (by simp [hy])) (by omega) (by omega) (by omega)
            refine (SimRun.steps_then sw hrec).conseq (by omega) ?_
            rintro t' r' c2 ⟨c', ⟨hb2, hc2, hvm2, hcb2, hrest⟩, _, hc2eq⟩ _
            have hsm_tot : HostVmKeep s t' := hsm_sw.2.1.trans hvm2
            have hcall_eq : (c_pre.add c2).calls = 1 + c'.calls := by simp [ExecCost.add, hc2eq, hcc1]
            refine ⟨by simp [ExecCost.add, hc2eq, hcb1, hcc1, hb2], by omega, hsm_tot, hcb2, ?_⟩
            rcases r' with (_ | ⟨p, a⟩) | ⟨n', j'⟩
            · obtain ⟨h1', h2', h3', h4', h5', hsm2, hcy2⟩ := hrest
              refine ⟨h1', h2', h3', h4', h5', hsm_sw.trans hsm2, ?_⟩
              have hmul : cWdHyb * (j - j1) + cWdHyb * (j1 + 1) = cWdHyb * (j + 1) := by
                rw [← Nat.mul_add]; congr 1; omega
              simp only [ExecCost.add, hc2eq, hcc1, Nat.mul_add, Nat.mul_one] at *; omega
            · obtain ⟨h1', h2', h3', h4', hge, hcy2⟩ := hrest
              refine ⟨h1', h2', h3', h4', hge, ?_⟩
              have hmul : cWdHyb * (j - j1) + cWdHyb * (j1 + 1) = cWdHyb * (j + 1) := by
                rw [← Nat.mul_add]; congr 1; omega
              simp only [ExecCost.add, hc2eq, hcc1, Nat.mul_add, Nat.mul_one] at *; omega
            · obtain ⟨h1', h2', hr2, hsm2, h26', hj', hn1', hnm', hml', hjj', hst2, hcy2⟩ := hrest
              refine ⟨h1', h2', fun reg hreg => (hr2 reg hreg).trans (r_sw reg hreg), hsm_sw.trans hsm2,
                h26', hj', hn1', by omega, by simp [hcall_eq, hml']; omega, by omega, ?_, ?_⟩
              · have hmul : cWdHyb * (j - j1) + cWdHyb * (j1 - j') = cWdHyb * (j - j') := by
                  rw [← Nat.mul_add]; congr 1; omega
                simp only [ExecCost.add, hc2eq, hcc1, Nat.mul_add, Nat.mul_one] at *; omega
              · have hmul : cWdHyb * (j - j1) + cWdHyb * (j1 - j') = cWdHyb * (j - j') := by
                  rw [← Nat.mul_add]; congr 1; omega
                simp only [ExecCost.add, hc2eq, hcc1, Nat.mul_add, Nat.mul_one] at *; omega
    -- Run `[28..36]` -> `[37] ECALL` -> `[38..63]` -> branch on hit/miss
    simp only [List.map_cons, offP, hq x x1]
    have hq_blk : (msgQ U pt v (P x)).blocks = 1 := by rcases g.pt with h' | h' <;> rw [h'] <;> rfl
    have hstep1 := SimRun.steps_then su (SimRun.of_hash hf hoc_u.t0 hv_hash hq_u)
    refine (SimRun.bind hstep1 (m₂ := 38 * ps.length + cWdHyb * (j + 1) + max K_hit (21 * K_fail) + 38)
      (P₂ := fun _ _ c_ec t' r' c_post => NLPost U F pt EB f (x :: ps) (n + 1) j K_hit C_hit K_fail C_fail P_hit s t' r' (c_ec.add c_post))
      fun v_ec ans c_ec ⟨c_h, ⟨hv_eq, hch_eq⟩, _, hc_ec_eq⟩ _ => ?_).conseq (by simp only [List.length_cons]; omega)
      (fun _ _ _ ⟨_, _, _, _, _, _, hP2, _, hceq⟩ _ => hceq ▸ hP2)
    subst hv_eq
    have hw_pc : (writeHash u ans).pc = nu1P 35 := by rw [writeHash_pc, pu]; decide
    have hw_reg : ∀ reg, (writeHash u ans).getReg reg = u.getReg reg := fun reg => writeHash_getReg u ans reg
    have hw_mem_out : MemEqOutside (offR F pt) u (writeHash u ans) := fun y hy => by
      simp only [offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hy
      have hne : ∀ k < 4, y ≠ BitVec.ofNat 64 (UB + 64) + BitVec.ofNat 64 (8 * k) := fun k hk eq => by
        rw [eq, ← BitVec.ofNat_add, bv_ofNat_toNat_of_lt (by omega)] at hy; omega
      rw [← hoc_u.a2] at hne
      exact writeHash_getMem_ne u ans y (by simpa using hne 0 (by decide)) (hne 1 (by decide)) (hne 2 (by decide)) (hne 3 (by decide))
    have hsm_sw0 : SafeMemOut (offR F pt) s (writeHash u ans) :=
      hsm_su.trans (SafeMemOut.of_memEq hw_mem_out (offR_safe g.pt hF_hi) hInv_u.cb0)
    have hInv_w0 : U1HostInv (writeHash u ans) := hInv_u.keep (SafeMemOut.of_memEq hw_mem_out (offR_safe g.pt hF_hi) hInv_u.cb0).2.1 (SafeMemOut.of_memEq hw_mem_out (offR_safe g.pt hF_hi) hInv_u.cb0).2.2
    have hww := writeHash_getMem_words u ans
    rw [hoc_u.a2, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at hww
    obtain ⟨d, kd, cd, hkd, hcd, sd, pd, hq_lt, d30, d28, d29, rd, md⟩ :=
      nDiv_run (writeHash u ans) hw_pc U.y (UB + 64) _ _ _ (by rw [hw_reg]; exact hoc_u.a2) (by decide)
        hww.1 hww.2.1 hww.2.2.1 (by rw [hw_reg]; exact hoc_u.a3) (by rw [hw_reg]; exact hoc_u.a4) (by rw [hw_reg]; exact hoc_u.a5)
    have hX : (ans.extractLsb' 0 64).toNat + (ans.extractLsb' 64 64).toNat * 2 ^ 64 +
        ((ans.extractLsb' 128 64).toNat % 2 ^ 16) * 2 ^ 128 = hWotsX ans := (xWords ans).symm
    rw [hX] at hq_lt d30 d28 d29
    obtain ⟨_, _, _, _, hT0, hT64, hlim64, hNpos, _⟩ := numU g.up.y.2
    have hcr64 : U.cr < 2 ^ 64 := g.up.cr
    obtain ⟨e_st, ke, ce, hke, hce, se, pe, re, me⟩ :=
      nTest_run d pd (hWotsX ans / N_HTX U.y) (K_HIT_144 * htCarryT U.y) (htCarryT U.y) U.cr
        hq_lt hlim64 ⟨hT0, hT64⟩ hcr64 d30 ((rd _ (by decide)).trans (by rw [hw_reg]; exact hoc_u.s1))
        ((rd _ (by decide)).trans (by rw [hw_reg]; exact hoc_u.s7)) ((rd _ (by decide)).trans (by rw [hw_reg]; exact hoc_u.a7))
    have hse_reg : ∀ reg, reg ∉ [Reg.x6, .x7, .x8, .x21, .x26, .x28, .x29, .x30, .x31] → e_st.getReg reg = s.getReg reg := fun reg hreg => by
      rw [re reg (fun h => hreg (by revert h; cases reg <;> decide)),
        rd reg (fun h => hreg (by revert h; cases reg <;> decide)),
        hw_reg, ru reg (fun h => hreg (by revert h; cases reg <;> decide))]
    have hse_mem : SafeMemOut (offR F pt) s e_st :=
      hsm_sw0.trans ((SafeMemOut.of_eq md hInv_w0.cb0).trans (SafeMemOut.of_eq me (by rw [md]; exact hInv_w0.cb0)))
    have hInv_e : U1HostInv e_st := hInv.keep hse_mem.2.1 hse_mem.2.2
    have he_oc : OC U pt e_st :=
      ⟨(hse_reg _ (by decide)).trans h.oc.t0, (hse_reg _ (by decide)).trans h.oc.a0, (hse_reg _ (by decide)).trans h.oc.a1,
       (hse_reg _ (by decide)).trans h.oc.a2, (hse_reg _ (by decide)).trans h.oc.a3, (hse_reg _ (by decide)).trans h.oc.a4,
       (hse_reg _ (by decide)).trans h.oc.a5, (hse_reg _ (by decide)).trans h.oc.a6, (hse_reg _ (by decide)).trans h.oc.a7,
       (hse_reg _ (by decide)).trans h.oc.s1, (hse_reg _ (by decide)).trans h.oc.s7, (hse_reg _ (by decide)).trans h.oc.s11⟩
    have he_8 : e_st.getReg .x8 = BitVec.ofNat 64 (fld 32 s EB x) :=
      (re _ (by decide)).trans ((rd _ (by decide)).trans ((hw_reg _).trans u8))
    have he_21 : e_st.getReg .x21 = BitVec.ofNat 64 (EB + 24 * x) :=
      (re _ (by decide)).trans ((rd _ (by decide)).trans ((hw_reg _).trans u21))
    have he_26 : e_st.getReg .x26 = BitVec.ofNat 64 n :=
      (re _ (by decide)).trans ((rd _ (by decide)).trans ((hw_reg _).trans hu_n))
    have he_j : ub e_st 120 = BitVec.ofNat 64 j := by
      unfold ub
      rw [me, md, writeHash_getMem_ne u ans _ (by rw [hoc_u.a2]; decide) (by rw [hoc_u.a2]; decide)
        (by rw [hoc_u.a2]; decide) (by rw [hoc_u.a2]; decide), mu,
        if_neg (by rcases g.pt with h' | h' <;> rw [h'] <;> decide),
        if_neg (by rcases g.pt with h' | h' <;> rw [h'] <;> decide)]
      exact h.j
    have hdec := decodeU U.y U.cr ans
    by_cases hhit : hWotsX ans / N_HTX U.y < K_HIT_144 * htCarryT U.y ∧ hWotsX ans / N_HTX U.y % htCarryT U.y = U.cr
    · -- HIT: `decodeHWotsTarget U.y U.cr ans = some (unrankWots U.y rk)`
      rw [if_pos hhit] at pe hdec
      obtain ⟨a1, a2⟩ := accU_some (ok := skipOK U.y) hdec j
      rw [a1]
      set rk := hWotsX ans % N_HTX U.y
      have hrk_lt : rk < N_HTX U.y := Nat.mod_lt _ hNpos
      -- [61..62]: noW -> NAT_PC_vm_cb_enter
      have sw_cb : Steps emuSignImage e_st 2 2 (noW.res.toState e_st) :=
        nu1_steps 61 2 noW (by decide) e_st pe (by simp [Result.obligs, noW.res, Oblig.all])
      set w_cb := noW.res.toState e_st
      have pw_cb : w_cb.pc = NAT_PC_vm_cb_enter := by simp only [w_cb, Result.toState_pc, noW.res, E.eval]
      have w1_cb : w_cb.getReg .x1 = nu1P 63 := by simp only [w_cb, Result.toState_getReg, noW.res, RegFile.get, E.eval]; decide
      have w5_cb : w_cb.getReg .x5 = 851#64 := by simp only [w_cb, Result.toState_getReg, noW.res, RegFile.get, E.eval]
      have rw_cb : RegsPreserved [.x1, .x5] e_st w_cb := SymState.regsPreserved rfl e_st _
      have mw_cb : ∀ y, w_cb.getMem y = e_st.getMem y := SymState.memEq_of_nil rfl e_st _
      have hsm_swcb : SafeMemOut (offR F pt) s w_cb := hse_mem.trans (SafeMemOut.of_eq mw_cb hInv_e.cb0)
      have hInv_wcb : U1HostInv w_cb := hInv.keep hsm_swcb.2.1 hsm_swcb.2.2
      have ht0_w : 0xfd4000#64 + (w_cb.getReg .x5 <<< 3) = 0xfce000#64 + (uwP 0 <<< 1) := by rw [w5_cb]; decide
      -- Cold `word_run_cold` on `g0 := cbGuestInitAt w_cb (uwP 0)`
      set g0 := cbGuestInitAt w_cb (uwP 0)
      have hg0_2 : g0.getReg .x2 = BitVec.ofNat 64 F :=
        (cbGuestInit_getReg_saved w_cb _ _ (by decide)).trans ((rw_cb _ (by decide)).trans ((hse_reg _ (by decide)).trans h.sp))
      have hg0_27 : g0.getReg .x27 = BitVec.ofNat 64 UB :=
        (cbGuestInit_getReg_saved w_cb _ _ (by decide)).trans ((rw_cb _ (by decide)).trans he_oc.s11)
      have hg0_28 : g0.getReg .x28 = BitVec.ofNat 64 rk := by
        rw [cbGuestInit_getReg_saved w_cb _ _ (by decide), rw_cb _ (by decide), re _ (by decide), d28]
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
      have hg0_29 : g0.getReg .x29 = BitVec.ofNat 64 (rk / 2 ^ 64) :=
        (cbGuestInit_getReg_saved w_cb _ _ (by decide)).trans ((rw_cb _ (by decide)).trans ((re _ (by decide)).trans d29))
      have hg0_9 : g0.getReg .x9 = BitVec.ofNat 64 (K_HIT_144 * htCarryT U.y) :=
        (cbGuestInit_getReg_saved w_cb _ _ (by decide)).trans ((rw_cb _ (by decide)).trans he_oc.s1)
      have hg0_23 : g0.getReg .x23 = BitVec.ofNat 64 (htCarryT U.y) :=
        (cbGuestInit_getReg_saved w_cb _ _ (by decide)).trans ((rw_cb _ (by decide)).trans he_oc.s7)
      have hg0_136 : ub g0 136 = BitVec.ofNat 64 pt := by
        rw [ub, cbGuestInit_getMem, mw_cb]; exact (lp_out_safe g hF_hi hse_mem (UB + 136) (by have := tabE; omega) (Or.inl (by unfold VM_LO; omega))).trans h.pt
      have hg0_120 : ub g0 120 = BitVec.ofNat 64 j := by rw [ub, cbGuestInit_getMem, mw_cb]; exact he_j
      have hg0_fx : UFix U g0 := ufix_frame_safe g.up h.fix g.pt g.F1 g.F2 hF_hi hsm_swcb
      obtain ⟨g1, kw, cw, hkw, hcw, hcs_w, rg1, mg1, hcase_w⟩ :=
        word_run_cold g0 rfl U F pt rk j g.up hg0_fx g.pt hg0_2 g.F8 g.F1 g.F2 hF_hi hg0_27 hrk_lt
          hg0_28 hg0_29 hg0_136 hg0_120 hj hg0_9 hg0_23
      have hsm_g0g1 : ∀ w : Word, SafeWord w → (∀ rng ∈ offR F pt, w.toNat < rng.1 ∨ rng.2 ≤ w.toNat) → g1.getMem w = s0.getMem w :=
        fun w hw ho => (mg1 w ho).trans ((hsm_swcb.1 w hw ho).trans (hsm_s0.1 w hw ho))
      by_cases hskip : skipOK U.y (unrankWots U.y rk) = true
      · -- ACCEPTED! `g1.pc = SG_PC_u_hit` -> `hHit` -> `SG_CB_EXIT_PC` -> `cb_exit_ms` -> `SG_PC_NAT_RET`
        simp only [if_pos hskip] at hcase_w ⊢
        obtain ⟨hg1_pc, hg1_wd, _⟩ := hcase_w
        have hg1_21 : g1.getReg .x21 = BitVec.ofNat 64 (EB + 24 * x) :=
          (rg1 _ (by decide)).trans ((cbGuestInit_getReg_saved w_cb _ _ (by decide)).trans ((rw_cb _ (by decide)).trans he_21))
        have hg1_loop : ∀ reg ∈ nLoopKeep, g1.getReg reg = s0.getReg reg := fun reg hreg => by
          have hc1 : reg ∉ callerClob := by revert hreg; cases reg <;> decide
          have hc2 : reg ∈ cbSaveRegs := by revert hreg; cases reg <;> decide
          have hc3 : reg ∉ [Reg.x1, .x5] := by revert hreg; cases reg <;> decide
          have hc4 : reg ∉ [Reg.x6, .x7, .x8, .x21, .x26, .x28, .x29, .x30, .x31] := by revert hreg; cases reg <;> decide
          exact (rg1 reg hc1).trans ((cbGuestInit_getReg_saved w_cb _ _ hc2).trans
            ((rw_cb reg hc3).trans ((hse_reg reg hc4).trans (hr0 reg hreg))))
        have hhit_run :=
          hHit x ans (unrankWots U.y rk) g1 x1 (hx0 x (by simp)) hdec hskip hg1_pc hg1_21 hg1_loop hsm_g0g1 hg1_wd
        have hhyb : HybRunAt SG_CB_REGS g0 (pure ()) (21 * 9920 + K_hit) (fun g' _ c =>
            (g'.pc = CB_RET_SLOT ∧ False) ∨ (g'.pc = SG_CB_EXIT_PC ∧ P_hit (f x) ans g' ∧
              c.cycles ≤ 20 * 9920 + 12570 + C_hit ∧ c.blocks = 0 ∧ c.calls = 0)) :=
          (HybRunAt.steps_then (Or.inr rfl) hcs_w hhit_run).conseq (by omega)
            fun g' _ c ⟨c0, c', _, hcy0, hb0, hca0, ⟨hcy', hb', hca', hpc', hp'⟩, _, hceq⟩ _ =>
              Or.inr ⟨hpc', hp', by simp [hceq, ExecCost.add]; omega,
                by simp [hceq, ExecCost.add, hb0, hb'], by simp [hceq, ExecCost.add, hca0, hca']⟩
        have hbr := cb_ret_or_exit_ms_bridge pw_cb ht0_w hInv_wcb.uops hInv_wcb.cb0 hInv_wcb.s4Base hhyb
        have hpre_all := (sd.trans se).trans sw_cb
        refine ((SimRun.steps_then hpre_all hbr).map (fun _ => Sum.inl (some (f x, ans)))).conseq (by
          have : cWdHyb ≤ cWdHyb * (j + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos j)
          unfold cWdHyb at *; omega) ?_
        rintro t_fin _ c_post ⟨_, ⟨c_br, hcase_br, _, hc_p_eq⟩, rfl⟩ _
        rcases hcase_br with ⟨_, _, hfalse, _⟩ | ⟨g_end, c_in, ⟨hge_P, hcy_in, hb_in, hca_in⟩, hst_br, hcy_br, hb_br, hca_br,
          ht_pc, ht_10, ht_8, ht_9, ht_20, ht_safe, ht_vm, ht_cb0⟩
        · exact False.elim hfalse
        · have hc_calls : (c_ec.add c_post).calls = 1 := by
            simp only [ExecCost.add, hc_ec_eq, hch_eq, hc_p_eq, hca_br, hca_in, hq_blk]
          have hc_blocks : (c_ec.add c_post).blocks = 1 := by
            simp only [ExecCost.add, hc_ec_eq, hch_eq, hc_p_eq, hb_br, hb_in, hq_blk]
          refine ⟨by omega, by omega, hsm_swcb.2.1.trans ht_vm, ht_cb0,
            ht_pc, ht_8, ht_9.trans hInv_wcb.vmRegs, ht_20.trans hInv_wcb.s4Base,
            ⟨g_end, hge_P, ht_10, ht_safe⟩, ?_⟩
          have hj_mul : cWdHyb ≤ cWdHyb * (j + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos j)
          simp only [ExecCost.add, hc_ec_eq, hch_eq, hc_p_eq, hq_blk, hca_br, hca_in, Nat.mul_one, Nat.add_zero] at *
          unfold cWdHyb at *; omega
      · -- REFUSED (`skipOK = false`): either `j = 0` (exhaust) or `j > 0` (resume at `nu1P 63`)
        obtain ⟨a3, a4⟩ := a2 (by simpa using hskip)
        rw [a3, a4, if_neg hskip]
        simp only [if_neg hskip] at hcase_w
        by_cases j0 : j = 0
        · -- `j = 0`: `g1.pc = ufP` -> `hFail` -> `SG_CB_EXIT_PC` -> `cb_exit_ms` -> `SG_PC_NAT_RET`
          rw [if_pos j0] at hcase_w
          rw [if_pos (by simp [j0])]
          have hg1_2 : g1.getReg .x2 = BitVec.ofNat 64 F := (rg1 _ (by decide)).trans hg0_2
          obtain ⟨g_end, kf, cf, hkf, hcf, hcs_f, hge_pc, hge_10, hge_mem⟩ :=
            hFail g1 hcase_w hg1_2 hsm_g0g1
          have hhyb : HybRunAt SG_CB_REGS g0 (pure ()) (21 * (9920 + K_fail)) (fun g' _ c =>
              (g'.pc = CB_RET_SLOT ∧ False) ∨ (g'.pc = SG_CB_EXIT_PC ∧ g' = g_end ∧
                c.cycles ≤ 20 * 9920 + 12570 + (20 * K_fail + C_fail) ∧ c.blocks = 0 ∧ c.calls = 0)) :=
            (HybRunAt.of_cold_steps (Or.inr rfl) (hcs_w.trans hcs_f)).conseq (by omega) fun _ _ _ ⟨heq, _, hcy, hb, hca⟩ _ =>
              Or.inr ⟨heq ▸ hge_pc, heq, by omega, hb, hca⟩
          have hbr := cb_ret_or_exit_ms_bridge pw_cb ht0_w hInv_wcb.uops hInv_wcb.cb0 hInv_wcb.s4Base hhyb
          have hpre_all := (sd.trans se).trans sw_cb
          refine ((SimRun.steps_then hpre_all hbr).map (fun _ => Sum.inl none)).conseq (by
            have : cWdHyb ≤ cWdHyb * (j + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos j)
            unfold cWdHyb at *; omega) ?_
          rintro t_fin _ c_post ⟨_, ⟨c_br, hcase_br, _, hc_p_eq⟩, rfl⟩ _
          rcases hcase_br with ⟨_, _, hfalse, _⟩ | ⟨g', c_in, ⟨hg'_eq, hcy_in, hb_in, hca_in⟩, hst_br, hcy_br, hb_br, hca_br,
            ht_pc, ht_10, ht_8, ht_9, ht_20, ht_safe, ht_vm, ht_cb0⟩
          · exact False.elim hfalse
          · rw [hg'_eq] at ht_10 ht_safe
            have hsm_sf : SafeMemOut (offR F pt) s t_fin :=
              ⟨fun w hw ho => ((ht_safe w hw).trans ((hge_mem w).trans (mg1 w ho))).trans (hsm_swcb.1 w hw ho),
               hsm_swcb.2.1.trans ht_vm, ht_cb0⟩
            have hc_calls : (c_ec.add c_post).calls = 1 := by
              simp only [ExecCost.add, hc_ec_eq, hch_eq, hc_p_eq, hca_br, hca_in, hq_blk]
            have hc_blocks : (c_ec.add c_post).blocks = 1 := by
              simp only [ExecCost.add, hc_ec_eq, hch_eq, hc_p_eq, hb_br, hb_in, hq_blk]
            refine ⟨by omega, by omega, hsm_sf.2.1, hsm_sf.2.2,
              ht_pc, ht_10.trans hge_10, ht_8, ht_9.trans hInv_wcb.vmRegs, ht_20.trans hInv_wcb.s4Base, hsm_sf, ?_⟩
            simp only [ExecCost.add, hc_ec_eq, hch_eq, hc_p_eq, hq_blk, hca_br, hca_in, j0, Nat.mul_one, Nat.add_zero] at *
            unfold cWdHyb at *; omega
        · -- `j > 0`: `g1.pc = CB_RET_SLOT` -> `vm_cb_exit` -> resume at `nu1P 63` -> `hfin`!
          rw [if_neg j0] at hcase_w
          rw [show (j == 0) = false by simpa using j0, Bool.false_or]
          obtain ⟨hg1_pc, hg1_oc, hg1_j⟩ := hcase_w
          have hg1_pc' : g1.pc = CB_RET_SLOT := hg1_pc.trans (by rw [cbGuestInit_ra]; decide)
          have hhyb : HybRunAt SG_CB_REGS g0 (pure ()) (21 * 9920) (fun g' _ c =>
              (g'.pc = CB_RET_SLOT ∧ g' = g1 ∧ c.cycles ≤ 20 * 9920 + 12570 ∧ c.blocks = 0 ∧ c.calls = 0) ∨
              (g'.pc = SG_CB_EXIT_PC ∧ False)) :=
            (HybRunAt.of_cold_steps (Or.inr rfl) hcs_w).conseq (by omega) fun _ _ _ ⟨heq, _, hcy, hb, hca⟩ _ =>
              Or.inl ⟨heq ▸ hg1_pc', heq, by omega, hb, hca⟩
          have hbr := cb_ret_or_exit_ms_bridge pw_cb ht0_w hInv_wcb.uops hInv_wcb.cb0 hInv_wcb.s4Base hhyb
          have hpre_all := (sd.trans se).trans sw_cb
          have hpre_run := SimRun.steps_then hpre_all hbr
          have hbind_eq : (if (n + 1 == 1) = true then pure (.inl none) else offP c (accU (skipOK U.y) U.y U.cr) k l r (ps.map f) (n + 1 - 1) (j - 1)) =
              (pure () >>= fun _ => if (n + 1 == 1) = true then pure (.inl none) else offP c (accU (skipOK U.y) U.y U.cr) k l r (ps.map f) (n + 1 - 1) (j - 1)) := by simp
          rw [hbind_eq]
          refine (simBind hpre_run (m₂ := 38 * ps.length + cWdHyb * (j - 1 + 1) + max K_hit (21 * K_fail) + 12)
            fun t_ret _ c_ret ⟨c_br, hcase_br, _, hc_ret_eq⟩ _ => ?_).conseq (by
              have : cWdHyb * (j - 1 + 1) + cWdHyb = cWdHyb * (j + 1) := by rw [← Nat.mul_succ]; congr 1; omega
              unfold cWdHyb at *; omega) (fun _ _ _ x _ => x)
          rcases hcase_br with ⟨g', c_in, ⟨rfl, hcy_in, hb_in, hca_in⟩, hst_br, hcy_br, hb_br, hca_br,
            ht_pc, ht_out, ht_keep, ht_safe, ht_vm, ht_cb0⟩ | ⟨_, _, hfalse, _⟩
          · have hsm_sret : SafeMemOut (offR F pt) s t_ret :=
              ⟨fun w hw ho => ((ht_safe w hw).trans (mg1 w ho)).trans (hsm_swcb.1 w hw ho),
               hsm_swcb.2.1.trans ht_vm, ht_cb0⟩
            have hInv_ret : U1HostInv t_ret := hInv_wcb.keep ht_vm ht_cb0
            have ht_g0 : ∀ reg ∈ cbOutRegs, reg ∉ callerClob → reg ∈ cbSaveRegs → t_ret.getReg reg = w_cb.getReg reg :=
              fun reg hr hnc hrs => (ht_out reg hr).trans ((rg1 reg hnc).trans (cbGuestInit_getReg_saved w_cb _ _ hrs))
            have hr_ret : ∀ reg ∈ nLoopKeep, t_ret.getReg reg = s.getReg reg := fun reg hreg => by
              have hsw : w_cb.getReg reg = s.getReg reg := by
                have hc3 : reg ∉ [Reg.x1, .x5] := by revert hreg; cases reg <;> decide
                have hc4 : reg ∉ [Reg.x6, .x7, .x8, .x21, .x26, .x28, .x29, .x30, .x31] := by revert hreg; cases reg <;> decide
                exact (rw_cb reg hc3).trans (hse_reg reg hc4)
              simp only [nLoopKeep, List.mem_cons, List.not_mem_nil, or_false] at hreg
              rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact (ht_g0 .x2 (by decide) (by decide) (by decide)).trans hsw
              · exact (ht_g0 .x18 (by decide) (by decide) (by decide)).trans hsw
              · exact (ht_keep .x19 (by decide)).trans hsw
              · exact (ht_g0 .x20 (by decide) (by decide) (by decide)).trans hsw
              · exact (ht_keep .x22 (by decide)).trans hsw
              · exact (ht_g0 .x24 (by decide) (by decide) (by decide)).trans hsw
              · exact (ht_keep .x25 (by decide)).trans hsw
              · exact (ht_keep .x27 (by decide)).trans hsw
            have hoc_ret : OC U pt t_ret :=
              ⟨(ht_out .x5 (by decide)).trans hg1_oc.t0, (ht_out .x10 (by decide)).trans hg1_oc.a0,
               (ht_out .x11 (by decide)).trans hg1_oc.a1, (ht_out .x12 (by decide)).trans hg1_oc.a2,
               (ht_out .x13 (by decide)).trans hg1_oc.a3, (ht_out .x14 (by decide)).trans hg1_oc.a4,
               (ht_out .x15 (by decide)).trans hg1_oc.a5, (ht_out .x16 (by decide)).trans hg1_oc.a6,
               (ht_out .x17 (by decide)).trans hg1_oc.a7, (ht_out .x9 (by decide)).trans hg1_oc.s1,
               (ht_out .x23 (by decide)).trans hg1_oc.s7, (hr_ret .x27 (by decide)).trans h.oc.s11⟩
            have ht_8 : t_ret.getReg .x8 = BitVec.ofNat 64 (fld 32 s EB x) :=
              (ht_g0 .x8 (by decide) (by decide) (by decide)).trans ((rw_cb _ (by decide)).trans he_8)
            have ht_26 : t_ret.getReg .x26 = BitVec.ofNat 64 n :=
              (ht_keep .x26 (by decide)).trans ((rw_cb _ (by decide)).trans he_26)
            have ht_j : ub t_ret 120 = BitVec.ofNat 64 (j - 1) :=
              (ht_safe _ (safeWord_nat (by omega) (Or.inl (by unfold VM_LO; omega)))).trans hg1_j
            have hdiff : j - (j - 1) = 1 := Nat.sub_sub_self (Nat.pos_of_ne_zero j0)
            refine (hfin t_ret (j - 1) (c_ec.add c_ret) (ht_pc.trans (by rw [w1_cb]; decide)) hInv_ret hr_ret hsm_sret
              hoc_ret ht_8 ht_26 ht_j (by omega)
              (by simp [ExecCost.add, hc_ec_eq, hch_eq, hc_ret_eq, hb_br, hb_in, hq_blk])
              (by simp [ExecCost.add, hc_ec_eq, hch_eq, hc_ret_eq, hca_br, hca_in, hq_blk])
              (by rw [hdiff, Nat.mul_one]; simp only [ExecCost.add, hc_ec_eq, hch_eq, hc_ret_eq, hq_blk] at *; unfold cWdHyb; omega)
              (by rw [hdiff, Nat.mul_one]; simp only [ExecCost.add, hc_ec_eq, hch_eq, hc_ret_eq, hq_blk] at *; unfold cWdHyb; omega)).conseq le_rfl ?_
            intro t' r' c2 hpost _
            simpa [ExecCost.add, Nat.add_assoc] using hpost
          · exact False.elim hfalse
    · -- MISS: `decodeHWotsTarget U.y U.cr ans = none`, `e_st.pc = nu1P 63` -> `hfin`!
      rw [if_neg hhit] at pe hdec
      obtain ⟨a1, a2, a3⟩ := accU_none (ok := skipOK U.y) hdec j
      rw [a1, a2, a3, Bool.false_or, if_neg (by decide)]
      have hpre_st := sd.trans se
      have hbind_eq : (if (n + 1 == 1) = true then pure (.inl none) else offP c (accU (skipOK U.y) U.y U.cr) k l r (ps.map f) (n + 1 - 1) j) =
          (pure () >>= fun _ => if (n + 1 == 1) = true then pure (.inl none) else offP c (accU (skipOK U.y) U.y U.cr) k l r (ps.map f) (n + 1 - 1) j) := by simp
      rw [hbind_eq]
      refine (simBind (SimRun.of_steps hpre_st) (m₂ := 38 * ps.length + cWdHyb * (j + 1) + max K_hit (21 * K_fail) + 12)
        fun t_m _ c_m ⟨ht_eq, hcm_eq⟩ _ => ?_).conseq (by omega) (fun _ _ _ x _ => x)
      rw [ht_eq]
      have hr_e : ∀ reg ∈ nLoopKeep, e_st.getReg reg = s.getReg reg := fun reg hreg =>
        hse_reg reg (by revert hreg; cases reg <;> decide)
      refine (hfin e_st j (c_ec.add c_m) pe hInv_e hr_e hse_mem he_oc he_8 he_26 he_j le_rfl
        (by simp [ExecCost.add, hc_ec_eq, hch_eq, hcm_eq, hq_blk])
        (by simp [ExecCost.add, hc_ec_eq, hch_eq, hcm_eq, hq_blk])
        (by simp only [ExecCost.add, hc_ec_eq, hch_eq, hcm_eq, hq_blk, Nat.sub_self, Nat.mul_zero] at *; omega)
        (by simp only [ExecCost.add, hc_ec_eq, hch_eq, hcm_eq, hq_blk, Nat.sub_self, Nat.mul_zero] at *; omega)).conseq le_rfl ?_
      intro t' r' c2 hpost _
      simpa [ExecCost.add, Nat.add_assoc] using hpost

/-- Final postcondition for native `u1_offers_emu` on `emuSignImage`. -/
def U1NatPost (T : Tab) (U : Up) (β N n j : Nat) (tl tr : Tr) (h : HalfP)
    (K_hit C_hit K_fail C_fail : Nat)
    (P_hit : (Nat × Nat) → BitVec 256 → MachineState → Prop)
    (s t : MachineState) (r : Option ((Nat × Nat) × BitVec 256) ⊕ (Nat × Nat)) (c : ExecCost) : Prop :=
  c.blocks = c.calls ∧ c.calls ≤ n ∧ HostVmKeep s t ∧ t.getMem SG_CB_REGS = 0#64 ∧
  match r with
  | .inr (n', j') =>
      t.pc = NAT_PC_ms_search_u + BitVec.ofNat 64 (4 * 29) ∧ U1HostInv t ∧
      (∀ reg ∈ nU1Keep, t.getReg reg = s.getReg reg) ∧
      SafeMemOut (u1R T) s t ∧
      Env T t ∧ AtJ T t 1 0 ∧ HalfOK T β N tl tr 1 0 [] { h with q := [] } t ∧ UAt T U n' j' t ∧
      1 ≤ n' ∧ n' + c.calls = n ∧ c.calls = h.q.length ∧ j' ≤ j ∧
      c.steps ≤ 410 + 38 * c.calls + cWdHyb * (j - j') ∧
      c.cycles ≤ 395 + 55 * c.calls + cWdHyb * (j - j') + ORACLE_QUERY_RISCV_CYCLES * c.calls
  | .inl none =>
      t.pc = SG_PC_NAT_RET ∧ t.getReg .x10 = 0#64 ∧
      t.getReg .x8 = 0xfce000#64 ∧ t.getReg .x9 = SG_VM_REGS ∧ t.getReg .x20 = SG_PC_S4_BASE ∧
      SafeMemOut (u1R T) s t ∧
      c.cycles ≤ 395 + 55 * c.calls + cWdHyb * (j + 1) + (20 * K_fail + C_fail) + ORACLE_QUERY_RISCV_CYCLES * c.calls
  | .inl (some (p, a)) =>
      t.pc = SG_PC_NAT_RET ∧
      t.getReg .x8 = 0xfce000#64 ∧ t.getReg .x9 = SG_VM_REGS ∧ t.getReg .x20 = SG_PC_S4_BASE ∧
      (∃ g_end, P_hit p a g_end ∧ t.getReg .x10 = g_end.getReg .x10 ∧
        ∀ w : Word, SafeWord w → t.getMem w = g_end.getMem w) ∧
      c.cycles ≤ 900 + 55 * c.calls + cWdHyb * (j + 1) + C_hit + ORACLE_QUERY_RISCV_CYCLES * c.calls

set_option maxRecDepth 16000 in
/-- **Native `u1_offers_emu`** on `emuSignImage` (`NAT_PC_u1_offers`), parameterized over the two
    exit continuations `hHit` (hybrid `HybRunAt SG_CB_REGS` at `ad SG_PC_ms_search 69` -> `SG_CB_EXIT_PC`)
    and `hFail` (cold at `ufP` -> `SG_CB_EXIT_PC`).
    Runs offers natively at `≤ 56` own cycles/offer (`~288k` cycles only on rare `u_word` hits). -/
theorem u1_offers_emu {T : Tab} {U : Up} (g : GU T U) (hF_hi : VM_HI + 48 ≤ T.F)
    {c : Ctx} {β N k n j : Nat} {tl tr : Tr} {h : HalfP} {s : MachineState}
    (hpc : s.pc = NAT_PC_u1_offers) (hInv : U1HostInv s) (inputs : OfferInputs s h.s)
    (hF : TopE.Sits T (.join β N tl tr) 1)
    (hc : ∀ v w, c.ask k 0 0 v w = wireHWots U.y U.tree U.lf 0 v w)
    (e : Env T s) (hA : AtJ T s 1 0) (hH : HalfOK T β N tl tr 1 0 [] h s) (hq : h.q ≠ [])
    (hu : UAt T U n j s) (hn : 1 ≤ n) (hn' : n < 2 ^ 32) (hj : j < 2 ^ 32)
    {K_hit C_hit K_fail C_fail : Nat}
    {P_hit : (Nat × Nat) → BitVec 256 → MachineState → Prop}
    (hHit : ∀ (p : Nat × Nat) (a : BitVec 256) (ds : List Nat) (g_hit : MachineState),
      p ∈ h.q → decodeHWotsTarget U.y U.cr a = some ds → skipOK U.y ds = true →
      g_hit.pc = ad SG_PC_ms_search 69 →
      Env T g_hit →
      LazyAt T g_hit (.join β N tl tr) 1 0 (.join [] h.l h.r h.s h.q) →
      ub g_hit 144 = 1#64 →
      g_hit.getMem (BitVec.ofNat 64 (T.F + 104)) = BitVec.ofNat 64 T.tb →
      g_hit.getReg .x9 = BitVec.ofNat 64 T.tb →
      g_hit.getMem (BitVec.ofNat 64 (T.hp + 88)) = BitVec.ofNat 64 p.1 →
      g_hit.getMem (BitVec.ofNat 64 (T.hp + 120)) = BitVec.ofNat 64 p.2 →
      WDigs g_hit ds (htL U.y) →
      (∀ w : Word, SafeWord w → (∀ rng ∈ u1R T, w.toNat < rng.1 ∨ rng.2 ≤ w.toNat) → g_hit.getMem w = s.getMem w) →
      HybRunAt SG_CB_REGS g_hit (pure ()) K_hit (fun g_end _ c =>
        c.cycles ≤ C_hit ∧ c.blocks = 0 ∧ c.calls = 0 ∧ g_end.pc = SG_CB_EXIT_PC ∧ P_hit p a g_end))
    (hFail : ∀ (g_fail : MachineState),
      g_fail.pc = ufP →
      g_fail.getReg .x2 = BitVec.ofNat 64 T.F →
      (∀ w : Word, SafeWord w → (∀ rng ∈ u1R T, w.toNat < rng.1 ∨ rng.2 ≤ w.toNat) → g_fail.getMem w = s.getMem w) →
      ∃ g_end kf cf, kf ≤ K_fail ∧ cf ≤ C_fail ∧ ColdSteps g_fail kf cf g_end ∧
        g_end.pc = SG_CB_EXIT_PC ∧ g_end.getReg .x10 = 0#64 ∧ ∀ w, g_end.getMem w = g_fail.getMem w) :
    SimRun emuSignImage s (offP c (accU (skipOK U.y) U.y U.cr) k h.l h.r h.q n j)
      (410 + 38 * h.q.length + cWdHyb * (j + 1) + max (21 * 21 + K_hit) (21 * K_fail))
      (U1NatPost T U β N n j tl tr h K_hit C_hit K_fail C_fail P_hit s) := by
  have hB : UB = 0x4900 := rfl
  have hs : Tab.sa 1 = 0x110020 := rfl
  have h1 := g.nums; have h2 := g.F; have h3 := g.F2; have h4 := g.hp; have h5 := g.tb
  have hTE_lo : MS_TAB_END ≤ VM_LO := by decide
  have hH_safe : T.hp + 128 ≤ VM_LO := by unfold VM_LO; omega
  obtain ⟨l0, l1, ⟨x, ps, w0, w1, w2, w3⟩, l4, l5, l6, l7⟩ := hH.lazy
  have w3 : Chain 32 s (T.eb (2 + h.s % 2)) ps := w3
  have w0' : h.q = ps.map (prU h.s x) := w0
  have ne : ps ≠ [] := fun h' => hq (by rw [w0', h']; rfl)
  have hbd : x < (if h.s % 2 = 1 then h.l else h.r).es.length ∧ ∀ y ∈ ps, y < (if h.s % 2 = 1 then h.r else h.l).es.length := by
    have q1 : ∀ y ∈ ps, (prU h.s x y).1 < h.l.es.length ∧ (prU h.s x y).2 < h.r.es.length := fun y hy => l5 _ (by rw [w0']; exact List.mem_map_of_mem hy)
    obtain ⟨y0, hy0⟩ := List.exists_mem_of_ne_nil ps ne
    by_cases o : h.s % 2 = 1
    · simp only [prU, if_pos o] at q1 ⊢; exact ⟨(q1 y0 hy0).1, fun y hy => (q1 y hy).2⟩
    · simp only [prU, if_neg o] at q1 ⊢; exact ⟨(q1 y0 hy0).2, fun y hy => (q1 y hy).1⟩
  obtain ⟨gp, hstart⟩ := nStart_run g hF_hi hpc hInv inputs e hA hH hu x ps hbd.1 w1 w2 w3 hbd.2
  obtain ⟨n0, ⟨⟨-, r9⟩, r24, -⟩, -⟩ := hA
  have hlen : h.q.length = ps.length := by rw [w0', List.length_map]
  have hbind : offP c (accU (skipOK U.y) U.y U.cr) k h.l h.r h.q n j =
      (pure () >>= fun _ => offP c (accU (skipOK U.y) U.y U.cr) k h.l h.r h.q n j) := by simp
  rw [hbind]
  refine (SimRun.bind hstart (m₂ := 38 * ps.length + cWdHyb * (j + 1) + max (21 * 21 + K_hit) (21 * K_fail) + 17)
    (P₂ := fun _ _ c0 t' r' c1 => U1NatPost T U β N n j tl tr h K_hit C_hit K_fail C_fail P_hit s t' r' (c0.add c1))
    fun u _ c0 ⟨hc0, hb0, hca0, pu, hInv_u, lp, u128, ru, hsm_su, ku'⟩ hc0_st => ?_).conseq (by omega) (fun _ _ _ ⟨_, _, _, _, _, _, hP2, _, hceq⟩ _ => hceq ▸ hP2)
  have off_sub_u1R0 : ∀ {s1 s2 : MachineState},
      (∀ w : Word, SafeWord w → (∀ rng ∈ offR T.F (ptU h.s), w.toNat < rng.1 ∨ rng.2 ≤ w.toNat) → s2.getMem w = s1.getMem w) →
      (∀ w : Word, SafeWord w → (∀ rng ∈ u1R0 T.F, w.toNat < rng.1 ∨ rng.2 ≤ w.toNat) → s2.getMem w = s1.getMem w) :=
    fun hm w hw hy => hm w hw (by
      simp only [u1R0, offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hy ⊢
      rcases ptU_cases h.s with ⟨_, hp', _⟩ | ⟨_, hp', _⟩ <;> rw [hp'] <;> omega)
  have u1R0_sub_u1R : ∀ {s1 s2 : MachineState},
      (∀ w : Word, SafeWord w → (∀ rng ∈ u1R0 T.F, w.toNat < rng.1 ∨ rng.2 ≤ w.toNat) → s2.getMem w = s1.getMem w) →
      (∀ w : Word, SafeWord w → (∀ rng ∈ u1R T, w.toNat < rng.1 ∨ rng.2 ≤ w.toNat) → s2.getMem w = s1.getMem w) :=
    fun hm w hw hy => hm w hw (by
      simp only [u1R0, u1R, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hy ⊢; omega)
  have hsub : ∀ {v : MachineState},
      (∀ w : Word, SafeWord w → (∀ rng ∈ u1R T, w.toNat < rng.1 ∨ rng.2 ≤ w.toNat) → v.getMem w = s.getMem w) →
      LazyAt T v tl 2 (min ((h.s + 1) / 2) h.l.es.length) h.l ∧ LazyAt T v tr 3 (min (h.s / 2) h.r.es.length) h.r := fun {v} hv => by
    obtain ⟨-, -, -, -, -, f6, f7⟩ := hF
    have hown : ∀ j a, 2 ≤ j → j < 2 * T.tip0 → Own T j a → v.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun j a hj1 hj2 ho => by
      have ha1 := ownE g.ok hj2 ho
      have ha2 : Tab.sa 1 + 32 ≤ a := by
        rcases ho with h' | ⟨hN, h' | h' | h'⟩
        · unfold Tab.sa at h' ⊢; omega
        · have := (g.ok.eb j hN).2.2.1; omega
        · have := (g.ok.lb j hN).2.2.1; omega
        · have := (g.ok.ub j hN).2.2.1; omega
      exact safeMem_to_memEq_u1R hH_safe hF_hi hv a (by omega) (Or.inl (by omega)) (by
        simp only [u1R, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
    exact ⟨LazyAt.frameLayout g.ok f6 (by decide) (fun i hi hi' a ha => hown i a hi.geZ hi' ha) l6,
      LazyAt.frameLayout g.ok f7 (by decide) (fun i hi hi' a ha => hown i a (by have := hi.geZ; omega) hi' ha) l7⟩
  have henv : ∀ {v : MachineState},
      (∀ w : Word, SafeWord w → (∀ rng ∈ u1R T, w.toNat < rng.1 ∨ rng.2 ≤ w.toNat) → v.getMem w = s.getMem w) →
      (∀ r ∈ [Reg.x2, .x18, .x19, .x20, .x22], v.getReg r = s.getReg r) →
      v.getReg .x21 = s.getMem (BitVec.ofNat 64 (T.tb + 8)) →
      v.getReg .x23 = s.getMem (BitVec.ofNat 64 (T.tb + 16)) → Env T v := fun {v} hv hr h21 h23 => by
    refine ⟨(hr _ (by decide)).trans e.sp, (hr _ (by decide)).trans e.s2, (hr _ (by decide)).trans e.s3,
      (hr _ (by decide)).trans e.s4, by rw [h21, ← g.tu.r1]; exact e.tab 0 (by omega) 1 (by decide),
      (hr _ (by decide)).trans e.s6, by rw [h23, ← g.tu.r2]; exact e.tab 0 (by omega) 2 (by decide),
      fun d hd k hk => (safeMem_to_memEq_u1R hH_safe hF_hi hv _ (by omega) (Or.inr (by omega)) (by
        simp only [u1R, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)).trans (e.tab d hd k hk),
      e.inp.frame g.ok fun a lo up => safeMem_to_memEq_u1R hH_safe hF_hi hv a (by omega) (Or.inl (by unfold VM_LO; omega)) (by
        have := g.ok.stageSep
        simp only [u1R, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)⟩
  -- Wrap `u_hit_cold` + `hHit` for `nLoop_run`
  have hHit_loop : ∀ (y : Nat) (a : BitVec 256) (ds : List Nat) (g_h : MachineState),
      y < (if h.s % 2 = 1 then h.r else h.l).es.length → y ∈ ps →
      decodeHWotsTarget U.y U.cr a = some ds → skipOK U.y ds = true →
      g_h.pc = SG_PC_u_hit →
      g_h.getReg .x21 = BitVec.ofNat 64 (T.eb (2 + h.s % 2) + 24 * y) →
      (∀ reg ∈ nLoopKeep, g_h.getReg reg = u.getReg reg) →
      (∀ w : Word, SafeWord w → (∀ rng ∈ offR T.F (ptU h.s), w.toNat < rng.1 ∨ rng.2 ≤ w.toNat) → g_h.getMem w = u.getMem w) →
      WDigs g_h ds (htL U.y) →
      HybRunAt SG_CB_REGS g_h (pure ()) (21 * 21 + K_hit) (fun g_end _ c =>
        c.cycles ≤ 500 + C_hit ∧ c.blocks = 0 ∧ c.calls = 0 ∧ g_end.pc = SG_CB_EXIT_PC ∧ P_hit (prU h.s x y) a g_end) :=
    fun y a ds g_h hy hy_mem hdec hok hpc_h h21_h hreg_h hmem_h hwd_h => by
      have hN := gp.N1
      have hsm_sgh0 : ∀ w : Word, SafeWord w → (∀ rng ∈ u1R0 T.F, w.toNat < rng.1 ∨ rng.2 ≤ w.toNat) → g_h.getMem w = s.getMem w :=
        fun w hw ho => (off_sub_u1R0 hmem_h w hw ho).trans (hsm_su.1 w hw ho)
      have hgh_128 : ub g_h 128 = BitVec.ofNat 64 x := by
        have := hmem_h _ (safeWord_nat (n := UB + 128) (by omega) (Or.inl (by unfold VM_LO; omega))) (by
          rw [bv_ofNat_toNat_of_lt (by omega)]
          simp only [offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
          rcases ptU_cases h.s with ⟨_, hp', _⟩ | ⟨_, hp', _⟩ <;> rw [hp'] <;> omega)
        exact this.trans u128
      have hgh_136 : ub g_h 136 = BitVec.ofNat 64 (ptU h.s) := by
        have := hmem_h _ (safeWord_nat (n := UB + 136) (by omega) (Or.inl (by unfold VM_LO; omega))) (by
          rw [bv_ofNat_toNat_of_lt (by omega)]
          simp only [offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
          rcases ptU_cases h.s with ⟨_, hp', _⟩ | ⟨_, hp', _⟩ <;> rw [hp'] <;> omega)
        exact this.trans lp.pt
      have hgh_144 : ub g_h 144 = 0#64 := by
        have h1' := hmem_h _ (safeWord_nat (n := UB + 144) (by omega) (Or.inl (by unfold VM_LO; omega))) (by
          rw [bv_ofNat_toNat_of_lt (by omega)]
          simp only [offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
          rcases ptU_cases h.s with ⟨_, hp', _⟩ | ⟨_, hp', _⟩ <;> rw [hp'] <;> omega)
        exact (h1'.trans (ku' _ (by omega) (by omega) (Or.inl (by unfold VM_LO; omega)))).trans hu.w
      have hgh_F104 : g_h.getMem (BitVec.ofNat 64 (T.F + 104)) = BitVec.ofNat 64 T.tb :=
        (hsm_sgh0 _ (safeWord_nat (by omega) (Or.inr (by omega))) (by
          rw [bv_ofNat_toNat_of_lt (by omega)]
          simp only [u1R0, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)).trans hu.tb
      obtain ⟨v, kv, cv, hkv, hcv, sv, pv, v9, v21, v23, rv, mv⟩ :=
        u_hit_cold g_h hpc_h (T.eb (2 + h.s % 2)) y x h.s T.hp T.F T.tb (by omega)
          (by rw [hreg_h .x25 (by decide)]; exact lp.s9) h21_h
          ((hreg_h .x19 (by decide)).trans ((ru .x19 (by decide)).trans e.s3))
          (by omega) (by omega) hH_safe (Or.inr (by omega)) (Or.inr (by omega))
          ((hreg_h .x27 (by decide)).trans lp.oc.s11)
          ((hreg_h .x2 (by decide)).trans ((ru .x2 (by decide)).trans e.sp))
          h1.1 (by omega) (by omega) hgh_128 hgh_136 hgh_144 hgh_F104
      have hmv_u1R : ∀ w : Word, SafeWord w → (∀ rng ∈ u1R T, w.toNat < rng.1 ∨ rng.2 ≤ w.toNat) → v.getMem w = s.getMem w := by
        intro w hw ho
        rw [mv w, if_neg, if_neg, if_neg]
        · exact u1R0_sub_u1R hsm_sgh0 w hw ho
        all_goals
          rintro rfl
          simp only [u1R, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ho
          rw [bv_ofNat_toNat_of_lt (by omega)] at ho; omega
      have hmv_kw : ∀ z, z < 2 ^ 24 → z ≠ UB + 144 → z ≠ T.hp + 120 → z ≠ T.hp + 88 → v.getMem (BitVec.ofNat 64 z) = g_h.getMem (BitVec.ofNat 64 z) :=
        fun z z0 z1 z2 z3 => by
          rw [mv, if_neg (ofN_ne (by omega) (by omega) z1), if_neg (ofN_ne (by omega) (by omega) z2),
            if_neg (ofN_ne (by omega) (by omega) z3)]
      have hgh_k : ∀ z, UB + 144 ≤ z → z < MS_TAB_END → g_h.getMem (BitVec.ofNat 64 z) = s.getMem (BitVec.ofNat 64 z) := fun z z1 z2 =>
        (hmem_h _ (safeWord_nat (by omega) (Or.inl (by omega))) (by
          rw [bv_ofNat_toNat_of_lt (by omega)]
          simp only [offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
          rcases ptU_cases h.s with ⟨_, hp', _⟩ | ⟨_, hp', _⟩ <;> rw [hp'] <;> omega)).trans (ku' z z1 (by omega) (Or.inl (by omega)))
      have htT : ∀ z, z < 64 * (2 + T.extra) → g_h.getMem (BitVec.ofNat 64 (T.tb + z)) = s.getMem (BitVec.ofNat 64 (T.tb + z)) := fun z hz =>
        hsm_sgh0 _ (safeWord_nat (by omega) (Or.inr (by omega))) (by
          rw [bv_ofNat_toNat_of_lt (by omega)]
          simp only [u1R0, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
      have hv_env : Env T v := henv hmv_u1R
        (fun reg hreg => by
          have hc1 : reg ∉ [Reg.x5, .x6, .x7, .x9, .x21, .x23, .x28] := by revert hreg; cases reg <;> decide
          have hc2 : reg ∈ nLoopKeep := by revert hreg; cases reg <;> decide
          have hc3 : reg ∈ nU1Keep := by revert hreg; cases reg <;> decide
          exact (rv reg hc1).trans ((hreg_h reg hc2).trans (ru reg hc3)))
        (v21.trans (htT 8 (by omega))) (v23.trans (htT 16 (by omega)))
      obtain ⟨s6, s7⟩ := hsub hmv_u1R
      have hv_L : LazyAt T v (.join β N tl tr) 1 0 (.join [] h.l h.r h.s h.q) := by
        refine ⟨fun h' => absurd rfl h', ?_, ⟨x, ps, w0, ?_, ?_, ?_⟩, l4, l5, s6, s7⟩
        · rw [hmv_kw _ (by omega) (by omega) (by omega) (by omega), hgh_k _ (by omega) (by omega)]; exact l1
        · rw [hmv_kw _ (by omega) (by omega) (by omega) (by omega), hgh_k _ (by omega) (by omega)]; exact w1
        · rw [hmv_kw _ (by omega) (by omega) (by omega) (by omega), hgh_k _ (by omega) (by omega)]; exact w2
        · have gE := gp.E2; have gE1 := gp.E1
          show Chain 32 v (T.eb (2 + h.s % 2)) ps
          exact Chain.frameZ (n := (if h.s % 2 = 1 then h.r else h.l).es.length)
            (fun z hz => by rw [hmv_kw _ (by omega) (by omega) (by omega) (by omega), hgh_k _ (by omega) (by omega)]) ps hbd.2 w3
      have hv_wd : WDigs v ds (htL U.y) := fun i hi => by
        have hL := (numU g.up.y.2).2.1
        rw [← hwd_h i hi, show ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (0x1260 + 8 * i) from (BitVec.ofNat_add ..).symm]
        exact hmv_kw _ (by omega) (by omega) (by omega) (by omega)
      have hhit_v :=
        hHit (prU h.s x y) a ds v (by rw [w0']; exact List.mem_map_of_mem hy_mem) hdec hok pv hv_env hv_L
          (by rw [ub, mv, if_pos rfl])
          ((hmv_kw _ (by omega) (by omega) (by omega) (by omega)).trans hgh_F104) v9
          (by rw [mv, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl])
          (by rw [mv, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl]) hv_wd hmv_u1R
      exact (HybRunAt.steps_then (Or.inr rfl) sv hhit_v).conseq (by omega)
        fun g_end _ c ⟨c0, c', _, hcy0, hb0, hca0, ⟨hcy', hb', hca', hpc', hp'⟩, _, hceq⟩ _ =>
          ⟨by simp [hceq, ExecCost.add]; omega, by simp [hceq, ExecCost.add, hb0, hb'],
           by simp [hceq, ExecCost.add, hca0, hca'], hpc', hp'⟩
  have hFail_loop : ∀ (g_f : MachineState), g_f.pc = ufP → g_f.getReg .x2 = BitVec.ofNat 64 T.F →
      (∀ w : Word, SafeWord w → (∀ rng ∈ offR T.F (ptU h.s), w.toNat < rng.1 ∨ rng.2 ≤ w.toNat) → g_f.getMem w = u.getMem w) →
      ∃ g_end kf cf, kf ≤ K_fail ∧ cf ≤ C_fail ∧ ColdSteps g_f kf cf g_end ∧
        g_end.pc = SG_CB_EXIT_PC ∧ g_end.getReg .x10 = 0#64 ∧ ∀ w, g_end.getMem w = g_f.getMem w :=
    fun g_f hpc_f h2_f hmem_f =>
      hFail g_f hpc_f h2_f fun w hw ho => (u1R0_sub_u1R (off_sub_u1R0 hmem_f) w hw ho).trans (u1R0_sub_u1R hsm_su.1 w hw ho)
  -- Run native offer loop `nLoop_run`
  have hloop := nLoop_run gp hF_hi (c := c) (k := k) (l := h.l) (r := h.r) (f := prU h.s x)
    (fun y _ => (msgQ_ask hc h x y).symm) u ps hHit_loop hFail_loop ps n j u ne pu hInv_u
    (fun _ _ => rfl) (SafeMemOut.refl hInv_u.cb0) lp hbd.2 (fun _ hy => hy) hn hn' hj
  rw [← w0'] at hloop
  have hloop_bound :
      38 * ps.length + cWdHyb * (j + 1) + max (21 * 21 + K_hit) (21 * K_fail) + 10 + 7 ≤
      38 * ps.length + cWdHyb * (j + 1) + max (21 * 21 + K_hit) (21 * K_fail) + 17 :=
    Nat.le_of_eq (Nat.add_assoc _ 10 7)
  refine SimRun.conseq (SimRun.then_steps_var hloop (M := 7) (Q := fun t_fin r_fin c_fin =>
      U1NatPost T U β N n j tl tr h K_hit C_hit K_fail C_fail P_hit s t_fin r_fin (c0.add c_fin))
    fun t r c1 ⟨hb1, hc1, hvm1, hcb1, hrest⟩ _ => ?_) hloop_bound (fun _ _ _ x _ => x)
  rcases r with (_ | ⟨p, a⟩) | ⟨n', j'⟩
  · -- Exhausted (`.inl none`): already at `SG_PC_NAT_RET`!
    obtain ⟨pt, t10, t8, t9, t20, hsm_ut, hcy1⟩ := hrest
    refine ⟨0, 0, t, by decide, Steps.refl t, ?_⟩
    have hsm_st : SafeMemOut (u1R T) s t :=
      ⟨fun w hw ho => (u1R0_sub_u1R (off_sub_u1R0 hsm_ut.1) w hw ho).trans (u1R0_sub_u1R hsm_su.1 w hw ho),
       hsm_su.2.1.trans hsm_ut.2.1, hsm_ut.2.2⟩
    refine ⟨by simp [ExecCost.add, hb0, hca0, hb1], by simp [ExecCost.add, hca0]; omega,
      hsm_su.2.1.trans hvm1, hcb1, pt, t10, t8, t9, t20, hsm_st, ?_⟩
    simp only [ExecCost.add, hca0, Nat.zero_add, Nat.add_zero] at *; omega
  · -- Accepted (`.inl (some (p, a))`): already at `SG_PC_NAT_RET`!
    obtain ⟨pt, t8, t9, t20, hge, hcy1⟩ := hrest
    refine ⟨0, 0, t, by decide, Steps.refl t, ?_⟩
    refine ⟨by simp [ExecCost.add, hb0, hca0, hb1], by simp [ExecCost.add, hca0]; omega,
      hsm_su.2.1.trans hvm1, hcb1, pt, t8, t9, t20, hge, ?_⟩
    simp only [ExecCost.add, hca0, Nat.zero_add, Nat.add_zero] at *; omega
  · -- Continue (`.inr (n', j')`): run `neA_run` (`[68..74]` -> `NAT_PC_ms_search_u + 4 * 29`)!
    obtain ⟨pt, hInv_t, rt, hsm_ut, t26, tj, hn1', hnm', hml', hjj', hst1, hcy1⟩ := hrest
    have hsm_st0 : SafeMemOut (u1R0 T.F) s t :=
      ⟨fun w hw ho => (off_sub_u1R0 hsm_ut.1 w hw ho).trans (hsm_su.1 w hw ho), hsm_su.2.1.trans hsm_ut.2.1, hsm_ut.2.2⟩
    have t2 : t.getReg .x2 = BitVec.ofNat 64 T.F := (rt .x2 (by decide)).trans ((ru .x2 (by decide)).trans e.sp)
    have t24 : t.getReg .x24 = BitVec.ofNat 64 (Tab.sa 1) := (rt .x24 (by decide)).trans ((ru .x24 (by decide)).trans r24)
    have t27 : t.getReg .x27 = BitVec.ofNat 64 UB := (rt .x27 (by decide)).trans lp.oc.s11
    have tF : t.getMem (BitVec.ofNat 64 (T.F + 104)) = BitVec.ofNat 64 T.tb :=
      (hsm_st0.1 _ (safeWord_nat (by omega) (Or.inr (by omega))) (by
        rw [bv_ofNat_toNat_of_lt (by omega)]
        simp only [u1R0, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)).trans hu.tb
    have tT : ∀ z, z < 64 * (2 + T.extra) → t.getMem (BitVec.ofNat 64 (T.tb + z)) = s.getMem (BitVec.ofNat 64 (T.tb + z)) := fun z hz =>
      hsm_st0.1 _ (safeWord_nat (by omega) (Or.inr (by omega))) (by
        rw [bv_ofNat_toNat_of_lt (by omega)]
        simp only [u1R0, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
    have kt : ∀ z, UB + 144 ≤ z → z < MS_TAB_END → t.getMem (BitVec.ofNat 64 z) = s.getMem (BitVec.ofNat 64 z) := fun z z1 z2 =>
      (hsm_ut.1 _ (safeWord_nat (by omega) (Or.inl (by omega))) (by
        rw [bv_ofNat_toNat_of_lt (by omega)]
        simp only [offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        rcases ptU_cases h.s with ⟨_, hp', _⟩ | ⟨_, hp', _⟩ <;> rw [hp'] <;> omega)).trans (ku' z z1 (by omega) (Or.inl (by omega)))
    have tw : ub t 144 = 0#64 := (kt (UB + 144) le_rfl (by decide)).trans hu.w
    obtain ⟨w, sw, pw, w8, w9, w21, w23, rw', mw⟩ :=
      neA_run t pt (Tab.sa 1) T.F T.tb n' t24 (by omega) t27 t26 t2 (by omega) (by omega) tF
        (by omega) (by omega) (by omega) (by omega)
    have hmw_u1R0 : MemEqOutside (u1R0 T.F) t w := fun z hz => by
      simp only [u1R0, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hz
      rw [mw, if_neg, if_neg] <;> (rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hz; omega)
    have hsm_sw0 : SafeMemOut (u1R0 T.F) s w :=
      hsm_st0.trans (SafeMemOut.of_memEq hmw_u1R0 (u1R0_safe hF_hi) hInv_t.cb0)
    have hsm_sw : SafeMemOut (u1R T) s w := ⟨u1R0_sub_u1R hsm_sw0.1, hsm_sw0.2.1, hsm_sw0.2.2⟩
    have hInv_w : U1HostInv w := hInv_t.keep (SafeMemOut.of_memEq hmw_u1R0 (u1R0_safe hF_hi) hInv_t.cb0).2.1
      (SafeMemOut.of_memEq hmw_u1R0 (u1R0_safe hF_hi) hInv_t.cb0).2.2
    have kw : ∀ z, z < 2 ^ 64 → z ≠ Tab.sa 1 + 24 → z ≠ UB + 112 → w.getMem (BitVec.ofNat 64 z) = t.getMem (BitVec.ofNat 64 z) :=
      fun z z0 z1 z2 => by rw [mw, if_neg (ofN_ne z0 (by omega) z1), if_neg (ofN_ne z0 (by omega) z2)]
    have hr_sw : ∀ reg ∈ nU1Keep, w.getReg reg = s.getReg reg := fun reg hreg => by
      have hc1 : reg ∉ [Reg.x8, .x9, .x21, .x23] := by revert hreg; cases reg <;> decide
      have hc2 : reg ∈ nLoopKeep := by revert hreg; cases reg <;> decide
      exact (rw' reg hc1).trans ((rt reg hc2).trans (ru reg hreg))
    have ew : Env T w := henv hsm_sw.1 (fun reg hreg => hr_sw reg (by revert hreg; cases reg <;> decide))
      (w21.trans (tT 8 (by omega))) (w23.trans (tT 16 (by omega)))
    obtain ⟨s6, s7⟩ := hsub hsm_sw.1
    have row1 : T.row 1 = T.tb := by unfold Tab.row; rw [show Nat.log2 1 = 0 by decide]; rfl
    have hfix_w : UFix U w := by
      have k : ∀ z, (UB ≤ z ∧ z < UB + 16 ∨ UB + 48 ≤ z ∧ z < UB + 64 ∨ UB + 96 ≤ z ∧ z < UB + 112 ∨ 0x10000 ≤ z ∧ z < 0x110000 ∨ U.m ≤ z ∧ z < 2 ^ 24) →
          w.getMem (BitVec.ofNat 64 z) = s.getMem (BitVec.ofNat 64 z) := fun z hz => by
        have hns : z < VM_LO ∨ VM_HI ≤ z := by unfold VM_LO VM_HI at *; omega
        exact hsm_sw0.1 _ (safeWord_nat (by omega) hns) (by
          rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [u1R0, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
      have hR := roLo; have hmm := g.up.m; have hy := g.up.y
      refine ⟨(k _ (by omega)).trans hu.fix.hd, (k _ (by omega)).trans hu.fix.tree,
        (k _ (by omega)).trans hu.fix.z6, (k _ (by omega)).trans hu.fix.z7,
        (k _ (by omega)).trans hu.fix.cr, (k _ (by omega)).trans hu.fix.m, ?_, ?_⟩
      · intro i hi; rw [← hu.fix.mt i hi, ← BitVec.ofNat_add]; exact k _ (by omega)
      · intro r hr z hz'
        have hdp : dpA U.y ≤ 0x40000 ∧ 0x10000 ≤ dpA U.y := by unfold dpA; split <;> decide
        have hv := (numU hy.2).2.2.2.2.2.2.2.2
        rw [← hu.fix.dp r hr z hz']; exact k _ (by omega)
    refine ⟨7, 7, w, le_rfl, sw,
      by simp [ExecCost.add, hb0, hca0, hb1], by simp [ExecCost.add, hca0]; omega,
      hsm_sw.2.1, hsm_sw.2.2, pw, hInv_w, hr_sw, hsm_sw, ew,
      ⟨(w.getReg .x25).toNat, ⟨⟨w8, by rw [w9, row1]⟩, (hr_sw .x24 (by decide)).trans r24, by simp⟩, fun h' => absurd rfl h'⟩,
      ⟨⟨fun h' => absurd rfl h', (kw (Tab.sa 1 + 8) (by decide) (by decide) (by decide)).trans ((kt (Tab.sa 1 + 8) (by decide) (by decide)).trans l1),
        ⟨x, [], rfl, (kw (Tab.sa 1 + 16) (by decide) (by decide) (by decide)).trans ((kt (Tab.sa 1 + 16) (by decide) (by decide)).trans w1),
          by rw [mw, if_pos rfl]; rfl, trivial⟩,
        l4, fun _ h' => absurd h' List.not_mem_nil, s6, s7⟩, hH.ll, hH.lr, hH.el, hH.er⟩,
      ⟨hfix_w, by rw [ub, mw, if_neg (by decide), if_pos rfl],
        (kw (UB + 120) (by decide) (by decide) (by decide)).trans tj,
        (kw (UB + 144) (by decide) (by decide) (by decide)).trans tw,
        (kw (T.F + 104) (by clear hloop hHit_loop hFail_loop; omega) (by clear hloop hHit_loop hFail_loop; omega) (by clear hloop hHit_loop hFail_loop; omega)).trans tF⟩,
      hn1', by simp [ExecCost.add, hca0]; omega, by simp [ExecCost.add, hca0, hml', hlen], hjj',
      by simp only [ExecCost.add, hca0, Nat.zero_add, Nat.add_zero] at *; omega,
      by simp only [ExecCost.add, hca0, Nat.zero_add, Nat.add_zero] at *; omega⟩

end HybridNative

end ShrincsGolfCandidate.S2769.Machine.Sr.UO
