import ShrincsGolfCandidate.Match.Machine.ULoop
import ShrincsGolfCandidate.Match.Machine.SrRead

/-!
# 2,762: the offers of the second phase (`u2_root`)

The pairs of usable entries of nodes 2 and 3 are offered, except those that the first phase has offered (`newI`): two loops, `u2_x` over the left entries and `u2_y` over one bucket on the right.
Own cycles: 30 for a left entry, 10 for an old pair, 60 for an offer, `cW1` for a word that decodes.
-/

namespace ShrincsGolfCandidate.S2769

open ShrincsGolf OracleComp OracleSpec

/-! ### Lists -/

/-- `offP` on two lists. -/
theorem offP_append (c : Ctx) (A : Judge) (k : Nat) (l r : PSt) (qs : List (Nat × Nat)) : ∀ (ps : List (Nat × Nat)) (n j : Nat), offP c A k l r (ps ++ qs) n j = (offP c A k l r ps n j >>= fun
    | .inl o => pure (.inl o)
    | .inr (n, j) => offP c A k l r qs n j)
  | [], n, j => by simp [offP]
  | p :: ps, n, j => by
    simp only [List.cons_append, offP, bind_assoc]
    refine bind_congr fun a => ?_
    by_cases h1 : A a = true
    · simp [h1]
    · by_cases h2 : (A.stop j a || n == 1) = true
      · simp only [h1, h2]; simp
      · simp only [h1, h2]; simpa using offP_append c A k l r qs ps (n - 1) (A.left j a)

/-- Pairs that the first phase has offered. -/
def oldN (st : Nat) (ps : List (Nat × Nat)) : Nat := (ps.filter fun p => !newI st p).length
/-- The others. -/
def newN (st : Nat) (ps : List (Nat × Nat)) : Nat := (ps.filter (newI st)).length

theorem oldN_append (st : Nat) (ps qs : List (Nat × Nat)) : oldN st (ps ++ qs) = oldN st ps + oldN st qs := by simp [oldN]
theorem newN_append (st : Nat) (ps qs : List (Nat × Nat)) : newN st (ps ++ qs) = newN st ps + newN st qs := by simp [newN]
theorem cons_new {st : Nat} {p : Nat × Nat} (h : newI st p = true) (ps : List (Nat × Nat)) : oldN st (p :: ps) = oldN st ps ∧ newN st (p :: ps) = newN st ps + 1 := by simp [oldN, newN, h]
theorem cons_old {st : Nat} {p : Nat × Nat} (h : newI st p = false) (ps : List (Nat × Nat)) : oldN st (p :: ps) = oldN st ps + 1 ∧ newN st (p :: ps) = newN st ps := by simp [oldN, newN, h]

theorem newI_iff {st x y : Nat} : newI st (x, y) = false ↔ x < (st + 1) / 2 ∧ y < st / 2 := by simp [newI]

end ShrincsGolfCandidate.S2769

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.SgNat ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine ShrincsGolfCandidate.S2769.Machine.Sr.Z

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-! ### Blocks -/

def u2Idx (i : Nat) : Nat :=
  if i < 21 then i
  else if i < 36 then i - 1
  else if i < 40 then i - 2
  else if i < 57 then i - 1
  else i - 3
abbrev u2P (i : Nat) : Word := NAT_PC_u2_root + BitVec.ofNat 64 (4 * u2Idx i)
abbrev u2K (i n : Nat) : List (BitVec 32) := (NAT_CODE_u2_root.drop (u2Idx i)).take n
theorem u2_steps (i n : Nat) {r : Result} (h : symRun {} (u2K i n) (u2P i) 60 = some r) (hin : u2Idx i + n ≤ NAT_CODE_u2_root.length) (s : MachineState)
    (hpc : s.pc = u2P i) (ho : r.obligs s) : Steps emuSignImage s r.steps r.cycles (r.toState s) := symRun_sound h (CodeAt.sub codeAt_NAT_u2_root (u2Idx i) n hin) s hpc ho

shrincs_block yA := symRun {} (u2K 47 7) (u2P 47) 60
shrincs_block yB := symRun {} (u2K 54 1) (u2P 54) 60
shrincs_block yE := symRun {} (u2K 57 1) (u2P 57) 60
shrincs_block yF := symRun {} (u2K 58 1) (u2P 58) 60
shrincs_block yG := symRun {} (u2K 59 1) (u2P 59) 60
shrincs_block zA := symRun {} (u2K 60 3) (u2P 60) 60
shrincs_block xA := symRun {} (u2K 28 1) (u2P 28) 60
shrincs_block xB := symRun {} (u2K 29 6) (u2P 29) 60
shrincs_block xC := symRun {} (u2K 36 5) (u2P 36) 60
shrincs_block xD := symRun {} (u2K 40 7) (u2P 40) 60
shrincs_block bA := symRun {} (u2K 0 9) (u2P 0) 60
shrincs_block bB := symRun {} (u2K 9 2) (u2P 9) 60
shrincs_block bC := symRun {} (u2K 11 2) (u2P 11) 60
shrincs_block bD := symRun {} (u2K 13 8) (u2P 13) 60
shrincs_block bE := symRun {} (u2K 22 1) (u2P 22) 60
shrincs_block bF := symRun {} (u2K 23 3) (u2P 23) 60
shrincs_block bG := symRun {} (u2K 26 2) (u2P 26) 60

/-! ### One pair -/

theorem ult_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = true ↔ a < b := by
  simp only [BitVec.ult, decide_eq_true_eq, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]

theorem fld48u (w : Word) : w >>> 48 = BitVec.ofNat 64 (w.toNat / 2 ^ 48 % 2 ^ 16) := by
  apply BitVec.eq_of_toNat_eq
  have := w.isLt
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega

/-- `lwu` from an aligned dword: its low 32 bits. -/
theorem lwu0 (w : Word) : (extractWord32 w 0).zeroExtend 64 = (w <<< 32) >>> 32 := by
  apply BitVec.eq_of_toNat_eq
  have := w.isLt
  simp [extractWord32, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

/-- `lhu` at byte 6 of an aligned dword: its top 16 bits. -/
theorem lhu3 (w : Word) : (extractHalfword w 3).zeroExtend 64 = w >>> 48 := by
  apply BitVec.eq_of_toNat_eq
  have := w.isLt
  simp [extractHalfword, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

theorem av4 {n : Nat} (h8 : n % 8 = 0) (hn : n + 8 ≤ 2 ^ 24) : accessValid (BitVec.ofNat 64 n) 4 = true :=
  accessValid_of_nat _ 4 (by have hm : MEMORY_BYTES = 2 ^ 24 := rfl; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)

theorem av2 {n : Nat} (h8 : n % 8 = 0) (hn : n + 8 ≤ 2 ^ 24) : accessValid (BitVec.ofNat 64 (n + 6)) 2 = true :=
  accessValid_of_nat _ 2 (by have hm : MEMORY_BYTES = 2 ^ 24 := rfl; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)

/-- Address and next link of the partner `y`, then the test of `newI`. -/
theorem y_run (s : MachineState) (hpc : s.pc = u2P 47) (EB x y A B : Nat) (h9 : s.getReg .x25 + 24#64 = BitVec.ofNat 64 EB) (h0 : s.getReg .x8 = BitVec.ofNat 64 (y + 1))
    (h2 : s.getReg .x18 = BitVec.ofNat 64 (x + 1)) (hA : s.getReg .x24 = BitVec.ofNat 64 A) (hB : s.getReg .x22 = BitVec.ofNat 64 B) (hx : x < 2 ^ 32) (hA' : A < 2 ^ 63) (hB' : B < 2 ^ 63)
    (h8 : EB % 8 = 0) (hE : EB + 24 * y + 24 ≤ 2 ^ 24) : ∃ t k, Steps emuSignImage s k k t ∧ t.getReg .x21 = BitVec.ofNat 64 (EB + 24 * y) ∧ t.getReg .x8 = BitVec.ofNat 64 (fld 48 s EB y) ∧
      RegsPreserved [.x1, .x7, .x8, .x21] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      if x < A ∧ y < B then (if fld 48 s EB y = 0 then t.pc = u2P 60 ∧ k = 9 else t.pc = u2P 47 ∧ k = 9) else t.pc = NAT_PC_u_offer ∧ t.getReg .x1 = u2P 58 ∧ k ≤ 10 := by
  have e : (s.getReg .x8 <<< 1 + s.getReg .x8) <<< 3 + s.getReg .x25 = BitVec.ofNat 64 (EB + 24 * y) := by
    rw [h0, t24, show 24 * (y + 1) = 24 * y + 24 by omega, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 24), show BitVec.ofNat 64 24 = 24#64 from rfl, h9, ← BitVec.ofNat_add, Nat.add_comm]
  have e16 : BitVec.ofNat 64 (EB + 24 * y) + 16#64 = BitVec.ofNat 64 (EB + 24 * y + 16) := (BitVec.ofNat_add ..).symm
  have fl : fld 48 s EB y < 2 ^ 16 := Nat.mod_lt _ (by decide)
  have sA : Steps emuSignImage s 7 7 _ := u2_steps 47 7 yA (by decide) s hpc (by
    have v2 : accessValid ((s.getReg .x8 <<< 1 + s.getReg .x8) <<< 3 + s.getReg .x25 + 22#64) 2 = true := by
      rw [e, show BitVec.ofNat 64 (EB + 24 * y) + 22#64 = BitVec.ofNat 64 (EB + 24 * y + 16 + 6) from (BitVec.ofNat_add ..).symm]; exact av2 (by omega) (by omega)
    have al : ((s.getReg .x8 <<< 1 + s.getReg .x8) <<< 3 + s.getReg .x25).toNat % 8 = 0 := by rw [e, bv_ofNat_toNat_of_lt (by omega)]; omega
    exact ⟨al, v2⟩)
  have a21 : (yA.res.toState s).getReg .x21 = BitVec.ofNat 64 (EB + 24 * y) := e
  have a8 : (yA.res.toState s).getReg .x8 = BitVec.ofNat 64 (fld 48 s EB y) := by
    change (extractHalfword (s.getMem ((s.getReg .x8 <<< 1 + s.getReg .x8) <<< 3 + s.getReg .x25 + 16#64)) 3).zeroExtend 64 = _
    rw [lhu3, e, e16, fld48u]; rfl
  have a7 : (yA.res.toState s).getReg .x7 = BitVec.ofNat 64 (y + 1) := by simp only [Result.toState_getReg, yA.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, h0]
  have aP : (yA.res.toState s).pc = if A < x + 1 then u2P 57 else u2P 54 := by
    have : (yA.res.toState s).pc = if ((s.getReg .x24).ult (s.getReg .x18)) = true then u2P 57 else u2P 54 := congrArg₂ (ite _) (by simp only [E.eval] <;> decide) (by simp only [E.eval] <;> decide)
    rw [this, hA, h2]; exact if_congr (ult_iff (by omega) (by omega)) rfl rfl
  have aR : RegsPreserved [.x7, .x8, .x21] s (yA.res.toState s) := SymState.regsPreserved rfl s _
  have aM : ∀ a, (yA.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  generalize yA.res.toState s = u at *
  -- the jump to `u_offer`
  have new : ∀ (v : MachineState) (k : Nat), k ≤ 9 → Steps emuSignImage s k k v → v.pc = u2P 57 → (∀ r, v.getReg r = u.getReg r) → (∀ a, v.getMem a = u.getMem a) →
      ∃ t k, Steps emuSignImage s k k t ∧ t.getReg .x21 = BitVec.ofNat 64 (EB + 24 * y) ∧ t.getReg .x8 = BitVec.ofNat 64 (fld 48 s EB y) ∧ RegsPreserved [.x1, .x7, .x8, .x21] s t ∧
        (∀ a, t.getMem a = s.getMem a) ∧ t.pc = NAT_PC_u_offer ∧ t.getReg .x1 = u2P 58 ∧ k ≤ 10 := fun v k hk sv pv rv mv => by
    have sE : Steps emuSignImage v 1 1 _ := u2_steps 57 1 yE (by decide) v pv (by simp [Result.obligs, yE.res, Oblig.all])
    have eR : RegsPreserved [.x1] v (yE.res.toState v) := SymState.regsPreserved rfl v _
    refine ⟨_, k + 1, sv.trans sE, by rw [eR _ (by decide), rv, a21], by rw [eR _ (by decide), rv, a8], fun r hr => ?_, fun a => (SymState.memEq_of_nil rfl v _ a).trans ((mv a).trans (aM a)),
      by simp only [Result.toState_pc, yE.res, E.eval] <;> decide, by simp only [Result.toState_getReg, yE.res, RegFile.get, E.eval] <;> decide, by omega⟩
    rw [eR.mono (c₂ := [.x1, .x7, .x8, .x21]) (by decide) r hr, rv, aR.mono (c₂ := [.x1, .x7, .x8, .x21]) (by decide) r hr]
  by_cases c1 : A < x + 1
  · rw [if_pos c1] at aP
    simp only [if_neg (show ¬ (x < A ∧ y < B) by omega)]
    exact new u 7 (by decide) sA aP (fun _ => rfl) fun _ => rfl
  rw [if_neg c1] at aP
  have sB : Steps emuSignImage u 1 1 _ := u2_steps 54 1 yB (by decide) u aP (by simp [Result.obligs, yB.res, Oblig.all])
  have bP : (yB.res.toState u).pc = if B < y + 1 then u2P 57 else u2P 59 := by
    have hlt := ult_iff (a := B) (b := y + 1) (by omega) (by omega)
    simp only [Result.toState_pc, yB.res, E.eval, CmpOp.eval, aR .x22 (by decide), hB, a7]
    by_cases h : B < y + 1
    · rw [if_pos h, hlt.mpr h] <;> decide
    · have he : (BitVec.ofNat 64 B).ult (BitVec.ofNat 64 (y + 1)) = false := Bool.eq_false_iff.mpr (mt hlt.mp h)
      rw [if_neg h, he] <;> decide
  have bR : ∀ r, (yB.res.toState u).getReg r = u.getReg r := fun r => SymState.regsPreserved (clob := []) rfl u _ r (by simp)
  have bM : ∀ a, (yB.res.toState u).getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  generalize yB.res.toState u = v at *
  by_cases c2 : B < y + 1
  · rw [if_pos c2] at bP
    simp only [if_neg (show ¬ (x < A ∧ y < B) by omega)]
    exact new v 8 (by decide) (sA.trans sB) bP bR bM
  rw [if_neg c2] at bP
  simp only [if_pos (show x < A ∧ y < B by omega)]
  have sC : Steps emuSignImage v 1 1 _ := u2_steps 59 1 yG (by decide) v bP (by simp [Result.obligs, yG.res, Oblig.all])
  have cP : (yG.res.toState v).pc = if fld 48 s EB y = 0 then u2P 60 else u2P 47 := by
    simp only [Result.toState_pc, yG.res, E.eval, CmpOp.eval, bR, a8, bne_iff_ne]
    by_cases d : fld 48 s EB y = 0
    · rw [if_pos d, if_neg (by rw [d]; exact fun h => h rfl)] <;> decide
    · rw [if_neg d, if_pos (ofN_ne (by omega) (by decide) d)] <;> decide
  have cR : ∀ r, (yG.res.toState v).getReg r = v.getReg r := fun r => SymState.regsPreserved (clob := []) rfl v _ r (by simp)
  have cM : ∀ a, (yG.res.toState v).getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
  generalize yG.res.toState v = w at *
  have rw' : ∀ r, w.getReg r = u.getReg r := fun r => (cR r).trans (bR r)
  have mw : ∀ a, w.getMem a = s.getMem a := fun a => by rw [cM, bM, aM]
  have aR' := aR.mono (c₂ := [.x1, .x7, .x8, .x21]) (by decide)
  refine ⟨_, 9, (sA.trans sB).trans sC, by rw [rw', a21], by rw [rw', a8], fun r hr => by rw [rw', aR' r hr], mw, ?_⟩
  by_cases d : fld 48 s EB y = 0
  · rw [if_pos d]; rw [if_pos d] at cP; exact ⟨cP, rfl⟩
  · rw [if_neg d]; rw [if_neg d] at cP; exact ⟨cP, rfl⟩

/-- The two tests after an offer. -/
theorem yF_run (s : MachineState) (hpc : s.pc = u2P 58) (n q : Nat) (hn : n < 2 ^ 64) (hq : q < 2 ^ 64) (h26 : s.getReg .x26 = BitVec.ofNat 64 n) (h8 : s.getReg .x8 = BitVec.ofNat 64 q) :
    ∃ t k, k ≤ 2 ∧ Steps emuSignImage s k k t ∧ t.pc = (if n = 0 then ufP else if q = 0 then u2P 60 else u2P 47) ∧ (∀ r, t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a := by
  have sB : Steps emuSignImage s 1 1 _ := u2_steps 58 1 yF (by decide) s hpc (by simp [Result.obligs, yF.res, Oblig.all])
  have pB : (yF.res.toState s).pc = if n = 0 then ufP else u2P 59 := by
    simp only [Result.toState_pc, yF.res, E.eval, CmpOp.eval, h26, beq_iff_eq]
    by_cases c : n = 0
    · rw [if_pos c, if_pos (by rw [c])] <;> decide
    · rw [if_neg c, if_neg (ofN_ne hn (by decide) c)] <;> decide
  have rB : ∀ r, (yF.res.toState s).getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have mB : ∀ a, (yF.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  generalize yF.res.toState s = u at *
  by_cases c : n = 0
  · exact ⟨u, 1, by decide, sB, by rw [pB, if_pos c, if_pos c], rB, mB⟩
  rw [if_neg c] at pB
  have sC : Steps emuSignImage u 1 1 _ := u2_steps 59 1 yG (by decide) u pB (by simp [Result.obligs, yG.res, Oblig.all])
  refine ⟨_, 2, le_rfl, sB.trans sC, ?_, fun r => (SymState.regsPreserved (clob := []) rfl u _ r (by simp)).trans (rB r), fun a => (SymState.memEq_of_nil rfl u _ a).trans (mB a)⟩
  simp only [Result.toState_pc, yG.res, E.eval, CmpOp.eval, rB, h8, bne_iff_ne, if_neg c]
  by_cases d : q = 0
  · rw [if_pos d, if_neg (by rw [d]; exact fun h => h rfl)] <;> decide
  · rw [if_neg d, if_pos (ofN_ne hq (by decide) d)] <;> decide

/-! ### One row -/

/-- At `u2_y`: the partners `ys` of the left entry `x` are left. `A`, `B`: entries that the first phase has read. -/
structure R2 (U : Up) (H F tb EB N : Nat) (P : Nat → Node) (v : Node) (x A B : Nat) (ys : List Nat) (n j : Nat) (s : MachineState) : Prop where
  fix : UFix U s
  oc : OC U (UB + 32) s
  sp : s.getReg .x2 = BitVec.ofNat 64 F
  s9 : s.getReg .x25 + 24#64 = BitVec.ofNat 64 EB
  s0 : s.getReg .x8 = BitVec.ofNat 64 (hd1 ys)
  ch : Chain 48 s EB ys
  fx : Val s (UB + 16) v
  pt : ub s 136 = BitVec.ofNat 64 (UB + 32)
  n : s.getReg .x26 = BitVec.ofNat 64 n
  j : ub s 120 = BitVec.ofNat 64 j
  vs : ∀ y < N, Val s (EB + 24 * y) (P y)
  s2 : s.getReg .x18 = BitVec.ofNat 64 (x + 1)
  s8 : s.getReg .x24 = BitVec.ofNat 64 A
  s6 : s.getReg .x22 = BitVec.ofNat 64 B
  h19 : s.getReg .x19 = BitVec.ofNat 64 H
  hF104 : s.getMem (BitVec.ofNat 64 (F + 104)) = BitVec.ofNat 64 tb
  hx : ub s 128 = BitVec.ofNat 64 x
  hw : ub s 144 = 3#64

theorem fixA32 : fixA (UB + 32) = UB + 16 := by decide

variable {U : Up} {H F tb EB N x A B : Nat} {P : Nat → Node} {v : Node}

theorem R2.next (g : GP U H F tb (UB + 32) EB N) {y : Nat} {ys : List Nat} {n j n' j' : Nat} {s t : MachineState} (h : R2 U H F tb EB N P v x A B (y :: ys) n j s) (hy : ∀ z ∈ y :: ys, z < N)
    (hr : RegsPreserved luClob s t) (h8 : t.getReg .x8 = BitVec.ofNat 64 (fld 48 s EB y)) (hm : MemEqOutside (offR F (UB + 32)) s t) (oc : OC U (UB + 32) t) (hn : t.getReg .x26 = BitVec.ofNat 64 n')
    (hj : ub t 120 = BitVec.ofNat 64 j') : R2 U H F tb EB N P v x A B ys n' j' t := by
  have hB : UB = 0x4900 := rfl
  have g1 := g.E1; have g2 := g.E2; have g3 := g.F1; have g4 := g.F2; have hTE : MS_TAB_END = 0xdd3000 := rfl
  have o := lp_out g hm
  rw [fixA32] at o
  refine ⟨h.fix.frame g.up g.pt g.F1 g.F2 hm, oc, (hr _ (by decide)).trans h.sp, by rw [hr _ (by decide)]; exact h.s9, by rw [h8, h.ch.1],
    Chain.frameZ (n := N) (fun z hz => o _ (by omega)) ys (fun z hz => hy z (by simp [hz])) h.ch.2, ⟨(o _ (by omega)).trans h.fx.1, (o _ (by omega)).trans h.fx.2.1, h.fx.2.2⟩,
    (o (UB + 136) (by have := tabE; omega)).trans h.pt, hn, hj, fun z hz => ⟨(o _ (by omega)).trans (h.vs z hz).1, (o _ (by omega)).trans (h.vs z hz).2.1, (h.vs z hz).2.2⟩,
    (hr _ (by decide)).trans h.s2, (hr _ (by decide)).trans h.s8, (hr _ (by decide)).trans h.s6,
    (hr _ (by decide)).trans h.h19, (o (F + 104) (by omega)).trans h.hF104, (o (UB + 128) (by omega)).trans h.hx, (o (UB + 144) (by omega)).trans h.hw⟩

/-- End of a row. -/
def YPost (U : Up) (H F tb EB : Nat) (P : Nat → Node) (x st : Nat) (ys : List Nat) (n j : Nat) (s t : MachineState) (r : Option ((Nat × Nat) × BitVec 256) ⊕ (Nat × Nat)) (κ m : Nat) : Prop :=
  match r with
  | .inr (n', j') => RegsPreserved luClob s t ∧ MemEqOutside (offR F (UB + 32)) s t ∧
      t.pc = u2P 60 ∧ OC U (UB + 32) t ∧ t.getReg .x26 = BitVec.ofNat 64 n' ∧ ub t 120 = BitVec.ofNat 64 j' ∧ 1 ≤ n' ∧ n' + m = n ∧ j' ≤ j ∧
      κ ≤ 10 * oldN st (ys.map fun y => (x, y)) + 60 * m + 1 + 370000 * (j - j')
  | .inl none => RegsPreserved uFailClob s t ∧ MemEqOutside (offR F (UB + 32)) s t ∧
      t.pc = ufP ∧ m ≤ n ∧ κ ≤ 10 * oldN st (ys.map fun y => (x, y)) + 60 * m + 1 + 370000 * (j + 1)
  | .inl (some (p, a)) => RegsPreserved (.x9 :: .x18 :: .x22 :: .x23 :: luClob) s t ∧ MemEqOutside (hitMem H F (UB + 32)) s t ∧
      t.pc = ad NAT_PC_ms_search 82 ∧ m ≤ n ∧ κ ≤ 10 * oldN st (ys.map fun y => (x, y)) + 60 * m + 1 + 370000 * (j + 1) ∧
      (∃ y ∈ ys, p = (x, y) ∧ newI st (x, y) = true ∧ Val t (UB + 32) (P y)) ∧
      t.getMem (BitVec.ofNat 64 (H + 88)) = BitVec.ofNat 64 p.1 ∧ t.getMem (BitVec.ofNat 64 (H + 120)) = BitVec.ofNat 64 p.2 ∧
      ub t 144 = 1#64 ∧ t.getReg .x9 = BitVec.ofNat 64 tb ∧
      t.getReg .x21 = s.getMem (BitVec.ofNat 64 (tb + 8)) ∧ t.getReg .x23 = s.getMem (BitVec.ofNat 64 (tb + 16)) ∧
      t.getReg .x18 = ub s 176 ∧ t.getReg .x22 = BitVec.ofNat 64 0x110000 ∧
      ∃ ds, decodeHWotsTarget U.y U.cr a = some ds ∧ skipOK U.y ds = true ∧ WDigs t ds (htL U.y)

theorem YPost.next (g : GP U H F tb (UB + 32) EB N) {st y : Nat} {ys : List Nat} {n n1 j j1 m1 e : Nat} {s s1 t : MachineState} {r : Option ((Nat × Nat) × BitVec 256) ⊕ (Nat × Nat)} {κ κ1 m : Nat}
    (hr : RegsPreserved luClob s s1) (hm : MemEqOutside (offR F (UB + 32)) s s1) (he : oldN st ((y :: ys).map fun y => (x, y)) = e + oldN st (ys.map fun y => (x, y))) (hn : n1 + m1 = n) (hj : j1 ≤ j)
    (hκ : κ1 ≤ 10 * e + 60 * m1 + 370000 * (j - j1)) (h : YPost U H F tb EB P x st ys n1 j1 s1 t r κ m) : YPost U H F tb EB P x st (y :: ys) n j s t r (κ1 + κ) (m1 + m) := by
  have ht := g.ht
  have hB : UB = 0x4900 := rfl
  have o := lp_out g hm
  rcases r with (_ | ⟨p, a⟩) | ⟨n', j'⟩
  · obtain ⟨a1, a2, b1, b2, b3⟩ := h
    exact ⟨fun q hq => (a1 q hq).trans (hr.mono (c₂ := uFailClob) (by decide) q hq), fun z hz => (a2 z hz).trans (hm z hz), b1, by omega, by rw [he]; omega⟩
  · obtain ⟨a1, a2, b1, b2, b3, ⟨z, b4, b5⟩, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩ := h
    have hm_hit : MemEqOutside (hitMem H F (UB + 32)) s s1 := fun w hw => hm w (by
      simp only [hitMem, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hw; exact hw.2.2.2)
    exact ⟨fun q hq => (a1 q hq).trans (hr q (fun hh => hq (by revert hh; cases q <;> decide))), fun w hw => (a2 w hw).trans (hm_hit w hw),
      b1, by omega, by rw [he]; omega, ⟨z, by simp [b4], b5⟩, b6, b7, b8, b9,
      b10.trans (o (tb + 8) (by omega)), b11.trans (o (tb + 16) (by omega)), b12.trans (o (UB + 176) (by omega)), b13, b14⟩
  · obtain ⟨a1, a2, b1, b0, b2, b3, b4, b5, b7, b8⟩ := h
    exact ⟨hr.trans a1 (fun _ h => h) (fun _ h => h), fun z hz => (a2 z hz).trans (hm z hz), b1, b0, b2, b3, b4, by omega, by omega, by rw [he]; omega⟩

theorem bud3 {O n j j1 κ : Nat} (h : j1 ≤ j) (hκ : κ ≤ 48 + 370000 * (j - j1)) : 2 + (10 * O + 60 * n + 1 + 370000 * (j1 + 1)) ≤ 10 * O + 60 * (n + 1) + 1 + 370000 * (j + 1) - 10 - κ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left] at hκ
  have e : 370000 * (j1 + d + 1) = 370000 * (j1 + 1) + 370000 * d := by ring
  rw [e]
  generalize 370000 * (j1 + 1) = x at *
  generalize 370000 * d = y at *
  omega

theorem OC.same {pt : Nat} {s t : MachineState} (h : OC U pt s) (r : ∀ q ∈ [Reg.x5, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x23, .x27], t.getReg q = s.getReg q) : OC U pt t :=
  ⟨(r _ (by decide)).trans h.t0, (r _ (by decide)).trans h.a0, (r _ (by decide)).trans h.a1, (r _ (by decide)).trans h.a2, (r _ (by decide)).trans h.a3, (r _ (by decide)).trans h.a4,
    (r _ (by decide)).trans h.a5, (r _ (by decide)).trans h.a6, (r _ (by decide)).trans h.a7, (r _ (by decide)).trans h.s1, (r _ (by decide)).trans h.s7, (r _ (by decide)).trans h.s11⟩

/-- **One row of the second phase.** -/
theorem row_run (g : GP U H F tb (UB + 32) EB N) {c : Ctx} {k st : Nat} {l r : PSt} (hx : x < 2 ^ 32) (hst : st < 2 ^ 17) (hq : ∀ y < N, c.ask k 0 0 (l.at' x) (r.at' y) = msgQ U (UB + 32) v (P y)) :
    ∀ (ys : List Nat) (n j : Nat) (s : MachineState), ys ≠ [] → s.pc = u2P 47 → R2 U H F tb EB N P v x ((st + 1) / 2) (st / 2) ys n j s → (∀ y ∈ ys, y < N) → 1 ≤ n → n < 2 ^ 32 → j < 2 ^ 32 →
      Amt emuSignImage s (offP c (accU (skipOK U.y) U.y U.cr) k l r ((ys.map fun y => (x, y)).filter (newI st)) n j) (10 * oldN st (ys.map fun y => (x, y)) + 60 * n + 1 + 370000 * (j + 1))
        (YPost U H F tb EB P x st ys n j s)
  | [], _, _, _, h, _, _, _, _, _, _ => absurd rfl h
  | y :: ys, 0, _, _, _, _, _, _, h, _, _ => by omega
  | y :: ys, n + 1, j, s, _, hpc, h, hy, _, hn, hj => by
    have g1 := g.E1; have g2 := g.E2; have g3 := g.F1; have g4 := g.F2; have g5 := g.E8; have g6 := g.N1
    have hM := roLo; have hTE : MS_TAB_END ≤ 2 ^ 24 := by decide
    have y1 := hy y (by simp)
    have hys : ∀ z ∈ ys, z < 2 ^ 16 := fun z hz => (hy z (by simp [hz])).trans g6
    have hdl : hd1 ys < 2 ^ 64 := lt_of_le_of_lt (chain_hd hys) (by decide)
    have h0 : hd1 ys = 0 ↔ ys = [] := by cases ys <;> simp [hd1]
    obtain ⟨u, ku, su, u21, u8, ru, mu, H0⟩ := y_run s hpc EB x y _ _ h.s9 h.s0 h.s2 h.s8 h.s6 hx (by omega) (by omega) g5 (by omega)
    have ru' : RegsPreserved luClob s u := ru.mono (by decide)
    have mu' : MemEqOutside (offR F (UB + 32)) s u := fun a _ => mu a
    have ocu : OC U (UB + 32) u := h.oc.same fun q hq => ru q (by revert hq; cases q <;> decide)
    have u26 : u.getReg .x26 = BitVec.ofNat 64 (n + 1) := (ru _ (by decide)).trans h.n
    by_cases old : x < (st + 1) / 2 ∧ y < st / 2
    · -- an old pair
      rw [if_pos old, h.ch.1] at H0
      have ni : newI st (x, y) = false := newI_iff.2 old
      have e1 := (cons_old ni (ys.map fun y => (x, y))).1
      rw [List.map_cons, List.filter_cons_of_neg (by simp [ni]), e1]
      by_cases e : ys = []
      · subst e
        rw [if_pos (show hd1 [] = 0 from rfl)] at H0
        obtain ⟨pu, rfl⟩ := H0
        simp only [List.map_nil, List.filter_nil, offP]
        refine (Amt.steps (k1 := 11) (K := 0) su (by decide) (by decide) (Amt.pure ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
        exact ⟨ru', mu', pu, ocu, u26, (mu _).trans h.j, by omega, rfl, le_rfl, by rw [List.map_cons, e1]; omega⟩
      · rw [if_neg (by rwa [h0])] at H0
        obtain ⟨pu, rfl⟩ := H0
        obtain ⟨Z, hZ⟩ : ∃ Z, Z = 10 * oldN st (ys.map fun y => (x, y)) + 60 * (n + 1) + 1 + 370000 * (j + 1) := ⟨_, rfl⟩
        refine Amt.mono (Q := YPost U H F tb EB P x st (y :: ys) (n + 1) j s) (Amt.steps (k1 := 10) (K := Z) su (by decide) (by decide) ?_) (by omega) (fun _ _ _ _ _ h => h)
        rw [hZ]
        refine (row_run g hx hst hq ys (n + 1) j u e pu (h.next g hy ru' u8 mu' ocu u26 ((mu _).trans h.j)) (fun z hz => hy z (by simp [hz])) (by omega) hn hj).mono le_rfl fun t' r' κ' m' _ h' => ?_
        have := YPost.next g (y := y) (m1 := 0) (e := 1) (n := n + 1) (κ1 := 10) ru' mu' (by rw [List.map_cons, e1, Nat.add_comm]) (Nat.add_zero (n + 1)) le_rfl (Nat.le_add_right _ _) h'
        rwa [Nat.zero_add] at this
    -- an offer
    rw [if_neg old] at H0
    obtain ⟨pu, u1, hku⟩ := H0
    have ni : newI st (x, y) = true := by rw [← Bool.not_eq_false, newI_iff]; exact old
    have e1 := (cons_new ni (ys.map fun y => (x, y))).1
    have hcu_hit : HitCtx H F tb EB y x (UB + 32) 3#64 u := {
      hw144 := (mu _).trans h.hw, w144_ok := Or.inr rfl,
      h19 := (ru _ (by decide)).trans h.h19, hH := g.hH, ht := g.ht,
      hF104 := (mu _).trans h.hF104, h25 := by rw [ru _ (by decide)]; exact h.s9,
      hy := by omega, hx := (mu _).trans h.hx, h21 := u21 }
    have one := oneSpec_SG u U H F tb EB y x (UB + 32) (EB + 24 * y) n j 3#64 v (P y) pu g.up (h.fix.frame g.up g.pt g.F1 g.F2 mu') ocu g.pt ((mu _).trans h.pt) ((ru _ (by decide)).trans h.sp) g.F8 g.F1 g.F2
      (by rw [u1]; decide) rfl u21 (by omega) (by omega) (by omega) ⟨(mu _).trans (h.vs y y1).1, (mu _).trans (h.vs y y1).2.1, (h.vs y y1).2.2⟩
      (by rw [fixA32]; exact ⟨(mu _).trans h.fx.1, (mu _).trans h.fx.2.1, h.fx.2.2⟩) u26 (by omega) ((mu _).trans h.j) hj hcu_hit
    have hc1 : cW1 = 370000 := rfl
    rw [List.map_cons, List.filter_cons_of_pos ni, e1]
    simp only [offP, hq y y1]
    have hfin : ∀ (t : MachineState) (κ j1 : Nat), RegsPreserved offClob u t → MemEqOutside (offR F (UB + 32)) u t → j1 ≤ j → κ ≤ 48 + 370000 * (j - j1) →
        t.pc = u.getReg .x1 → OC U (UB + 32) t → t.getReg .x26 = BitVec.ofNat 64 n → ub t 120 = BitVec.ofNat 64 j1 →
        Amt emuSignImage t (if (n + 1 == 1) = true then pure (.inl none) else offP c (accU (skipOK U.y) U.y U.cr) k l r ((ys.map fun y => (x, y)).filter (newI st)) (n + 1 - 1) j1)
          (10 * oldN st (ys.map fun y => (x, y)) + 60 * (n + 1) + 1 + 370000 * (j + 1) - 10 - κ) fun t' r' κ' m' => YPost U H F tb EB P x st (y :: ys) (n + 1) j s t' r' (10 + (κ + κ')) (1 + m') :=
      fun t κ j1 rt mt hj1 hκ pt' oct t26 tj => by
      have rst : RegsPreserved luClob s t := fun r hr => by rw [rt r (fun h => hr (by simp [luClob, h])), ru' r hr]
      have mst : MemEqOutside (offR F (UB + 32)) s t := fun z hz => (mt z hz).trans (mu z)
      have t8 : t.getReg .x8 = BitVec.ofNat 64 (hd1 ys) := by rw [rt _ (by decide), u8, h.ch.1]
      obtain ⟨w, kw, hkw, sw, pw, rw', mw⟩ := yF_run t (pt'.trans u1) n (hd1 ys) (by omega) hdl t26 t8
      have rsw : RegsPreserved luClob s w := fun r hr => (rw' r).trans (rst r hr)
      have msw : MemEqOutside (offR F (UB + 32)) s w := fun z hz => (mw z).trans (mst z hz)
      have ocw : OC U (UB + 32) w := oct.same fun q _ => rw' q
      refine Amt.mono (Q := fun t' r' κ' m' => YPost U H F tb EB P x st (y :: ys) (n + 1) j s t' r' (10 + (κ + κ')) (1 + m'))
        (Amt.steps (k1 := 2) (K := 10 * oldN st (ys.map fun y => (x, y)) + 60 * n + 1 + 370000 * (j1 + 1)) sw hkw hkw ?_) (bud3 hj1 hκ) (fun _ _ _ _ _ h => h)
      by_cases n0 : n = 0
      · rw [if_pos n0] at pw
        rw [if_pos (by simp [n0])]
        exact Amt.pure ⟨rsw.mono (by decide), msw, pw, by omega, by omega⟩
      rw [if_neg n0] at pw
      rw [if_neg (by simp [n0]), Nat.add_sub_cancel]
      by_cases e : ys = []
      · subst e
        rw [if_pos (by rfl)] at pw
        simp only [List.map_nil, List.filter_nil, offP]
        exact Amt.pure ⟨rsw, msw, pw, ocw, (rw' _).trans t26, (mw _).trans tj, by omega, by omega, hj1, by omega⟩
      · rw [if_neg (by rwa [h0])] at pw
        have hl := h.next g hy rsw (by rw [rw', rt _ (by decide), u8]) msw ocw ((rw' _).trans t26) ((mw _).trans tj)
        refine (row_run g hx hst hq ys n j1 w e pw hl (fun z hz => hy z (by simp [hz])) (by omega) (by omega) (by omega)).mono le_rfl fun t' r' κ' m' _ h' => ?_
        have := YPost.next g (y := y) (m1 := 1) (e := 0) (n := n + 1) (κ1 := 10 + κ + 2) rsw msw (by rw [List.map_cons, e1, Nat.zero_add]) rfl hj1 (by omega) h'
        rwa [show 10 + (κ + (2 + κ')) = 10 + κ + 2 + κ' by omega]
    refine (Amt.steps (k1 := 10) (K := 10 * oldN st (ys.map fun y => (x, y)) + 60 * (n + 1) + 1 + 370000 * (j + 1) - 10) su hku hku (Amt.bind one (by omega) ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
    rintro t a κ m hκ ⟨rfl, H⟩
    cases hd : decodeHWotsTarget U.y U.cr a with
    | none =>
      rw [hd] at H
      obtain ⟨a1, a2, a3⟩ := accU_none (ok := skipOK U.y) hd j
      rw [a1, a2, a3]
      obtain ⟨hκ0, rt, mt, p1, o1, n1, j1⟩ := H
      exact hfin t κ j rt mt le_rfl (by omega) p1 o1 n1 j1
    | some ds =>
      rw [hd] at H
      obtain ⟨a1, a2⟩ := accU_some (ok := skipOK U.y) hd j
      rw [a1]
      by_cases ok : skipOK U.y ds = true
      · simp only [if_pos ok, if_neg (by decide : (3#64 : Word) ≠ 0#64)] at H ⊢
        obtain ⟨rt, mt, pc1, h88, h120, h144, h9, h21, h23, hp2, hwd, hval⟩ := H
        obtain ⟨h18, h22⟩ := hp2 trivial
        have rst : RegsPreserved (.x9 :: .x18 :: .x22 :: .x23 :: luClob) s t := fun r hr =>
          (rt r (fun hh => hr (by revert hh; cases r <;> decide))).trans (ru.mono (c₂ := .x9 :: .x18 :: .x22 :: .x23 :: luClob) (by decide) r hr)
        have mst : MemEqOutside (hitMem H F (UB + 32)) s t := fun z hz => (mt z hz).trans (mu z)
        have hp_eq : hitPair (UB + 32) x y = (x, y) := by simp [hitPair]
        rw [hp_eq] at h88 h120
        exact Amt.pure ⟨rst, mst, pc1, by omega, by omega, ⟨y, by simp, rfl, ni, hval⟩, h88, h120, h144, h9,
          h21.trans (mu _), h23.trans (mu _), h18.trans (mu _), h22, ds, hd, ok, hwd⟩
      · obtain ⟨a3, a4⟩ := a2 (by simpa using ok)
        rw [a3, a4, if_neg ok]
        simp only [if_neg ok] at H
        by_cases j0 : j = 0
        · rw [if_pos j0] at H
          rw [if_pos (by simp [j0])]
          obtain ⟨rt, mt, pc1⟩ := H
          exact Amt.pure ⟨fun r hr => (rt r hr).trans (ru.mono (c₂ := uFailClob) (by decide) r hr), fun z hz => (mt z hz).trans (mu z), pc1, by omega, by omega⟩
        · rw [if_neg j0] at H
          rw [show (j == 0) = false by simpa using j0, Bool.false_or]
          obtain ⟨rt, mt, p1, o1, n1, j1⟩ := H
          exact hfin t κ (j - 1) rt mt (by omega) (by omega) p1 o1 n1 j1

/-! ### Start and end of a row -/

theorem hd1_lt16 {L : List Nat} {n : Nat} (h : ∀ x ∈ L, x < n) (hn : n < 2 ^ 16) : hd1 L < 2 ^ 16 := by
  cases L with
  | nil => decide
  | cons x L => have := h x (List.mem_cons_self ..); simp only [hd1]; omega
/-- First index of a bucket. -/
theorem lo32u {L : List Nat} {n : Nat} (h : ∀ x ∈ L, x < n) (hn : n < 2 ^ 16) : (BitVec.ofNat 64 (hd1 L + 2 ^ 32 * hd1 L.reverse) <<< 32) >>> 32 = BitVec.ofNat 64 (hd1 L) := by
  have h1 := hd1_lt16 h hn
  have h2 := hd1_lt16 (L := L.reverse) (fun x hx => h x (List.mem_reverse.1 hx)) hn
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega
theorem hd1_nil {L : List Nat} : hd1 L = 0 ↔ L = [] := by cases L <;> simp [hd1]

private theorem mul24_ofNat (n : Nat) : BitVec.ofNat 64 n * 24#64 = BitVec.ofNat 64 (24 * n) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mul_comm]

/-- Address of entry `x`, from the base minus 24. -/
theorem ent_adr {w : Word} {E x : Nat} (h : w + 24#64 = BitVec.ofNat 64 E) : BitVec.ofNat 64 (x + 1) * 24#64 + w = BitVec.ofNat 64 (E + 24 * x) := by
  rw [mul24_ofNat, show 24 * (x + 1) = 24 * x + 24 by omega, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 24), show BitVec.ofNat 64 24 = 24#64 from rfl, h, ← BitVec.ofNat_add, Nat.add_comm]

theorem x0_run (s : MachineState) (hpc : s.pc = u2P 28) (q : Nat) (hq : q < 2 ^ 64) (h : s.getReg .x18 = BitVec.ofNat 64 q) :
    ∃ t, Steps emuSignImage s 1 1 t ∧ t.pc = (if q = 0 then ufP else u2P 29) ∧ (∀ r, t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, u2_steps 28 1 xA (by decide) s hpc (by simp [Result.obligs, xA.res, Oblig.all]), ?_, fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp), SymState.memEq_of_nil rfl s _⟩
  simp only [Result.toState_pc, xA.res, E.eval, CmpOp.eval, h, beq_iff_eq]
  by_cases c : q = 0
  · rw [if_pos c, if_pos (by rw [c])] <;> decide
  · rw [if_neg c, if_neg (ofN_ne hq (by decide) c)] <;> decide

/-- The left entry `x` to the message block, and the first partner. `Y`: its bucket on the right. -/
theorem x_run (s : MachineState) (hpc : s.pc = u2P 29) (EL BU x β M : Nat) (w : Node) (Y : List Nat) (h2 : s.getReg .x18 = BitVec.ofNat 64 (x + 1)) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB)
    (w1 : ub s 152 + 24#64 = BitVec.ofNat 64 EL) (w2 : ub s 160 = BitVec.ofNat 64 (2 ^ β - 1)) (w3 : ub s 168 = BitVec.ofNat 64 BU) (hv : Val s (EL + 24 * x) w) (hβ : β ≤ 20)
    (hE : EL % 8 = 0 ∧ UB + 184 ≤ EL ∧ EL + 24 * x + 24 ≤ 2 ^ 24) (hU : BU % 8 = 0 ∧ UB + 184 ≤ BU ∧ BU + 8 * 2 ^ β ≤ 2 ^ 24)
    (hb : s.getMem (BitVec.ofNat 64 (BU + 8 * (w.toNat % 2 ^ β))) = BitVec.ofNat 64 (hd1 Y + 2 ^ 32 * hd1 Y.reverse)) (hY : ∀ y ∈ Y, y < M) (hM : M < 2 ^ 16) :
    ∃ t, Steps emuSignImage s 18 21 t ∧ t.pc = (if Y = [] then u2P 60 else u2P 47) ∧ t.getReg .x8 = BitVec.ofNat 64 (hd1 Y) ∧ RegsPreserved [.x6, .x7, .x8, .x28] s t ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (UB + 128) then BitVec.ofNat 64 x else if a = BitVec.ofNat 64 (UB + 112) then BitVec.ofNat 64 (EL + 24 * x) else if a = BitVec.ofNat 64 (UB + 24) then nodeLo1 w else if a = BitVec.ofNat 64 (UB + 16) then nodeLo0 w else s.getMem a := by
  have hB' : UB = 0x4900 := rfl
  have e1 : s.getReg .x18 * 24#64 + s.getMem (s.getReg .x27 + 152#64) = BitVec.ofNat 64 (EL + 24 * x) := by rw [h2, h27, ubA]; exact ent_adr w1
  have e8 : BitVec.ofNat 64 (EL + 24 * x) + 8#64 = BitVec.ofNat 64 (EL + 24 * x + 8) := (BitVec.ofNat_add ..).symm
  have sB : Steps emuSignImage s 6 9 _ := u2_steps 29 6 xB (by decide) s hpc (by
    have a0 : accessValid (s.getReg .x27 + 152#64) 8 = true := by rw [h27]; decide
    have a1 : accessValid (s.getReg .x18 * 24#64 + s.getMem (s.getReg .x27 + 152#64) + 0#64) 8 = true := by rw [e1, BitVec.add_zero]; exact av (by omega) (by omega)
    have a2 : accessValid (s.getReg .x18 * 24#64 + s.getMem (s.getReg .x27 + 152#64) + 8#64) 8 = true := by rw [e1, e8]; exact av (by omega) (by omega)
    exact ⟨a2, a1, a0⟩)
  have bP : (xB.res.toState s).pc = u2P 36 := by simp only [Result.toState_pc, xB.res, E.eval] <;> decide
  have b7 : (xB.res.toState s).getReg .x7 = nodeLo0 w := by
    change s.getMem (s.getReg .x18 * 24#64 + s.getMem (s.getReg .x27 + 152#64)) = _; rw [e1]; exact hv.1
  have b28 : (xB.res.toState s).getReg .x28 = nodeLo1 w := by
    change s.getMem (s.getReg .x18 * 24#64 + s.getMem (s.getReg .x27 + 152#64) + 8#64) = _; rw [e1, e8]; exact hv.2.1
  have b6 : (xB.res.toState s).getReg .x6 = BitVec.ofNat 64 (EL + 24 * x) := e1
  have bR : RegsPreserved [.x6, .x7, .x28] s (xB.res.toState s) := SymState.regsPreserved rfl s _
  have bM : ∀ a, (xB.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  generalize xB.res.toState s = u at *
  have u27 := (bR .x27 (by decide)).trans h27
  have u18 := (bR .x18 (by decide)).trans h2
  have sC : Steps emuSignImage u 5 5 _ := u2_steps 36 5 xC (by decide) u bP (by simp only [Result.obligs, xC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u27]; decide)
  have cP : (xC.res.toState u).pc = u2P 40 := by simp only [Result.toState_pc, xC.res, E.eval] <;> decide
  have cR : RegsPreserved [.x28] u (xC.res.toState u) := SymState.regsPreserved rfl u _
  have cM : ∀ a, (xC.res.toState u).getMem a = if a = BitVec.ofNat 64 (UB + 128) then BitVec.ofNat 64 x else if a = BitVec.ofNat 64 (UB + 112) then BitVec.ofNat 64 (EL + 24 * x) else if a = BitVec.ofNat 64 (UB + 24) then nodeLo1 w else if a = BitVec.ofNat 64 (UB + 16) then nodeLo0 w else s.getMem a := fun a => by
    rw [← ubA, ← ubA, ← ubA, ← ubA, ← u27, ← b6, ← b7, ← b28, ← ofN_dec (n := x), ← u18, ← bM a]; rfl
  generalize xC.res.toState u = v at *
  have v27 := (cR .x27 (by decide)).trans u27
  have v7 := (cR .x7 (by decide)).trans b7
  have k : ∀ y, y < 2 ^ 64 → UB + 136 ≤ y → v.getMem (BitVec.ofNat 64 y) = s.getMem (BitVec.ofNat 64 y) := fun y y0 y1 => by
    rw [cM, if_neg (ofN_ne y0 (by omega) (by omega)), if_neg (ofN_ne y0 (by omega) (by omega)), if_neg (ofN_ne y0 (by omega) (by omega)), if_neg (ofN_ne y0 (by omega) (by omega))]
  have m1 : v.getMem (v.getReg .x27 + 160#64) = BitVec.ofNat 64 (2 ^ β - 1) := by rw [v27, ubA, k _ (by omega) (by omega)]; exact w2
  have m2 : v.getMem (v.getReg .x27 + 168#64) = BitVec.ofNat 64 BU := by rw [v27, ubA, k _ (by omega) (by omega)]; exact w3
  have z1 : w.toNat % 2 ^ β < 2 ^ β := Nat.mod_lt _ (by positivity)
  have e2 : (v.getReg .x7 &&& v.getMem (v.getReg .x27 + 160#64)) <<< 3 + v.getMem (v.getReg .x27 + 168#64) = BitVec.ofNat 64 (BU + 8 * (w.toNat % 2 ^ β)) := by
    rw [v7, m1, m2, bucket_no _ hβ, ← BitVec.ofNat_add, Nat.add_comm]
  have d8 : (xD.res.toState v).getReg .x8 = BitVec.ofNat 64 (hd1 Y) := by
    change (extractWord32 (v.getMem ((v.getReg .x7 &&& v.getMem (v.getReg .x27 + 160#64)) <<< 3 + v.getMem (v.getReg .x27 + 168#64))) 0).zeroExtend 64 = _
    rw [lwu0, e2, k _ (by omega) (by omega), hb, lo32u hY hM]
  refine ⟨_, (sB.trans sC).trans (u2_steps 40 7 xD (by decide) v cP ?_), ?_, d8, fun r hr => ?_, fun a => (SymState.memEq_of_nil rfl v _ a).trans (cM a)⟩
  · have a0 : accessValid (v.getReg .x27 + 160#64) 8 = true := by rw [v27]; decide
    have a1 : accessValid (v.getReg .x27 + 168#64) 8 = true := by rw [v27]; decide
    have a2 : accessValid ((v.getReg .x7 &&& v.getMem (v.getReg .x27 + 160#64)) <<< 3 + v.getMem (v.getReg .x27 + 168#64) + 0#64) 4 = true := by rw [e2, BitVec.add_zero]; exact av4 (by omega) (by omega)
    have al : ((v.getReg .x7 &&& v.getMem (v.getReg .x27 + 160#64)) <<< 3 + v.getMem (v.getReg .x27 + 168#64)).toNat % 8 = 0 := by rw [e2, bv_ofNat_toNat_of_lt (by omega)]; omega
    exact ⟨al, a2, a1, a0⟩
  · have : (xD.res.toState v).pc = if ((xD.res.toState v).getReg .x8 == 0#64) = true then u2P 60 else u2P 47 := congrArg₂ (ite _) (by simp only [E.eval] <;> decide) (by simp only [E.eval] <;> decide)
    rw [this, d8]
    refine if_congr ?_ rfl rfl
    rw [beq_iff_eq, ← hd1_nil]
    have hl := hd1_lt16 hY hM
    exact ⟨fun h => by_contra fun c => ofN_ne (by omega) (by decide) c h, fun h => by rw [h]⟩
  · refine (SymState.regsPreserved (clob := [.x6, .x7, .x8, .x28]) rfl v _ r hr).trans ?_
    rw [cR.mono (c₂ := [.x6, .x7, .x8, .x28]) (by decide) r hr, bR.mono (c₂ := [.x6, .x7, .x8, .x28]) (by decide) r hr]

/-- After the initial count is in x26 the row can keep its left-entry pointer in slot 112. -/
theorem z_run (s : MachineState) (hpc : s.pc = u2P 60) (EL x : Nat)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (w1 : ub s 112 = BitVec.ofNat 64 (EL + 24 * x))
    (hE : EL % 8 = 0 ∧ EL + 24 * x + 24 ≤ 2 ^ 24) : ∃ t, Steps emuSignImage s 3 3 t ∧ t.pc = u2P 28 ∧ t.getReg .x18 = BitVec.ofNat 64 (fld 48 s EL x) ∧ RegsPreserved [.x6, .x7, .x18] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have e1 : s.getMem (s.getReg .x27 + 112#64) = BitVec.ofNat 64 (EL + 24 * x) := by rw [h27, ubA]; exact w1
  have e16 : BitVec.ofNat 64 (EL + 24 * x) + 16#64 = BitVec.ofNat 64 (EL + 24 * x + 16) := (BitVec.ofNat_add ..).symm
  have e22 : BitVec.ofNat 64 (EL + 24 * x) + 22#64 = BitVec.ofNat 64 (EL + 24 * x + 16) + 6#64 := by
    rw [← e16, BitVec.add_assoc]; rfl
  refine ⟨_, u2_steps 60 3 zA (by decide) s hpc ?_, by simp only [Result.toState_pc, zA.res, E.eval] <;> decide, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · have a0 : accessValid (s.getReg .x27 + 112#64) 8 = true := by rw [h27]; decide
    have a1a : (s.getMem (s.getReg .x27 + 112#64)).toNat % 8 = 0 := by
      rw [e1, bv_ofNat_toNat_of_lt (by omega)]; omega
    have a1 : accessValid (s.getMem (s.getReg .x27 + 112#64) + 22#64) 2 = true := by
      rw [e1, show BitVec.ofNat 64 (EL + 24 * x) + 22#64 = BitVec.ofNat 64 (EL + 24 * x + 16 + 6) from (BitVec.ofNat_add ..).symm]; exact av2 (by omega) (by omega)
    exact ⟨a1a, a1, a0⟩
  · change (extractHalfword (s.getMem (s.getMem (s.getReg .x27 + 112#64) + 16#64)) 3).zeroExtend 64 = _
    rw [lhu3, e1, e16, fld48u]; rfl

/-! ### All rows -/

/-- Memory of the two loops. -/
def u2L (F : Nat) : List (Nat × Nat) := [(UB + 16, UB + 48), (UB + 64, UB + 96), (UB + 112, UB + 136), (0x1260, 0x1310), (F - 48, F), (F + 136, F + 144), (0xfd8208, 0xfd8320)]

/-- Addresses and sizes of nodes 2 and 3. -/
structure N2 (T : Tab) (β : Nat) (l r : PSt) (ur : List Nat) : Prop where
  b20 : β ≤ 20
  el : T.eb 2 % 8 = 0 ∧ 0x190000 ≤ T.eb 2 ∧ T.eb 2 + 24 * l.es.length ≤ MS_TAB_END ∧ l.es.length < 2 ^ 16
  er : T.eb 3 % 8 = 0 ∧ 0x190000 ≤ T.eb 3 ∧ T.eb 3 + 24 * r.es.length ≤ MS_TAB_END ∧ r.es.length < 2 ^ 16
  ub : T.ub 3 % 8 = 0 ∧ 0x190000 ≤ T.ub 3 ∧ T.ub 3 + 8 * 2 ^ β ≤ MS_TAB_END
  ur : ∀ y ∈ ur, y < r.es.length

/-- At `u2_x`: the left entries `L` are left. -/
structure X2 (T : Tab) (U : Up) (β st : Nat) (l r : PSt) (ur L : List Nat) (n j : Nat) (s : MachineState) : Prop where
  fix : UFix U s
  oc : OC U (UB + 32) s
  sp : s.getReg .x2 = BitVec.ofNat 64 T.F
  s9 : s.getReg .x25 + 24#64 = BitVec.ofNat 64 (T.eb 3)
  s2 : s.getReg .x18 = BitVec.ofNat 64 (hd1 L)
  s8 : s.getReg .x24 = BitVec.ofNat 64 ((st + 1) / 2)
  s6 : s.getReg .x22 = BitVec.ofNat 64 (st / 2)
  n : s.getReg .x26 = BitVec.ofNat 64 n
  j : ub s 120 = BitVec.ofNat 64 j
  pt : ub s 136 = BitVec.ofNat 64 (UB + 32)
  w1 : ub s 152 + 24#64 = BitVec.ofNat 64 (T.eb 2)
  w2 : ub s 160 = BitVec.ofNat 64 (2 ^ β - 1)
  w3 : ub s 168 = BitVec.ofNat 64 (T.ub 3)
  chL : Chain 48 s (T.eb 2) L
  vl : ∀ x < l.es.length, Val s (T.eb 2 + 24 * x) (l.at' x)
  vr : ∀ y < r.es.length, Val s (T.eb 3 + 24 * y) (r.at' y)
  bk : Bkts 48 s (T.ub 3) (T.eb 3) β r.es ur
  h19 : s.getReg .x19 = BitVec.ofNat 64 T.hp
  hF104 : s.getMem (BitVec.ofNat 64 (T.F + 104)) = BitVec.ofNat 64 T.tb
  hw : ub s 144 = 3#64

theorem u2L_out {T : Tab} {U : Up} (g : GU T U) {s t : MachineState} (h : MemEqOutside (u2L T.F) s t) (a : Nat) (ha : UB + 136 ≤ a ∧ a < MS_TAB_END) :
    t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
  have hB : UB = 0x4900 := rfl
  have hTE : MS_TAB_END = 0xdd3000 := rfl; have h1 := g.nums; have h2 := g.F; have h3 := g.F2
  refine h _ ?_
  rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [u2L, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega
theorem u2L_u1 {F : Nat} {s t : MachineState} (h : MemEqOutside (u2L F) s t) : MemEqOutside (u1R0 F) s t := fun x hx => h x (by
  simp only [u1R0, u2L, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx ⊢; omega)

theorem u2L_sub {T : Tab} {s t : MachineState} (h : MemEqOutside (u2L T.F) s t) : MemEqOutside (u2R T) s t := fun x hx => h x (by
  simp only [u2R, u2L, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx ⊢; omega)

/-- What no row changes. -/
theorem X2.move {T : Tab} {U : Up} (g : GU T U) {β st : Nat} {l r : PSt} {ur L L' : List Nat} {n j n' j' : Nat} (G : N2 T β l r ur) {s t : MachineState} (h : X2 T U β st l r ur L n j s)
    (hr : RegsPreserved (.x18 :: luClob) s t) (hm : MemEqOutside (u2L T.F) s t) (oc : OC U (UB + 32) t) (hn : t.getReg .x26 = BitVec.ofNat 64 n') (hj : ub t 120 = BitVec.ofNat 64 j')
    (h2 : t.getReg .x18 = BitVec.ofNat 64 (hd1 L')) (hc : Chain 48 s (T.eb 2) L') (hL : ∀ x ∈ L', x < l.es.length) : X2 T U β st l r ur L' n' j' t := by
  have hB : UB = 0x4900 := rfl
  have e1 := G.el; have e2 := G.er; have e3 := G.ub; have hE := tabE
  have o := u2L_out g hm
  have p := Nat.two_pow_pos β
  refine ⟨g.fix (u2L_u1 hm) h.fix, oc, (hr _ (by decide)).trans h.sp, by rw [hr _ (by decide)]; exact h.s9, h2, (hr _ (by decide)).trans h.s8, (hr _ (by decide)).trans h.s6, hn, hj,
    (o (UB + 136) (by omega)).trans h.pt, ?_, (o (UB + 160) (by omega)).trans h.w2, (o (UB + 168) (by omega)).trans h.w3, Chain.frameZ (n := l.es.length) (fun y hy => o _ (by omega)) L' hL hc,
    fun x hx => ⟨(o _ (by omega)).trans (h.vl x hx).1, (o _ (by omega)).trans (h.vl x hx).2.1, (h.vl x hx).2.2⟩, fun x hx => ⟨(o _ (by omega)).trans (h.vr x hx).1, (o _ (by omega)).trans (h.vr x hx).2.1, (h.vr x hx).2.2⟩,
    fun z hz => ⟨(o _ (by omega)).trans (h.bk z hz).1, Chain.frameZ (n := r.es.length) (fun y hy => o _ (by omega)) _ (fun y hy => G.ur y (List.mem_of_mem_filter hy)) (h.bk z hz).2⟩,
    (hr _ (by decide)).trans h.h19, (hm _ (by have := g.nums; have := g.F; rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [u2L, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)).trans h.hF104, (o (UB + 144) (by omega)).trans h.hw⟩
  rw [ub, o _ (by omega)]; exact h.w1

/-- The pairs of one left entry are its bucket on the right. -/
theorem pairs_row (β : Nat) (l r : PSt) (x : Nat) (L ur : List Nat) :
    pairsP β l r (x :: L) ur = (inB β r.es ur ((l.at' x).toNat % 2 ^ β)).map (fun y => (x, y)) ++ pairsP β l r L ur := by
  unfold pairsP inB
  rw [List.flatMap_cons]
  congr 2
  refine List.filter_congr fun y _ => ?_
  unfold agree PSt.at'
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact eq_comm

/-- End of the two loops. -/
def XPost (T : Tab) (U : Up) (β st : Nat) (l r : PSt) (ur L : List Nat) (n j : Nat) (s t : MachineState) (y : Option ((Nat × Nat) × BitVec 256) ⊕ (Nat × Nat)) (κ m : Nat) : Prop :=
  m ≤ n ∧ κ ≤ 30 * L.length + 10 * oldN st (pairsP β l r L ur) + 60 * m + 1 + 370000 * (j + 1) ∧
  match y with
  | .inl (some (p, a)) => RegsPreserved (.x9 :: .x18 :: .x22 :: .x23 :: luClob) s t ∧ MemEqOutside (u2R T) s t ∧
      t.pc = ad NAT_PC_ms_search 82 ∧ p ∈ (pairsP β l r L ur).filter (newI st) ∧
      Val t (UB + 16) (l.at' p.1) ∧ Val t (UB + 32) (r.at' p.2) ∧
      t.getMem (BitVec.ofNat 64 (T.hp + 88)) = BitVec.ofNat 64 p.1 ∧ t.getMem (BitVec.ofNat 64 (T.hp + 120)) = BitVec.ofNat 64 p.2 ∧
      ub t 144 = 1#64 ∧ t.getReg .x9 = BitVec.ofNat 64 T.tb ∧
      t.getReg .x21 = s.getMem (BitVec.ofNat 64 (T.tb + 8)) ∧ t.getReg .x23 = s.getMem (BitVec.ofNat 64 (T.tb + 16)) ∧
      t.getReg .x18 = ub s 176 ∧ t.getReg .x22 = BitVec.ofNat 64 0x110000 ∧
      ∃ ds, decodeHWotsTarget U.y U.cr a = some ds ∧ skipOK U.y ds = true ∧ WDigs t ds (htL U.y)
  | _ => RegsPreserved uFailClob s t ∧ MemEqOutside (u2L T.F) s t ∧ t.pc = ufP

theorem bud4 {o1 o2 R n n' m j j1 κ : Nat} (h : j1 ≤ j) (hn : n' + m = n) (hκ : κ ≤ 10 * o1 + 60 * m + 1 + 370000 * (j - j1)) :
    6 + (30 * R + 10 * o2 + 60 * n' + 1 + 370000 * (j1 + 1)) ≤ 30 * (R + 1) + 10 * (o1 + o2) + 60 * n + 1 + 370000 * (j + 1) - 22 - κ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left] at hκ
  have e : 370000 * (j1 + d + 1) = 370000 * (j1 + 1) + 370000 * d := by ring
  rw [e]
  generalize 370000 * (j1 + 1) = x at *
  generalize 370000 * d = y at *
  omega

theorem bud5 {o1 o2 R n' m m' j j1 κ κ' : Nat} (h : j1 ≤ j) (hκ : κ ≤ 10 * o1 + 60 * m + 1 + 370000 * (j - j1)) (hκ' : κ' ≤ 30 * R + 10 * o2 + 60 * m' + 1 + 370000 * (j1 + 1)) :
    22 + (κ + (6 + κ')) ≤ 30 * (R + 1) + 10 * (o1 + o2) + 60 * (m + m') + 1 + 370000 * (j + 1) := by
  have := n'
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left] at hκ
  have e : 370000 * (j1 + d + 1) = 370000 * (j1 + 1) + 370000 * d := by ring
  rw [e]
  generalize 370000 * (j1 + 1) = x at *
  generalize 370000 * d = y at *
  omega

theorem bud6 (R o1 o2 n J : Nat) : 10 * o1 + 60 * n + 1 + J ≤ 30 * (R + 1) + 10 * (o1 + o2) + 60 * n + 1 + J - 22 := by omega
theorem bud7 (R o1 o2 n J : Nat) : 22 + (30 * (R + 1) + 10 * (o1 + o2) + 60 * n + 1 + J - 22) ≤ 30 * (R + 1) + 10 * (o1 + o2) + 60 * n + 1 + J := by omega

theorem rows_run {T : Tab} {U : Up} (g : GU T U) {c : Ctx} {k β st : Nat} {l r : PSt} {ur : List Nat} (G : N2 T β l r ur) (hst : st < 2 ^ 17) (hc : ∀ v w, c.ask k 0 0 v w = wireHWots U.y U.tree U.lf 0 v w) :
    ∀ (L : List Nat) (n j : Nat) (s : MachineState), s.pc = u2P 28 → X2 T U β st l r ur L n j s → (∀ x ∈ L, x < l.es.length) → 1 ≤ n → n < 2 ^ 32 → j < 2 ^ 32 →
      Amt emuSignImage s (offP c (accU (skipOK U.y) U.y U.cr) k l r ((pairsP β l r L ur).filter (newI st)) n j) (30 * L.length + 10 * oldN st (pairsP β l r L ur) + 60 * n + 1 + 370000 * (j + 1))
        (XPost T U β st l r ur L n j s)
  | [], n, j, s, hpc, h, _, hn, _, _ => by
    obtain ⟨t, st', pt, rt, mt⟩ := x0_run s hpc 0 (by decide) h.s2
    rw [if_pos rfl] at pt
    simp only [pairsP, List.flatMap_nil, List.filter_nil, offP]
    refine Amt.mono (Q := XPost T U β st l r ur [] n j s) (Amt.steps (k1 := 1) (K := 0) st' le_rfl le_rfl (Amt.pure ?_)) (by omega) (fun _ _ _ _ _ h => h)
    exact ⟨Nat.zero_le _, by omega, fun q _ => rt q, fun a _ => mt a, pt⟩
  | x :: L, n, j, s, hpc, h, hL, hn, hn', hj => by
    have hB : UB = 0x4900 := rfl
    have e1 := G.el; have e2 := G.er; have e3 := G.ub; have hE := tabE; have hTE : MS_TAB_END = 0xdd3000 := rfl; have h1 := g.nums; have h2 := g.F; have h3 := g.F2; have h4 := g.hp; have h5 := g.tb
    have hTE' : MS_TAB_END ≤ 2 ^ 24 := by decide
    have xl := hL x (by simp)
    obtain ⟨Y, hY⟩ : ∃ Y, Y = inB β r.es ur ((l.at' x).toNat % 2 ^ β) := ⟨_, rfl⟩
    have Yl : ∀ y ∈ Y, y < r.es.length := fun y hy => G.ur y (by rw [hY] at hy; exact List.mem_of_mem_filter hy)
    have z1 : (l.at' x).toNat % 2 ^ β < 2 ^ β := Nat.mod_lt _ (by positivity)
    have bk := h.bk _ z1
    rw [← hY] at bk
    have gp : GP U T.hp T.F T.tb (UB + 32) (T.eb 3) r.es.length :=
      ⟨g.up, .inr rfl, h1.1, by omega, h2, e2.1, by omega, e2.2.2.1, e2.2.2.2, ⟨h1.2.2.2.2.2.2.2.1, by omega, by omega⟩, ⟨h1.2.2.2.2.2.1, h5, by omega⟩⟩
    obtain ⟨s1, q1, p1, r1, m1⟩ := x0_run s hpc (x + 1) (by omega) h.s2
    rw [if_neg (by omega)] at p1
    obtain ⟨u, q2, pu, u8, ru, mu⟩ := x_run s1 p1 (T.eb 2) (T.ub 3) x β r.es.length (l.at' x) Y ((r1 _).trans h.s2) ((r1 _).trans h.oc.s11) (by rw [ub, m1]; exact h.w1) ((m1 _).trans h.w2) ((m1 _).trans h.w3)
      ⟨(m1 _).trans (h.vl x xl).1, (m1 _).trans (h.vl x xl).2.1, (h.vl x xl).2.2⟩ G.b20 (by omega) (by omega) ((m1 _).trans bk.1) Yl e2.2.2.2
    have rsu : RegsPreserved luClob s u := fun q hq => (ru.mono (c₂ := luClob) (by decide) q hq).trans (r1 q)
    have rsu' : ∀ q, q ∉ [Reg.x6, .x7, .x8, .x28] → u.getReg q = s.getReg q := fun q hq => (ru q hq).trans (r1 q)
    have msu : MemEqOutside (u2L T.F) s u := fun a ha => by
      simp only [u2L, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
      rw [mu, if_neg, if_neg, if_neg, if_neg, m1] <;> (rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at ha; omega)
    have ku : ∀ y, y < 2 ^ 64 → (UB + 120 ≤ y ∧ y < UB + 128 ∨ UB + 136 ≤ y) → u.getMem (BitVec.ofNat 64 y) = s.getMem (BitVec.ofNat 64 y) := fun y y0 y1 => by
      rw [mu, if_neg (ofN_ne y0 (by omega) (by omega)), if_neg (ofN_ne y0 (by omega) (by omega)), if_neg (ofN_ne y0 (by omega) (by omega)), if_neg (ofN_ne y0 (by omega) (by omega)), m1]
    have ocu : OC U (UB + 32) u := h.oc.same fun q hq => rsu' q (by revert hq; cases q <;> decide)
    have u26 : u.getReg .x26 = BitVec.ofNat 64 n := (rsu' _ (by decide)).trans h.n
    have uj : ub u 120 = BitVec.ofNat 64 j := (ku _ (by omega) (by omega)).trans h.j
    have uv : Val u (UB + 16) (l.at' x) := ⟨by rw [mu, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_neg (ofN_ne (by omega) (by omega) (by omega)), if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl],
      by rw [mu, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl], (h.vl x xl).2.2⟩
    have u128 : ub u 128 = BitVec.ofNat 64 x := by rw [ub, mu, if_pos rfl]
    have u18 : u.getReg .x18 = BitVec.ofNat 64 (x + 1) := (rsu' _ (by decide)).trans h.s2
    have row : Amt emuSignImage u (offP c (accU (skipOK U.y) U.y U.cr) k l r ((Y.map fun y => (x, y)).filter (newI st)) n j) (10 * oldN st (Y.map fun y => (x, y)) + 60 * n + 1 + 370000 * (j + 1))
        (YPost U T.hp T.F T.tb (T.eb 3) r.at' x st Y n j u) := by
      by_cases e : Y = []
      · subst e
        rw [if_pos rfl] at pu
        simp only [List.map_nil, List.filter_nil, offP, oldN, List.filter_nil, List.length_nil]
        exact (Amt.pure (Q := YPost U T.hp T.F T.tb (T.eb 3) r.at' x st [] n j u) (show YPost U T.hp T.F T.tb (T.eb 3) r.at' x st [] n j u u (.inr (n, j)) 0 0 from ⟨fun _ _ => rfl, fun _ _ => rfl, pu, ocu, u26, uj, hn, rfl, le_rfl, Nat.zero_le _⟩)).mono (Nat.zero_le _) (fun _ _ _ _ _ h => h)
      · rw [if_neg e] at pu
        exact row_run gp (by omega) hst (fun y _ => by simp [msgQ, hc]) Y n j u e pu ⟨g.fix (u2L_u1 msu) h.fix, ocu, (rsu' _ (by decide)).trans h.sp, by rw [rsu' _ (by decide)]; exact h.s9, u8,
          Chain.frameZ (n := r.es.length) (fun y hy => ku _ (by omega) (by omega)) Y Yl bk.2, uv, (ku _ (by omega) (by omega)).trans h.pt, u26, uj,
          fun y hy => ⟨(ku _ (by omega) (by omega)).trans (h.vr y hy).1, (ku _ (by omega) (by omega)).trans (h.vr y hy).2.1, (h.vr y hy).2.2⟩, u18, (rsu' _ (by decide)).trans h.s8, (rsu' _ (by decide)).trans h.s6,
          (rsu' _ (by decide)).trans h.h19, (ku _ (by omega) (by omega)).trans h.hF104, u128, (ku _ (by omega) (by omega)).trans h.hw⟩ Yl hn hn' hj
    have hp := pairs_row β l r x L ur
    rw [← hY] at hp
    have ho := oldN_append st (Y.map fun y => (x, y)) (pairsP β l r L ur)
    rw [hp, List.filter_append, offP_append, ho, List.length_cons]
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = 30 * (L.length + 1) + 10 * (oldN st (Y.map fun y => (x, y)) + oldN st (pairsP β l r L ur)) + 60 * n + 1 + 370000 * (j + 1) - 22 := ⟨_, rfl⟩
    have q12 : Steps emuSignImage s 19 22 u := q1.trans q2
    have hZ1 : 10 * oldN st (Y.map fun y => (x, y)) + 60 * n + 1 + 370000 * (j + 1) ≤ Z := by rw [hZ]; exact bud6 ..
    have hZ2 : 22 + Z ≤ 30 * (L.length + 1) + 10 * (oldN st (Y.map fun y => (x, y)) + oldN st (pairsP β l r L ur)) + 60 * n + 1 + 370000 * (j + 1) := by rw [hZ]; exact bud7 ..
    refine Amt.mono (Q := XPost T U β st l r ur (x :: L) n j s) (Amt.steps (k1 := 22) (K := Z) q12 (by decide) (by decide) (Amt.bind row hZ1 ?_)) hZ2 (fun _ _ _ _ _ h => h)
    subst hZ
    rintro t y κ m hκ H
    rcases y with (_ | ⟨p, a⟩) | ⟨n', j'⟩
    · obtain ⟨rt, mt, a1, a2, a3⟩ := H
      have mst : MemEqOutside (u2L T.F) s t := fun a ha => (mt a (by
        simp only [u2L, offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha ⊢; omega)).trans (msu a ha)
      exact Amt.pure ⟨by omega, by rw [hp, ho, List.length_cons]; omega, fun q hq => (rt q hq).trans (rsu.mono (c₂ := uFailClob) (by decide) q hq), mst, a1⟩
    · obtain ⟨rt, mt, a1, a2, a3, ⟨y, b1, rfl, b2, b4⟩, h88, h120, h144, h9, h21, h23, h18, h22, a5⟩ := H
      have msu_r : MemEqOutside (u2R T) s u := u2L_sub msu
      have mst : MemEqOutside (u2R T) s t := fun z hz => (mt z (by
        simp only [u2R, hitMem, offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hz ⊢; omega)).trans (msu_r z hz)
      have rst : RegsPreserved (.x9 :: .x18 :: .x22 :: .x23 :: luClob) s t := fun q hq =>
        (rt q hq).trans (rsu q (fun hh => hq (by revert hh; cases q <;> decide)))
      have uv_t : Val t (UB + 16) (l.at' x) := by
        have kt16 : ∀ z, UB + 16 ≤ z → z < UB + 32 → t.getMem (BitVec.ofNat 64 z) = u.getMem (BitVec.ofNat 64 z) := fun z z1 z2 =>
          mt _ (by simp only [hitMem, offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
        exact ⟨(kt16 (UB + 16) le_rfl (by decide)).trans uv.1, (kt16 (UB + 16 + 8) (by decide) (by decide)).trans uv.2.1, uv.2.2⟩
      refine Amt.pure ⟨by omega, by rw [hp, ho, List.length_cons]; omega, rst, mst, a1, ?_, uv_t, b4, h88, h120, h144, h9,
        h21.trans (ku (T.tb + 8) (by omega) (by omega)), h23.trans (ku (T.tb + 16) (by omega) (by omega)),
        h18.trans (ku (UB + 176) (by omega) (by omega)), h22, a5⟩
      rw [hp, List.filter_append]
      exact List.mem_append_left _ (List.mem_filter.2 ⟨List.mem_map_of_mem b1, b2⟩)
    · obtain ⟨rt, mt, a1, a0, a2, a3, a4, a5, a6, a7⟩ := H
      have mst : MemEqOutside (u2L T.F) s t := fun a ha => (mt a (by
        simp only [u2L, offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha ⊢; omega)).trans (msu a ha)
      have rst : RegsPreserved luClob s t := fun q hq => (rt q hq).trans (rsu q hq)
      have rst' : RegsPreserved (.x18 :: luClob) s t := rst.mono (fun _ h => List.mem_cons_of_mem _ h)
      have t112 : ub t 112 = BitVec.ofNat 64 (T.eb 2 + 24 * x) := by
        have keep : ub t 112 = ub u 112 := by
          refine mt _ ?_
          rw [bv_ofNat_toNat_of_lt (by omega)]
          simp only [offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
          omega
        rw [keep, ub, mu, if_neg (by decide), if_pos rfl]
      obtain ⟨w, q3, pw, w18, rw', mw⟩ := z_run t a1 (T.eb 2) x a0.s11 t112 (by omega)
      have f48 : fld 48 t (T.eb 2) x = hd1 L := by
        rw [← h.chL.1]; unfold fld lw; rw [u2L_out g mst _ (by omega)]
      rw [f48] at w18
      have rsw : RegsPreserved (.x18 :: luClob) s w := fun q hq => (rw'.mono (c₂ := .x18 :: luClob) (by decide) q hq).trans (rst' q hq)
      have msw : MemEqOutside (u2L T.F) s w := fun a ha => (mw a).trans (mst a ha)
      have hw := h.move g G (L' := L) rsw msw (a0.same fun q hq => rw' q (by revert hq; cases q <;> decide)) ((rw' _ (by decide)).trans a2) ((mw _).trans a3) w18 h.chL.2 (fun z hz => hL z (by simp [hz]))
      have key := rows_run g G hst hc L n' j' w pw hw (fun z hz => hL z (by simp [hz])) a4 (by omega) (by omega)
      refine Amt.mono (Q := fun t' y' κ' m' => XPost T U β st l r ur (x :: L) n j s t' y' (22 + (κ + κ')) (m + m'))
        (Amt.steps (k1 := 6) (K := 30 * L.length + 10 * oldN st (pairsP β l r L ur) + 60 * n' + 1 + 370000 * (j' + 1)) q3 (by decide) (by decide) (key.mono le_rfl ?_)) (bud4 a6 a5 a7) (fun _ _ _ _ _ h => h)
      rintro t' y' κ' m' - ⟨b3, b4, b5⟩
      refine ⟨by omega, by rw [hp, ho, List.length_cons]; exact bud5 (n' := n') a6 a7 b4, ?_⟩
      rcases y' with (_ | ⟨p, a⟩) | ⟨n'', j''⟩
      · obtain ⟨br, bm, bpc⟩ := b5
        exact ⟨fun q hq => (br q hq).trans (rsw.mono (c₂ := uFailClob) (by decide) q hq), fun a ha => (bm a ha).trans (msw a ha), bpc⟩
      · obtain ⟨br, bm, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ := b5
        exact ⟨fun q hq => (br q hq).trans (rsw q (fun hh => hq (by revert hh; cases q <;> decide))), fun a ha => (bm a ha).trans (u2L_sub msw a ha),
          c1, by rw [hp, List.filter_append]; exact List.mem_append_right _ c2, c3, c4, c5, c6, c7, c8,
          c9.trans (msw _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [u2L, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)),
          c10.trans (msw _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [u2L, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)),
          c11.trans (u2L_out g msw (UB + 176) (by omega)), c12, c13⟩
      · obtain ⟨br, bm, bpc⟩ := b5
        exact ⟨fun q hq => (br q hq).trans (rsw.mono (c₂ := uFailClob) (by decide) q hq), fun a ha => (bm a ha).trans (msw a ha), bpc⟩

/-! ### Start -/

/-- Half-steps of the root, then `ms_kids` for both bases. -/
theorem bA_run (s : MachineState) (hpc : s.pc = u2P 0) (st : Nat) (hst : st < 2 ^ 17) (h22 : s.getReg .x22 = BitVec.ofNat 64 0x110000) (hm : s.getMem (BitVec.ofNat 64 (Tab.sa 1 + 8)) = BitVec.ofNat 64 st) :
    ∃ t, Steps emuSignImage s 9 9 t ∧ t.pc = ad NAT_PC_ms_search 366 ∧ t.getReg .x1 = u2P 9 ∧ t.getReg .x27 = BitVec.ofNat 64 UB ∧ t.getReg .x24 = BitVec.ofNat 64 ((st + 1) / 2) ∧
      t.getReg .x22 = BitVec.ofNat 64 (st / 2) ∧ t.getReg .x10 = BitVec.ofNat 64 (2 ^ 64 - 1) ∧ t.getReg .x11 = BitVec.ofNat 64 (2 ^ 64 - 1) ∧
      RegsPreserved [.x1, .x5, .x10, .x11, .x22, .x24, .x27] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e : s.getMem (s.getReg .x22 + 40#64) = BitVec.ofNat 64 st := by rw [h22, show BitVec.ofNat 64 0x110000 + 40#64 = BitVec.ofNat 64 (Tab.sa 1 + 8) by decide, hm]
  have sh1 : ∀ x, x < 2 ^ 18 → BitVec.ofNat 64 x >>> 1 = BitVec.ofNat 64 (x / 2) := fun x hx => by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  refine ⟨_, u2_steps 0 9 bA (by decide) s hpc ?_, by simp only [Result.toState_pc, bA.res, E.eval] <;> decide, by simp only [Result.toState_getReg, bA.res, RegFile.get, E.eval] <;> decide,
    by simp only [Result.toState_getReg, bA.res, RegFile.get, E.eval] <;> decide, ?_, ?_, by simp only [Result.toState_getReg, bA.res, RegFile.get, E.eval] <;> decide,
    by simp only [Result.toState_getReg, bA.res, RegFile.get, E.eval] <;> decide, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.obligs, bA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h22]; decide
  · change (s.getMem (s.getReg .x22 + 40#64) + 1#64) >>> 1 = _
    rw [e, show BitVec.ofNat 64 st + 1#64 = BitVec.ofNat 64 (st + 1) from (BitVec.ofNat_add ..).symm, sh1 _ (by omega)]
  · change s.getMem (s.getReg .x22 + 40#64) >>> 1 = _
    rw [e, sh1 _ (by omega)]

private theorem sll_add2 (w5 w7 : Word) : w7 + (1#64 <<< (w5.toNat % 64)) + (1#64 <<< (w5.toNat % 64)) = BinOp.sll.eval 2#64 w5 + w7 := by
  simp only [BinOp.eval]
  have h1 : (1#64 <<< (w5.toNat % 64)) + (1#64 <<< (w5.toNat % 64)) = 2#64 <<< (w5.toNat % 64) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    have : 2 ^ (w5.toNat % 64) = 1 * 2 ^ (w5.toNat % 64) := by ring
    omega
  rw [BitVec.add_assoc, h1, BitVec.add_comm]

private theorem sll_add3 (w5 w7 : Word) : w7 + (1#64 <<< (w5.toNat % 64)) + (1#64 <<< (w5.toNat % 64)) + (1#64 <<< (w5.toNat % 64)) = BinOp.sll.eval 3#64 w5 + w7 := by
  simp only [BinOp.eval]
  have h1 : (1#64 <<< (w5.toNat % 64)) + (1#64 <<< (w5.toNat % 64)) + (1#64 <<< (w5.toNat % 64)) = 3#64 <<< (w5.toNat % 64) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    omega
  rw [BitVec.add_assoc w7, BitVec.add_assoc w7, h1, BitVec.add_comm]

/-- Bases, mask and bucket table to the block. -/
theorem bB_run (s : MachineState) (hpc : s.pc = u2P 9) (tb : Nat) (w3 w5 w7 : Word) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (h9 : s.getReg .x9 = BitVec.ofNat 64 tb)
    (ht : tb % 8 = 0 ∧ UB + 184 ≤ tb ∧ tb + 128 ≤ 2 ^ 24) (m3 : s.getMem (BitVec.ofNat 64 (tb + 88)) = w3) (m5 : s.getMem (BitVec.ofNat 64 (tb + 104)) = w5) (m7 : s.getMem (BitVec.ofNat 64 (tb + 120)) = w7) :
    ∃ t, Steps emuSignImage s 12 12 t ∧ t.pc = u2P 22 ∧ t.getReg .x25 = s.getReg .x11 ∧ t.getReg .x5 = BinOp.sll.eval 2#64 w5 + w7 ∧ RegsPreserved [.x5, .x6, .x7, .x25] s t ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (UB + 168) then BinOp.sll.eval 3#64 w5 + w7 else if a = BitVec.ofNat 64 (UB + 160) then w3 else if a = BitVec.ofNat 64 (UB + 152) then s.getReg .x10 else s.getMem a := by
  have hB' : UB = 0x4900 := rfl
  have tA : ∀ k, BitVec.ofNat 64 tb + BitVec.ofNat 64 k = BitVec.ofNat 64 (tb + k) := fun k => (BitVec.ofNat_add ..).symm
  have s1 : Steps emuSignImage s 2 2 _ := u2_steps 9 2 bB (by decide) s hpc (by simp only [Result.obligs, bB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h27]; decide)
  have p1 : (bB.res.toState s).pc = u2P 11 := by simp only [Result.toState_pc, bB.res, E.eval] <;> decide
  have a25 : (bB.res.toState s).getReg .x25 = s.getReg .x11 := by simp only [Result.toState_getReg, bB.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]
  have r1 : RegsPreserved [.x25] s (bB.res.toState s) := SymState.regsPreserved rfl s _
  have M1 : ∀ a, (bB.res.toState s).getMem a = if a = BitVec.ofNat 64 (UB + 152) then s.getReg .x10 else s.getMem a := fun a => by rw [← ubA, ← h27]; rfl
  generalize bB.res.toState s = u at *
  have u27 := (r1 .x27 (by decide)).trans h27
  have u9 := (r1 .x9 (by decide)).trans h9
  have c1 : u.getReg .x9 + 88#64 = BitVec.ofNat 64 (tb + 88) := by rw [u9]; exact tA 88
  have s2 : Steps emuSignImage u 2 2 _ := u2_steps 11 2 bC (by decide) u p1 (by
    have a0 : accessValid (u.getReg .x9 + 88#64) 8 = true := by rw [c1]; exact av (by omega) (by omega)
    have a1 : accessValid (u.getReg .x27 + 160#64) 8 = true := by rw [u27]; decide
    exact ⟨a1, a0⟩)
  have p2 : (bC.res.toState u).pc = u2P 13 := by simp only [Result.toState_pc, bC.res, E.eval] <;> decide
  have r2 : RegsPreserved [.x5] u (bC.res.toState u) := SymState.regsPreserved rfl u _
  have M2 : ∀ a, (bC.res.toState u).getMem a = if a = BitVec.ofNat 64 (UB + 160) then w3 else u.getMem a := fun a => by
    have : u.getMem (u.getReg .x9 + 88#64) = w3 := by rw [c1, M1, if_neg (ofN_ne (by omega) (by omega) (by omega)), m3]
    rw [← ubA, ← u27, ← this]; rfl
  generalize bC.res.toState u = v at *
  have v27 := (r2 .x27 (by decide)).trans u27
  have v9 := (r2 .x9 (by decide)).trans u9
  have c5 : v.getReg .x9 + 104#64 = BitVec.ofNat 64 (tb + 104) := by rw [v9]; exact tA 104
  have c7 : v.getReg .x9 + 120#64 = BitVec.ofNat 64 (tb + 120) := by rw [v9]; exact tA 120
  have l5 : v.getMem (v.getReg .x9 + 104#64) = w5 := by rw [c5, M2, if_neg (ofN_ne (by omega) (by omega) (by omega)), M1, if_neg (ofN_ne (by omega) (by omega) (by omega)), m5]
  have l7 : v.getMem (v.getReg .x9 + 120#64) = w7 := by rw [c7, M2, if_neg (ofN_ne (by omega) (by omega) (by omega)), M1, if_neg (ofN_ne (by omega) (by omega) (by omega)), m7]
  have r3 : RegsPreserved [.x5, .x6, .x7] v (bD.res.toState v) := SymState.regsPreserved rfl v _
  refine ⟨_, (s1.trans s2).trans (u2_steps 13 8 bD (by decide) v p2 ?_), by simp only [Result.toState_pc, bD.res, E.eval] <;> decide, by rw [r3 _ (by decide), r2 _ (by decide), a25], ?_,
    fun r hr => ?_, fun a => ?_⟩
  · have a0 : accessValid (v.getReg .x9 + 104#64) 8 = true := by rw [c5]; exact av (by omega) (by omega)
    have a1 : accessValid (v.getReg .x9 + 120#64) 8 = true := by rw [c7]; exact av (by omega) (by omega)
    have a2 : accessValid (v.getReg .x27 + 168#64) 8 = true := by rw [v27]; decide
    exact ⟨a2, a1, a0⟩
  · simp only [Result.toState_getReg, bD.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, l5, l7]
    exact sll_add2 w5 w7
  · rw [r3.mono (c₂ := [.x5, .x6, .x7, .x25]) (by decide) r hr, r2.mono (c₂ := [.x5, .x6, .x7, .x25]) (by decide) r hr, r1.mono (c₂ := [.x5, .x6, .x7, .x25]) (by decide) r hr]
  · simp only [Result.toState_getMem, memEval, bD.res, Addr.eval, E.eval, BinOp.eval, l5, l7, v27, ubA, sll_add3 w5 w7, M2, M1]

/-- Words 21 to 24: s2 is saved, then it gets the first usable left entry. -/
theorem bE_run (s : MachineState) (A M : Nat) (L : List Nat) (hpc : s.pc = u2P 22) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (hA : s.getReg .x5 = BitVec.ofNat 64 A)
    (h8 : A % 8 = 0) (h0 : UB + 184 ≤ A) (h1 : A + 8 ≤ 2 ^ 24) (hm : s.getMem (BitVec.ofNat 64 A) = BitVec.ofNat 64 (hd1 L + 2 ^ 32 * hd1 L.reverse)) (hL : ∀ x ∈ L, x < M) (hM : M < 2 ^ 16) :
    ∃ t, Steps emuSignImage s 4 4 t ∧ t.pc = u2P 26 ∧ t.getReg .x18 = BitVec.ofNat 64 (hd1 L) ∧ RegsPreserved [.x5, .x18] s t ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (UB + 136) then BitVec.ofNat 64 (UB + 32) else if a = BitVec.ofNat 64 (UB + 176) then s.getReg .x18 else s.getMem a := by
  have hB' : UB = 0x4900 := rfl
  have s1 : Steps emuSignImage s 1 1 _ := u2_steps 22 1 bE (by decide) s hpc (by simp only [Result.obligs, bE.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h27]; decide)
  have p1 : (bE.res.toState s).pc = u2P 23 := by simp only [Result.toState_pc, bE.res, E.eval] <;> decide
  have a5 : (bE.res.toState s).getReg .x5 = BitVec.ofNat 64 A := hA
  have r1 : RegsPreserved [.x5] s (bE.res.toState s) := SymState.regsPreserved rfl s _
  have M1 : ∀ a, (bE.res.toState s).getMem a = if a = BitVec.ofNat 64 (UB + 176) then s.getReg .x18 else s.getMem a := fun a => by rw [← ubA, ← h27]; rfl
  generalize bE.res.toState s = u at *
  have u27 := (r1 .x27 (by decide)).trans h27
  have l : u.getMem (u.getReg .x5) = BitVec.ofNat 64 (hd1 L + 2 ^ 32 * hd1 L.reverse) := by rw [a5, M1, if_neg (ofN_ne (by omega) (by omega) (by omega)), hm]
  refine ⟨_, s1.trans (u2_steps 23 3 bF (by decide) u p1 ?_), by simp only [Result.toState_pc, bF.res, E.eval] <;> decide, ?_, fun r hr => ?_, fun a => ?_⟩
  · have a0 : accessValid (u.getReg .x5 + 0#64) 4 = true := by rw [a5, BitVec.add_zero]; exact av4 (by omega) (by omega)
    have al : (u.getReg .x5).toNat % 8 = 0 := by rw [a5, bv_ofNat_toNat_of_lt (by omega)]; omega
    have a1 : accessValid (u.getReg .x27 + 136#64) 8 = true := by rw [u27]; decide
    exact ⟨a1, al, a0⟩
  · have : (bF.res.toState u).getReg .x18 = (extractWord32 (u.getMem (u.getReg .x5 + 0#64)) 0).zeroExtend 64 := by
      simp only [Result.toState_getReg, bF.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero] <;> rfl
    rw [this, lwu0, BitVec.add_zero, l, lo32u hL hM]
  · exact (SymState.regsPreserved (clob := [.x5, .x18]) rfl u _ r hr).trans (r1.mono (c₂ := [.x5, .x18]) (by decide) r hr)
  · rw [← M1 a, ← ubA 136, ← ubA 32, ← u27]; rfl

theorem bG_run (s : MachineState) (hpc : s.pc = u2P 26) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) : ∃ t, Steps emuSignImage s 2 2 t ∧ t.pc = NAT_PC_u_const ∧ t.getReg .x1 = u2P 28 ∧ t.getReg .x26 = ub s 112 ∧
    RegsPreserved [.x1, .x26] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, u2_steps 26 2 bG (by decide) s hpc ?_, by simp only [Result.toState_pc, bG.res, E.eval] <;> decide, by simp only [Result.toState_getReg, bG.res, RegFile.get, E.eval] <;> decide, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.obligs, bG.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h27]; decide
  · change s.getMem (s.getReg .x27 + 112#64) = _; rw [h27, ubA]

/-! ### Frames -/

/-- A word that the second phase does not write. -/
theorem out2 {T : Tab} {U : Up} (g : GU T U) {s t : MachineState} (h : MemEqOutside (u2R T) s t) (a : Nat)
    (ha : UB ≤ a ∧ a < UB + 16 ∨ UB + 48 ≤ a ∧ a < UB + 64 ∨ UB + 96 ≤ a ∧ a < UB + 112 ∨ T.hp + 128 ≤ a ∧ a < MS_TAB_END ∨ T.F ≤ a ∧ a < T.F + 136 ∨ T.F + 144 ≤ a ∧ a < 2 ^ 64) :
    t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
  have hB : UB = 0x4900 := rfl
  have hTE : MS_TAB_END = 0xdd3000 := rfl; have h1 := g.nums; have h2 := g.F; have h3 := g.F2; have h4 := g.hp
  refine h _ ?_
  rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [u2R, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega

theorem env2 {T : Tab} {U : Up} (g : GU T U) {s t : MachineState} (h : MemEqOutside (u2R T) s t) (e : Env T s) (hr : ∀ r ∈ [Reg.x2, .x18, .x19, .x20, .x22], t.getReg r = s.getReg r)
    (h21 : t.getReg .x21 = s.getMem (BitVec.ofNat 64 (T.tb + 8))) (h23 : t.getReg .x23 = s.getMem (BitVec.ofNat 64 (T.tb + 16))) : Env T t := by
  have hTE : MS_TAB_END = 0xdd3000 := rfl; have h1 := g.nums; have h2 := g.F; have h3 := g.F2; have h4 := g.hp; have h5 := g.tb
  refine ⟨(hr _ (by decide)).trans e.sp, (hr _ (by decide)).trans e.s2, (hr _ (by decide)).trans e.s3, (hr _ (by decide)).trans e.s4, ?_, (hr _ (by decide)).trans e.s6, ?_, fun d hd k hk => ?_, fun i i1 i2 => ?_⟩
  · rw [h21, ← g.tu.r1]; exact e.tab 0 (by decide) 1 (by decide)
  · rw [h23, ← g.tu.r2]; exact e.tab 0 (by decide) 2 (by decide)
  · exact (out2 g h _ (by omega)).trans (e.tab d hd k hk)
  · have key : ∀ x < 64, t.getMem (BitVec.ofNat 64 (T.hp + 64 * i + x)) = s.getMem (BitVec.ofNat 64 (T.hp + 64 * i + x)) := fun x hx => out2 g h _ (by omega)
    obtain ⟨⟨a0, a1, a2⟩, b0, b1, b2⟩ := e.inp i i1 i2
    have e8 : ∀ x, BitVec.ofNat 64 x + 8#64 = BitVec.ofNat 64 (x + 8) := fun x => ad8 x 8
    have e16 : ∀ x, BitVec.ofNat 64 x + 16#64 = BitVec.ofNat 64 (x + 16) := fun x => ad8 x 16
    rw [e8] at a1 b1; rw [e16] at a2 b2
    refine ⟨⟨(key 0 (by omega)).trans a0, ?_, ?_⟩, (key 32 (by omega)).trans b0, ?_, ?_⟩
    · rw [e8]; exact (key 8 (by omega)).trans a1
    · rw [e16]; exact (key 16 (by omega)).trans a2
    · rw [e8]; exact (key 40 (by omega)).trans b1
    · rw [e16]; exact (key 48 (by omega)).trans b2

/-- The start writes only five words of the block and callback regs. -/
theorem fix2 {U : Up} (hU : UpOK U) (hm' : 0xfe0000 ≤ U.m) {s t : MachineState} (h : ∀ a, a < 2 ^ 64 → (a < UB + 136 ∨ UB + 184 ≤ a ∧ (a < 0xfd8208 ∨ 0xfd8320 ≤ a)) → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) (fx : UFix U s) : UFix U t := by
  have hB : UB = 0x4900 := rfl
  have hR := roLo; have hy := hU.y; have hmm := hU.m
  refine ⟨(h _ (by omega) (by omega)).trans fx.hd, (h _ (by omega) (by omega)).trans fx.tree, (h _ (by omega) (by omega)).trans fx.z6, (h _ (by omega) (by omega)).trans fx.z7,
    (h _ (by omega) (by omega)).trans fx.cr, (h _ (by omega) (by omega)).trans fx.m, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [← fx.mt i hi, ← BitVec.ofNat_add]; exact h _ (by omega) (by omega)
  · intro r hr x hx
    have h1 : dpA U.y ≤ 0x40000 ∧ 0x10000 ≤ dpA U.y := by unfold dpA; split <;> decide
    have h2 := (numU hy.2).2.2.2.2.2.2.2.2
    rw [← fx.dp r hr x hx]; exact h _ (by omega) (by omega)
  · intro i u hi hu
    have hlo : (SG_VM_UOPS + BitVec.ofNat 64 (8 * i)).toNat = 0xfd0000 + 8 * i := by
      simp only [SG_VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have heq : SG_VM_UOPS + BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (0xfd0000 + 8 * i) :=
      BitVec.eq_of_toNat_eq (by rw [hlo, bv_ofNat_toNat_of_lt (by omega)])
    rw [heq]; exact (h _ (by omega) (by omega)).trans (heq ▸ fx.uops i u hi hu)
  · exact (h 0xfd8200 (by omega) (by omega)).trans fx.cb0

/-! ### The whole second phase -/

/-- Registers of the second phase. -/
def u2Clob : List Reg := .x9 :: .x18 :: .x22 :: .x23 :: .x24 :: .x25 :: .x27 :: luClob

/-- Start of `u2_root`. -/
theorem start2 {T : Tab} {U : Up} (g : GU T U) {β n j st : Nat} {l r : PSt} {ul ur : List Nat} {s : MachineState} (hpc : s.pc = u2P 0)
    (h4 : 4 ≤ T.tip0) (e : Env T s) (hA : AtN T s 1) (W : TwoAt T β st l r ul ur s) (fx : UFix U s) (hn : ub s 112 = BitVec.ofNat 64 n) (hj : ub s 120 = BitVec.ofNat 64 j)
    (hw : ub s 144 = 3#64) (hb : s.getMem (BitVec.ofNat 64 (T.F + 104)) = BitVec.ofNat 64 T.tb) :
    N2 T β l r ur ∧ ∃ t ks cs, ks ≤ 425 ∧ cs ≤ 450 ∧ Steps emuSignImage s ks cs t ∧ t.pc = u2P 28 ∧ X2 T U β st l r ur ul n j t ∧ ub t 176 = T.x2 ∧ RegsPreserved u2Clob s t ∧
      MemEqOutside (u2R T) s t ∧
      ∀ a, a < 2 ^ 64 → (a < UB + 136 ∨ UB + 144 ≤ a ∧ a < UB + 152 ∨ UB + 184 ≤ a ∧ (a < 0xfd8208 ∨ 0xfd8320 ≤ a)) → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
  have hB : UB = 0x4900 := rfl
  have hs : Tab.sa 1 = 0x110020 := rfl
  have hTE : MS_TAB_END = 0xdd3000 := rfl; have h1 := g.nums; have h2 := g.F; have h3 := g.F2; have h5 := g.tb; have hE := tabE
  have hTE' : MS_TAB_END ≤ 2 ^ 24 := by decide
  have hTE'' : MS_TAB_END = srTabHi := rfl
  have n2 : T.Nd 2 := ⟨by omega, by omega⟩
  have n3 : T.Nd 3 := ⟨by omega, by omega⟩
  have l2 : Nat.log2 2 = 1 := by decide
  have l3 : Nat.log2 3 = 1 := by decide
  have e2 := g.ok.eb 2 n2; have e3 := g.ok.eb 3 n3; have c2 := g.ok.cap 2 n2; have c3 := g.ok.cap 3 n3
  have t2 := g.ok.bt 2 n2; have u2 := g.ok.ub 2 n2; have u3 := g.ok.ub 3 n3; have s5 := g.ok.sh 2 n2
  rw [l2] at t2 u2 s5; rw [l3] at u3
  rw [if_pos (by omega), W.bt.1] at t2
  have rl := W.roomL; have rr := W.roomR
  have p := Nat.two_pow_pos β
  have b3 := W.bt.2; have b2 := W.bt.1
  rw [b3] at u3; rw [b2] at u2
  have G : N2 T β l r ur := ⟨t2.1, by omega, by omega, by omega, W.urL⟩
  refine ⟨G, ?_⟩
  have row1 : T.row 1 = T.tb := by unfold Tab.row; rw [show Nat.log2 1 = 0 by decide]; rfl
  have tw : ∀ k < 8, s.getMem (BitVec.ofNat 64 (T.tb + 64 + 8 * k)) = T.w 1 k := fun k hk => e.tab 1 (by decide) k hk
  obtain ⟨a, sa, pa, a1, a27, a24, a22, a10, a11, ra, ma⟩ := bA_run s hpc st W.st e.s6 W.half
  have kr : ∀ k < 8, a.getMem (BitVec.ofNat 64 (T.row (2 * 1 + 0) + 8 * k)) = T.w (2 * 1 + 0).log2 k := fun k hk => (ma _).trans (rowW g.ok e n2 hk)
  obtain ⟨d, ⟨kd, cd, hkd, hcd, sd⟩, d10, d11, pd, rd, md⟩ := kids_core srAtU g.ok pa le_rfl (by omega) (kr 0 (by omega)) (kr 1 (by omega)) ⟨(ra _ (by decide)).trans hA.1, (ra _ (by decide)).trans hA.2⟩ a10 a11
  rw [a1, show u2P 9 &&& ~~~1#64 = u2P 9 by decide] at pd
  have base : ∀ E, BitVec.ofNat 64 (E + 24 * (2 ^ 64 - 1)) + 24#64 = BitVec.ofNat 64 E := fun E => by
    rw [BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 (24 * (2 ^ 64 - 1)) + 24#64 = 0#64 by decide, BitVec.add_zero]
  have msd : ∀ y, d.getMem y = s.getMem y := fun y => (md y).trans (ma y)
  obtain ⟨f, sf, pf, f25, f5, rf, mf⟩ := bB_run d pd T.tb (T.w 1 3) (T.w 1 5) (T.w 1 7) ((rd _ (by decide)).trans a27) (by rw [rd _ (by decide), ra _ (by decide), hA.2, row1]) (by omega)
    ((msd _).trans (tw 3 (by omega))) ((msd _).trans (tw 5 (by omega))) ((msd _).trans (tw 7 (by omega)))
  have kf : ∀ y, y < 2 ^ 64 → (y < UB + 152 ∨ UB + 176 ≤ y) → f.getMem (BitVec.ofNat 64 y) = s.getMem (BitVec.ofNat 64 y) := fun y y0 y1 => by
    rw [mf, if_neg (ofN_ne y0 (by omega) (by omega)), if_neg (ofN_ne y0 (by omega) (by omega)), if_neg (ofN_ne y0 (by omega) (by omega)), msd]
  have sh : ∀ x : Word, BinOp.sll.eval x (T.w 1 5) = x <<< (T.w 1 5).toNat := fun x => by simp only [BinOp.eval, Nat.mod_eq_of_lt s5]
  obtain ⟨m, sm, pm, m18, rm, mm⟩ := bE_run f (T.ub 2) l.es.length ul pf (by rw [rf _ (by decide), rd _ (by decide), a27]) (by rw [f5, sh]; exact u2.1) u2.2.1 (by omega) (by omega)
    ((kf _ (by omega) (by omega)).trans W.hdU) W.ulL (by omega)
  obtain ⟨q, sq, pq, q1, q26, rq, mq⟩ := bG_run m pm (by rw [rm _ (by decide), rf _ (by decide), rd _ (by decide), a27])
  have kq : ∀ y, y < 2 ^ 64 → (y < UB + 136 ∨ UB + 144 ≤ y ∧ y < UB + 152 ∨ UB + 184 ≤ y) → q.getMem (BitVec.ofNat 64 y) = s.getMem (BitVec.ofNat 64 y) := fun y y0 y1 => by
    rw [mq, mm, if_neg (ofN_ne y0 (by omega) (by omega)), if_neg (ofN_ne y0 (by omega) (by omega)), kf y y0 (by omega)]
  have msq : MemEqOutside (u2R T) s q := fun a ha => by
    simp only [u2R, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    have ha' : a = BitVec.ofNat 64 a.toNat := BitVec.eq_of_toNat_eq (by rw [bv_ofNat_toNat_of_lt a.isLt]); rw [ha']; exact kq a.toNat a.isLt (by omega)
  have fxq : UFix U q := fix2 g.up (by omega) (fun y y0 y1 => kq y y0 (by omega)) fx
  have q136 : ub q 136 = BitVec.ofNat 64 (UB + 32) := by rw [ub, mq, mm, if_pos rfl]
  have q27 : q.getReg .x27 = BitVec.ofNat 64 UB := by rw [rq _ (by decide), rm _ (by decide), rf _ (by decide), rd _ (by decide), a27]
  obtain ⟨t, st', pt, oc, rt, mt⟩ := const_run q pq U (UB + 32) g.up (by omega) q27 fxq q136
  rw [q1, show u2P 28 &&& ~~~1#64 = u2P 28 by decide] at pt
  have mt' : ∀ y, y < 2 ^ 64 → (y < 0xfd8208 ∨ 0xfd8320 ≤ y) → t.getMem (BitVec.ofNat 64 y) = q.getMem (BitVec.ofNat 64 y) := fun y _ _ => mt _
  have kt : ∀ y, y < 2 ^ 64 → (y < UB + 136 ∨ UB + 144 ≤ y ∧ y < UB + 152 ∨ UB + 184 ≤ y ∧ (y < 0xfd8208 ∨ 0xfd8320 ≤ y)) → t.getMem (BitVec.ofNat 64 y) = s.getMem (BitVec.ofNat 64 y) := fun y y0 y1 => (mt' y y0 (by omega)).trans (kq y y0 (by omega))
  have mst : MemEqOutside (u2R T) s t := fun a ha => (mt a).trans (msq a ha)
  have mid : ∀ y, y < 2 ^ 64 → y ≠ UB + 136 → y ≠ UB + 176 → (y < 0xfd8208 ∨ 0xfd8320 ≤ y) → t.getMem (BitVec.ofNat 64 y) = f.getMem (BitVec.ofNat 64 y) := fun y y0 y1 y2 y3 => by
    rw [mt' y y0 y3, mq, mm, if_neg (ofN_ne y0 (by omega) y1), if_neg (ofN_ne y0 (by omega) y2)]
  refine ⟨t, _, _, ?_, ?_, ((((sa.trans sd.toSteps).trans sf).trans sm).trans sq).trans st', pt, ?_, ?_, ?_, mst, kt⟩
  · omega
  · omega
  · refine ⟨fix2 g.up (by omega) (fun y y0 y1 => kt y y0 (by omega)) fx, oc, ?_, ?_, ?_, ?_, ?_, ?_, (kt _ (by omega) (by omega)).trans hj, (mt' _ (by omega) (by omega)).trans q136, ?_, ?_, ?_,
      Chain.frameZ (n := l.es.length) (fun y hy => kt _ (by omega) (by omega)) ul W.ulL W.chU, fun x hx => ?_, fun x hx => ?_, fun z hz => ?_, ?_, (kt _ (by omega) (by omega)).trans hb, (kt _ (by omega) (by omega)).trans hw⟩
    · rw [rt _ (by decide), rq _ (by decide), rm _ (by decide), rf _ (by decide), rd _ (by decide), ra _ (by decide), e.sp]
    · rw [rt _ (by decide), rq _ (by decide), rm _ (by decide), f25, d11]; exact base _
    · rw [rt _ (by decide), rq _ (by decide), m18]
    · rw [rt _ (by decide), rq _ (by decide), rm _ (by decide), rf _ (by decide), rd _ (by decide), a24]
    · rw [rt _ (by decide), rq _ (by decide), rm _ (by decide), rf _ (by decide), rd _ (by decide), a22]
    · rw [rt _ (by decide), q26, ub, ← mq, kq _ (by omega) (by omega)]; exact hn
    · rw [ub, mid _ (by omega) (by omega) (by omega) (by omega), mf, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl, d10]; exact base _
    · rw [ub, mid _ (by omega) (by omega) (by omega) (by omega), mf, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl]; exact t2.2.2
    · rw [ub, mid _ (by omega) (by omega) (by omega) (by omega), mf, if_pos rfl, sh]; exact u3.1
    · have v := (W.entL x hx).1
      exact ⟨(kt _ (by omega) (by omega)).trans v.1, (kt _ (by omega) (by omega)).trans v.2.1, v.2.2⟩
    · have v := (W.entR x hx).1
      exact ⟨(kt _ (by omega) (by omega)).trans v.1, (kt _ (by omega) (by omega)).trans v.2.1, v.2.2⟩
    · have v := W.bkU z (by rw [b3]; exact hz)
      rw [b3] at v
      exact ⟨(kt _ (by omega) (by omega)).trans v.1, Chain.frameZ (n := r.es.length) (fun y hy => kt _ (by omega) (by omega)) _ (fun y hy => W.urL y (List.mem_of_mem_filter hy)) v.2⟩
    · rw [rt _ (by decide), rq _ (by decide), rm _ (by decide), rf _ (by decide), rd _ (by decide), ra _ (by decide), e.s3]
  · rw [ub, mt' _ (by omega) (by omega), mq, mm, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl, rf _ (by decide), rd _ (by decide), ra _ (by decide), e.s2]
  · intro x hx
    rw [rt x (fun h => hx (by revert h; cases x <;> decide)), rq x (fun h => hx (by revert h; cases x <;> decide)), rm x (fun h => hx (by revert h; cases x <;> decide)),
      rf x (fun h => hx (by revert h; cases x <;> decide)), rd x (fun h => hx (by revert h; cases x <;> decide)), ra x (fun h => hx (by revert h; cases x <;> decide))]

theorem u2_all : ∀ r, r ∉ allClob → r ∉ u2Clob := by intro r; cases r <;> decide

theorem bud8 (R o n J : Nat) : 450 + (30 * R + 10 * o + 60 * n + 1 + J) ≤ 560 + 30 * R + 10 * o + J + 60 * n := by omega

/-- **The second phase.** -/
theorem u2Spec : U2Spec emuSignImage NAT_PC_ms_search NAT_PC_u2_root ufP := by
  intro s T U c β N k n j st tl tr l r ul ur hpc hT hT' hF hU h4 f1 f2 f3 f4 hc e hA W fx hn hj hw hb hn1 hn2 hj2
  have g : GU T U := ⟨hT, hT', hU, f1, f2, f3, f4⟩
  have hB : UB = 0x4900 := rfl
  have hTE : MS_TAB_END = 0xdd3000 := rfl; have h1 := g.nums; have hE := tabE
  obtain ⟨G, u, ku, cu, hku, hcu, su, pu, X, u176, ru, msu, mu⟩ := start2 g (hpc.trans (by decide)) h4 e hA W fx hn hj hw hb
  have key := rows_run g G W.st hc ul n j u pu X W.ulL hn1 hn2 hj2
  have hC : u2C β st l r ul ur j = 560 + 30 * ul.length + 10 * oldN st (pairsP β l r ul ur) + 370000 * (j + 1) := rfl
  rw [hC]
  generalize hJ : 370000 * (j + 1) = J at key ⊢
  rw [← bind_pure (offP c (accU (skipOK U.y) U.y U.cr) k l r _ n j)]
  refine Amt.mono (Amt.steps (k1 := 450) (K := 30 * ul.length + 10 * oldN st (pairsP β l r ul ur) + 60 * n + 1 + J) su (by omega) hcu (Amt.bind key le_rfl ?_)) (bud8 ..) (fun _ _ _ _ _ h => h)
  rintro t y κ m hκ ⟨m1, m2, H⟩
  rw [hJ] at m2
  rcases y with (_ | ⟨p, a⟩) | ⟨n', j'⟩
  · obtain ⟨rt, mt, pt⟩ := H
    have mst : MemEqOutside (u2R T) s t := fun x hx => (u2L_sub mt x hx).trans (msu x hx)
    have rst : RegsPreserved uFailClob s t := fun x hx => (rt x hx).trans (ru x (fun hh => hx (by revert hh; cases x <;> decide)))
    exact Amt.pure ⟨mst, (rst .x2 (by decide)).trans e.sp, by omega, by omega, rst, pt⟩
  · obtain ⟨rt, mt, pt, q1, vl, vr, h88, h120, h144, h9, h21, h23, h18, h22, ds, d1, d2, d3⟩ := H
    have mst : MemEqOutside (u2R T) s t := fun x hx => (mt x hx).trans (msu x hx)
    have rst : RegsPreserved u2Clob s t := fun x hx => (rt x (fun hh => hx (by revert hh; cases x <;> decide))).trans (ru x hx)
    have t18' : t.getReg .x18 = s.getReg .x18 := by rw [h18, u176, e.s2]
    have et : Env T t := env2 g mst e (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact rst _ (by decide)
        · exact t18'
        · exact rst _ (by decide)
        · exact rst _ (by decide)
        · rw [h22, e.s6])
      (h21.trans (out2 g msu _ (by omega))) (h23.trans (out2 g msu _ (by omega)))
    have ft : ∀ a, (UB ≤ a ∧ a < UB + 16 ∨ UB + 48 ≤ a ∧ a < UB + 64) → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha => out2 g mst a (by omega)
    exact Amt.pure ⟨mst, (rst .x2 (by decide)).trans e.sp, by omega, by omega, fun x hx => rst x (u2_all x hx), pt, et, q1, h144,
      ⟨(ft _ (by omega)).trans fx.hd, (ft _ (by omega)).trans fx.tree, vl, vr, (ft _ (by omega)).trans fx.z6, (ft _ (by omega)).trans fx.z7⟩,
      (out2 g mst _ (by omega)).trans hb, h9, h88, h120, ds, d1, d2, d3⟩
  · obtain ⟨rt, mt, pt⟩ := H
    have mst : MemEqOutside (u2R T) s t := fun x hx => (u2L_sub mt x hx).trans (msu x hx)
    have rst : RegsPreserved uFailClob s t := fun x hx => (rt x hx).trans (ru x (fun hh => hx (by revert hh; cases x <;> decide)))
    exact Amt.pure ⟨mst, (rst .x2 (by decide)).trans e.sp, by omega, by omega, rst, pt⟩

end ShrincsGolfCandidate.S2769.Machine.Sr.UO
