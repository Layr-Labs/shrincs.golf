import ShrincsGolfCandidate.Match.Machine.SgMerge
import ShrincsGolfCandidate.Match.Machine.FtsSignOwn

/-! # `bgs_sign`: the 15 rounds, with the two buffers swapped after each (guest VM + native `mp_wrap`/`bbo`) -/

namespace ShrincsGolfCandidate.S2769.Machine.FtsSignP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNatWrap

set_option maxRecDepth 8000

shrincs_block bO5 := symRun {} ((CODE_bgs_sign.drop 49).take 5) 0x2f74#64 40

def rdClob : List Reg := callerClob ++ [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23]

def Bufs (src dst : Nat) : Prop := src = 0xa0000 ∧ dst = 0xa8000 ∨ src = 0xa8000 ∧ dst = 0xa0000
theorem Bufs.swap {src dst : Nat} (h : Bufs src dst) : Bufs dst src := by unfold Bufs at *; omega

/-- State at the head of round `r` (`0x2ee8`). -/
structure RdEnv (s : MachineState) (seed : BitVec 128) (gd : GoodDigest) (r src dst : Nat) (tops : List (Node × Node)) : Prop where
  pc : s.pc = 0x2ee8#64
  ro : RodataAt s
  dig : DigestInMem s gd
  sd : SkSeedInMem s seed
  tp : r = 14 ∨ tops.length = nOwners gd.pos.U (r + 1) ∧ TopsAt s src tops
  sp : StackOK s 176
  hvm : VM_HI + 176 ≤ (s.getReg .x2).toNat
  hi : (s.getReg .x2).toNat ≤ RODATA_LO
  h8 : s.getReg .x8 = BitVec.ofNat 64 src
  h9 : s.getReg .x9 = BitVec.ofNat 64 dst
  h22 : s.getReg .x22 = BitVec.ofNat 64 r

/-- Words changed when the edges go to slots `[1 + a, 1 + b)` and the guard to `g` slots from slot 0. -/
def rdR (a b g sp : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1240, 0x1260), (0x4500, 0x4540), (0x5c200, 0x5c600), (0xa0000, 0xd0100), (sp - 176, sp), (slotA (1 + a), slotA (1 + b)),
    (slotA 0, slotA g)]

theorem rdR_out {a b g sp n w : Nat} (h1 : n + w < 0x1000 ∨ 0x1060 ≤ n) (h1' : n + w < 0x1240 ∨ 0x1260 ≤ n) (h2 : n + w < 0x4500 ∨ 0x4540 ≤ n)
    (h3 : n + w < 0x5c200 ∨ 0x5c600 ≤ n) (h4 : n + w < 0xa0000 ∨ 0xd0100 ≤ n) (h5 : n + w < sp - 176 ∨ sp ≤ n)
    (h6 : n + w < slotA (1 + a) ∨ slotA (1 + b) ≤ n) (h7 : n + w < slotA 0 ∨ slotA g ≤ n) : ∀ x ∈ rdR a b g sp, n + w < x.1 ∨ x.2 ≤ n := by
  simp only [rdR, List.forall_mem_cons]
  exact ⟨h1, h1', h2, h3, h4, h5, h6, h7, fun _ h => absurd h List.not_mem_nil⟩

/-- Cycles besides the hash calls, steps and compressions of a round. -/
def rdK (F : Nat → Nat) (r : Nat) : Nat := nCap r * (F r + 347) + 8964 + SgRow.passK r

theorem bge_val {r : Nat} (hr : r < 15) {x : Word} (hx : x = BitVec.ofNat 64 r) :
    (if !(x + 18446744073709551615#64).slt 0#64 then 0x2ee8#64 else 0x2f88#64) = (if r = 0 then 0x2f88#64 else 0x2ee8#64) ∧
      (r ≠ 0 → x + 18446744073709551615#64 = BitVec.ofNat 64 (r - 1)) := by
  subst hx; revert r; decide

def buildRound (seed : BitVec 128) (gd : GoodDigest) (r : Nat) (tops : List (Node × Node)) := do
  let mg ← ftsMergeRowM gd.pos.nat r tops
  seqM (ftsOwnerM seed gd.pos.nat r tops mg (gd.ch.leaf r) (gd.ch.digits r)) (nOwners gd.pos.U r) 0

theorem passBind {s : MachineState} {α β : Type} {p : OracleComp HashSpec α} {f : α → OracleComp HashSpec β}
    {m₁ m₂ m : Nat} {P : MachineState → α → ExecCost → Prop} {Q : MachineState → β → ExecCost → Prop}
    (h : HybRun s p m₁ P)
    (hf : ∀ t a c, P t a c → HybRun t (f a) m₂ (fun u b c' => Q u b (c.add c')))
    (hm : m₁ + m₂ ≤ m) : HybRun s (p >>= f) m Q :=
  (h.bind fun t a c hp _ => hf t a c hp).conseq hm (by rintro _ _ _ ⟨_, _, _, _, _, _, h, _, rfl⟩ _; exact h)

attribute [local irreducible] seqM ftsMergeRowM

theorem oneRound {F : Nat → Nat} {B : Nat → Nat} (hO : OwnerSpec F B) {s : MachineState} {seed : BitVec 128} {gd : GoodDigest} {r src dst : Nat}
    {tops : List (Node × Node)} (h : RdEnv s seed gd r src dst tops) (hr : r < 15) (hbuf : Bufs src dst) :
    HybRun s (buildRound seed gd r tops) (nCap r * (F r + 335) + 8926 + SgRow.passM r)
      (fun t os c => t.pc = (if r = 0 then 0x2f88#64 else 0x2ee8#64) ∧ (r ≠ 0 → t.getReg .x22 = BitVec.ofNat 64 (r - 1)) ∧
        t.getReg .x8 = BitVec.ofNat 64 dst ∧ t.getReg .x9 = BitVec.ofNat 64 src ∧ t.getReg .x18 = BitVec.ofNat 64 (gd.owner r) ∧
        t.getReg .x21 = BitVec.ofNat 64 (nOwners gd.pos.U r) ∧ RegsPreserved rdClob s t ∧
        MemEqOutside (rdR (eEnd r) (eEnd (r + 1)) (gSlot r) (s.getReg .x2).toNat) s t ∧ os.length = nOwners gd.pos.U r ∧
        (∀ j < nOwners gd.pos.U r, OwnOut t gd r dst j (os.getD j ((0, 0), 0, []))) ∧ Cost c (rdK F r) (nCap r * B r + SgRow.passB r)) := by
  obtain ⟨hc, hc0⟩ := nOwners_cap gd.pos r
  obtain ⟨e1, e2, e3⟩ := h.sp
  have hvm := h.hvm
  have hL := h.hi
  have hs : src = 0xa0000 ∨ src = 0xa8000 := by unfold Bufs at hbuf; omega
  have hpre := roundPre s h.pc gd r hr h.h22 h.ro h.dig
  unfold buildRound
  rw [← pure_bind () (fun _ => ftsMergeRowM gd.pos.nat r tops >>= fun mg =>
    seqM (ftsOwnerM seed gd.pos.nat r tops mg (gd.ch.leaf r) (gd.ch.digits r)) (nOwners gd.pos.U r) 0)]
  refine passBind hpre (m₂ := SgRow.passM r + 25 + nCap r * (F r + 335) + 125) ?_ (by omega)
  rintro v _ c_pre ⟨pv, v1, v10, v11, v12, v18, v19, v21, v23, vf, rv, mv, cpre⟩
  have v2 := rv .x2 (by decide)
  have vtp : r = 14 ∨ tops.length = nOwners gd.pos.U (r + 1) ∧ TopsAt v src tops := by
    refine h.tp.imp id fun ⟨a, b⟩ => ⟨a, tops_frame mv (by omega) ?_ (fun n hn hn' => by simp; omega) b⟩
    rw [a]; exact (nOwners_cap gd.pos (r + 1)).1
  have hpass := SgRow.mergePass_wrap_hyb v hr hs vtp pv (by unfold StackOK; rw [v2]; exact h.sp)
    (by rw [v2]; exact hvm) (by rw [v2]; exact hL) (v10.trans h.h8) v11 v12 ((mv _ (by decide)).trans h.dig.pos)
  have hpass_s4 : HybRun v (ftsMergeRowM gd.pos.nat r tops) (SgRow.passM r + 25) (fun u mg c =>
      u.pc = 0x2f48#64 ∧ u.getReg .x20 = 0#64 ∧ RegsPreserved (.x20 :: callerClob) v u ∧
      MemEqOutside [FtsOwn.hbR, (0xb0000, 0xd0100), stk v 176] v u ∧ RowAt u r mg ∧
      Cost c (SgRow.passK r + 27) (SgRow.passB r)) := by
    refine (hyb_then_steps_var27 (M := 1) hpass ?_).conseq (by omega) fun _ _ _ h _ => h
    rintro u0 mg c0 ⟨⟨pu0, ru0, mu0⟩, row0, hc0'⟩ _
    have pu0' : u0.pc = 0x2f44#64 := by rw [pu0, v1]; rfl
    refine ⟨1, 1, bS4.res.toState u0, le_rfl, symRun_cold_sound bS4 (bsAt 37 1 (by decide)) u0 pu0' trivial, fun hk1 hc1 hkle1 hcle1 => ?_⟩
    exact ⟨rfl, rfl, ru0.trans (SymState.regsPreserved (clob := .x20 :: callerClob) rfl u0 _) (by decide) (fun _ h => h),
      mu0, row0, cost_mono (cost_add hc0' (cost_steps (K := 27) (by omega))) (by omega) (by omega)⟩
  refine passBind hpass_s4 (m₂ := nCap r * (F r + 335) + 125) ?_ (by omega)
  rintro u mg c_mp ⟨pu, u20, rpu, mpu, row, cmp⟩
  have ru := rv.trans rpu (c := callerClob ++ [.x18, .x19, .x20, .x21, .x23]) (fun _ h => h) (by decide)
  have u2 := ru .x2 (by decide)
  have u18 := (rpu _ (by decide)).trans v18
  have u19 := (rpu _ (by decide)).trans v19
  have u21 := (rpu _ (by decide)).trans v21
  have u23 := (rpu _ (by decide)).trans v23
  simp only [stk, v2] at mpu
  have mu : MemEqOutside [(0x1240, 0x1260), FtsOwn.hbR, (0xb0000, 0xd0100), stk s 176] s u :=
    fun a ha => (mpu a (fun x hx => ha x (List.mem_cons_of_mem _ hx))).trans (mv a (fun x hx => ha x (by simp at hx; simp [hx])))
  have hu : OwEnv u seed gd r src dst tops mg := by
    refine ⟨row, ro_frame mu ?_ h.ro, dig_frame mu ?_ h.dig, seed_frame mu ?_ h.sd, ?_,
      h.tp.imp id fun ⟨a, b⟩ => ⟨a, tops_frame mu (by omega) ?_ ?_ b⟩,
      ⟨by rw [u2]; exact e1, by rw [u2]; omega, by rw [u2]; exact e3⟩, by rw [u2]; omega, by rw [u2]; exact hL,
      (ru _ (by decide)).trans h.h8, (ru _ (by decide)).trans h.h9, u18, u19, u21, (ru _ (by decide)).trans h.h22, u23⟩
    · intro n hn; simp [FtsOwn.hbR, stk]; unfold RODATA_LO at *; omega
    · intro n a b c; simp [FtsOwn.hbR, stk]; omega
    · simp [FtsOwn.hbR, stk]; omega
    · intro d hd
      have h4 : (S2795.caps r).length ≤ 4 := by unfold S2795.caps; split_ifs <;> decide
      rw [← vf d hd, bv_ofNat_add 0x1240]
      exact getMem_frame mpu (by omega) (by simp [FtsOwn.hbR]; omega)
    · rw [a]; exact (nOwners_cap gd.pos (r + 1)).1
    · intro n l u'; simp [FtsOwn.hbR, stk]; omega
  obtain ⟨m, hm⟩ : ∃ m, nOwners gd.pos.U r = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hc0).symm⟩
  have h1 := ownLoop hO hr hbuf m 0 u (by omega) hu pu u20
  rw [← hm, Nat.zero_add] at h1
  have hB : nOwners gd.pos.U r * B r ≤ nCap r * B r := Nat.mul_le_mul_right _ hc
  have hst : 64 * nOwners gd.pos.U r ≤ 0x8000 := by
    unfold nCap at hc; split_ifs at hc <;> omega
  have h1_c := hyb_then_steps_var27 (M := 5) h1 (Q := fun w os c_tail =>
    w.pc = (if r = 0 then 0x2f88#64 else 0x2ee8#64) ∧ (r ≠ 0 → w.getReg .x22 = BitVec.ofNat 64 (r - 1)) ∧
    w.getReg .x8 = BitVec.ofNat 64 dst ∧ w.getReg .x9 = BitVec.ofNat 64 src ∧ w.getReg .x18 = BitVec.ofNat 64 (gd.owner r) ∧
    w.getReg .x21 = BitVec.ofNat 64 (nOwners gd.pos.U r) ∧ RegsPreserved rdClob s w ∧
    MemEqOutside (rdR (eEnd r) (eEnd (r + 1)) (gSlot r) (s.getReg .x2).toNat) s w ∧ os.length = nOwners gd.pos.U r ∧
    (∀ j < nOwners gd.pos.U r, OwnOut w gd r dst j (os.getD j ((0, 0), 0, []))) ∧
    Cost ((c_pre.add c_mp).add c_tail) (rdK F r) (nCap r * B r + SgRow.passB r)) ?_
  · refine h1_c.conseq (by have := Nat.mul_le_mul_right (F r + 335) hc; omega) fun w os c_tail h' _ => ?_
    simpa only [ExecCost.add, Nat.add_assoc] using h'
  · rintro t os c ⟨pt, rt, mt, hl, ho, hcost⟩ _
    rw [u2] at mt
    have q : ∀ x ∉ callerClob ++ [.x18, .x19, .x20, .x21, .x23], t.getReg x = s.getReg x := fun x hx => by
      rw [rt x, ru x hx]
      intro h'; apply hx
      rcases List.mem_cons.1 h' with rfl | h'
      · decide
      · exact List.mem_append_left _ h'
    have t22 : t.getReg .x22 = BitVec.ofNat 64 r := (q _ (by decide)).trans h.h22
    refine ⟨5, 5, bO5.res.toState t, le_rfl, symRun_cold_sound bO5 (bsAt 49 5 (by decide)) t pt trivial, fun hk5 hc5 hkle5 hcle5 => ?_⟩
    refine ⟨?_, fun h0 => ?_, (q .x9 (by decide)).trans h.h9, (q .x8 (by decide)).trans h.h8,
      (rt .x18 (by decide)).trans u18, (rt .x21 (by decide)).trans u21, ?_, ?_, hl,
      fun j hj => by have := ho j hj; rw [Nat.zero_add] at this; exact this, ?_⟩
    · have e := (bge_val hr t22).1
      simp only [Result.toState, SymState.toState_pc, bO5.res, E.eval, CmpOp.eval, BinOp.eval]
      exact e
    · exact (bge_val hr t22).2 h0
    · exact (ru.trans rt (c := rdClob) (by decide) (by decide)).trans (SymState.regsPreserved (clob := rdClob) rfl t _) (fun _ h => h) (fun _ h => h)
    · refine fun a ha => (frame_sub mt (fun n hn => ?_) a ha).trans (frame_sub mu (fun n hn => ?_) a ha)
      · simp only [rdR, List.forall_mem_cons] at hn
        obtain ⟨q1, q1', q2, q3, q4, q5, q6, q7, _⟩ := hn
        rw [eEnd_eq r hr, eEnd_succ r hr, eEnd_eq r hr, ← Nat.add_assoc] at q6
        have w1 := wL_le (decide (0 ≤ gd.owner r)) r
        have w2 := wG_le (decide (0 ≤ gd.owner r)) r
        refine owR_out (w := 0) q1 q2 q3 ?_ (by omega) ?_ ?_
        · unfold Bufs at hbuf; omega
        · unfold slotA at *; omega
        · unfold slotA at *; omega
      · simp only [rdR, List.forall_mem_cons] at hn
        obtain ⟨q1, q1', _, _, q4, q5, _⟩ := hn
        simp [FtsOwn.hbR, stk]; omega
    · exact cost_mono (cost_add (cost_add cpre cmp) (cost_add hcost (cost_steps (K := 135) (by omega))))
        (by unfold rdK; have := Nat.mul_le_mul_right (F r + 347) hc; omega) (by omega)

/-! ### All rounds -/

def rF (F : Nat → Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => nCap r * (F r + 335) + 8926 + SgRow.passM r + rF F r
def rK (F : Nat → Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => rdK F r + rK F r
def rB (B : Nat → Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => nCap r * B r + SgRow.passB r + rB B r

theorem fst_getD (os : List ((Node × Node) × Node × List Node)) (j : Nat) : (os.map Prod.fst).getD j 0 = (os.getD j ((0, 0), 0, [])).1 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]; cases os[j]? <;> rfl

theorem getD_app_l {l r : List Node} {i : Nat} (h : i < l.length) : (l ++ r).getD i 0 = l.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem getD_app_r {l r : List Node} {i : Nat} (h : l.length ≤ i) : (l ++ r).getD i 0 = r.getD (i - l.length) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-- The rounds leave the round-0 tops in a buffer, and the guard value and all edges in their slots. -/
def RdOut (s t : MachineState) (gd : GoodDigest) (fb n : Nat) (o : List (Node × Node) × Node × List Node) : Prop :=
  t.pc = 0x2f88#64 ∧ t.getReg .x8 = BitVec.ofNat 64 fb ∧ TopsAt t fb o.1 ∧ o.1.length = gd.pos.U ∧
  t.getReg .x18 = BitVec.ofNat 64 (gd.owner 0) ∧ t.getReg .x21 = BitVec.ofNat 64 gd.pos.U ∧ RegsPreserved rdClob s t ∧
  MemEqOutside (rdR 0 (eEnd n) (gSlot (n - 1)) (s.getReg .x2).toNat) s t ∧ (n = 15 → NodeAt t (BitVec.ofNat 64 (slotA 0)) o.2.1) ∧
  o.2.2.length = eEnd n ∧ ∀ i < eEnd n, NodeAt t (BitVec.ofNat 64 (slotA (1 + i))) (o.2.2.getD i 0)

theorem allRounds {F : Nat → Nat} {B : Nat → Nat} (hO : OwnerSpec F B) {seed : BitVec 128} {gd : GoodDigest} :
    ∀ (r : Nat), r < 15 → ∀ (s : MachineState) (src dst : Nat) (tops : List (Node × Node)), RdEnv s seed gd r src dst tops → Bufs src dst →
    HybRun s (ftsRoundsM seed gd (r + 1) tops) (rF F (r + 1)) (fun t o c => RdOut s t gd (if r % 2 = 0 then dst else src) (r + 1) o ∧ Cost c (rK F (r + 1)) (rB B (r + 1))) := by
  intro r
  induction r with
  | zero =>
    intro hr s src dst tops h hbuf
    have h1 := (oneRound hO h hr hbuf).map (fun os => ((os.map Prod.fst, (0 : Node), [] ++ (os.getD (gd.owner 0) ((0, 0), 0, [])).2.2) :
      List (Node × Node) × Node × List Node))
    have e : ftsRoundsM seed gd (0 + 1) tops = (fun os => ((os.map Prod.fst, (0 : Node), [] ++ (os.getD (gd.owner 0) ((0, 0), 0, [])).2.2) :
        List (Node × Node) × Node × List Node)) <$> buildRound seed gd 0 tops := by
      rw [ftsRoundsM, map_eq_bind_pure_comp, buildRound, bind_assoc]; rfl
    rw [e]
    refine h1.conseq (by simp only [rF]; omega) ?_
    rintro t o c ⟨os, ⟨p1, _, a8, _, a18, a21, r1, m1, l1, o1, c1⟩, rfl⟩ _
    obtain ⟨_, _, g3, g4⟩ := o1 _ (owner_lt gd hr)
    have g3 := (g3 rfl).2
    refine ⟨⟨p1, a8, fun i hi => ?_, by rw [List.length_map, l1]; rfl, a18, a21, r1, m1, fun c => absurd c (by decide), ?_,
      fun i hi => ?_⟩, cost_mono c1 (by simp only [rK]; omega) (by simp only [rB]; omega)⟩
    · rw [List.length_map, l1] at hi
      rw [fst_getD]; exact ⟨(o1 i hi).1, (o1 i hi).2.1⟩
    · rw [List.nil_append]; exact g4
    · have := g3 i hi
      rw [show 1 + ftsEdgeOff 0 + i = 1 + i from rfl] at this
      exact this
  | succ r ih =>
    intro hr s src dst tops h hbuf
    have h1 := oneRound hO h hr hbuf
    let fin := fun (os : List ((Node × Node) × Node × List Node)) (x : List (Node × Node) × Node × List Node) =>
      ((x.1, if r + 1 = 14 then (os.getD (gd.owner (r + 1)) ((0, 0), 0, [])).2.1 else x.2.1, x.2.2 ++ (os.getD (gd.owner (r + 1)) ((0, 0), 0, [])).2.2) :
        List (Node × Node) × Node × List Node)
    have e : ftsRoundsM seed gd (r + 1 + 1) tops = buildRound seed gd (r + 1) tops >>= fun os => fin os <$> ftsRoundsM seed gd (r + 1) (os.map Prod.fst) := by
      rw [ftsRoundsM, buildRound, bind_assoc]
      refine bind_congr fun mg => ?_
      refine bind_congr fun os => ?_
      rw [map_eq_bind_pure_comp]; rfl
    rw [e]
    obtain ⟨e1, e2, e3⟩ := h.sp
    have hvm := h.hvm
    have hL := h.hi
    have hb1 := eEnd_le (r + 1 + 1) (by omega)
    have hb2 := eEnd_succ (r + 1) hr
    have hg := gSlot_le (r + 1)
    have h2 := h1.bind (ideal₂ := fun os => fin os <$> ftsRoundsM seed gd (r + 1) (os.map Prod.fst)) (m₂ := rF F (r + 1)) (fun t os c ht _ => by
      obtain ⟨p1, a22, a8, a9, _, _, r1, m1, l1, o1, _⟩ := ht
      have g2 := r1 .x2 (by decide)
      have far : ∀ n w, n + w < 0x1000 ∨ 0x1060 ≤ n → n + w < 0x1240 ∨ 0x1260 ≤ n → n + w < 0x2000 ∨ 0xd0100 ≤ n → n + w < (s.getReg .x2).toNat - 176 ∨ (s.getReg .x2).toNat ≤ n →
          ∀ x ∈ rdR (eEnd (r + 1)) (eEnd (r + 1 + 1)) (gSlot (r + 1)) (s.getReg .x2).toNat, n + w < x.1 ∨ x.2 ≤ n := fun n w a b c d => by
        refine rdR_out a b ?_ ?_ ?_ d ?_ ?_ <;> (try unfold slotA) <;> omega
      refine (ih (by omega) t dst src (os.map Prod.fst) ⟨p1, ?_, ?_, ?_, Or.inr ⟨by rw [List.length_map, l1], fun i hi => ?_⟩, ?_, ?_, ?_, a8, a9, a22 (by omega)⟩ hbuf.swap).map (fin os)
      · exact ro_frame m1 (fun n hn => far n 0 (by unfold RODATA_LO at hn; omega) (by unfold RODATA_LO at hn; omega) (by unfold RODATA_LO at hn; omega) (by omega)) h.ro
      · exact dig_frame m1 (fun n a b c => far n 0 (by omega) (by omega) (by omega) (by omega)) h.dig
      · exact seed_frame m1 (far 0x10 8 (by omega) (by omega) (by omega) (by omega)) h.sd
      · rw [List.length_map, l1] at hi
        rw [fst_getD]
        exact ⟨(o1 i hi).1, (o1 i hi).2.1⟩
      · exact ⟨by rw [g2]; exact e1, by rw [g2]; exact e2, by rw [g2]; exact e3⟩
      · rw [g2]; exact hvm
      · rw [g2]; exact hL)
    refine h2.conseq (by simp only [rF]; omega) ?_
    rintro v o c ⟨t, os, c1, c2, ⟨_, _, _, _, _, _, r1, m1, l1, o1, k1⟩, _, ⟨x, ⟨⟨p2, b8, b2, l2, a18, a21, r2, m2, _, n2, d2⟩, k2⟩, rfl⟩, _, rfl⟩ _
    rw [r1 .x2 (by decide)] at m2
    have hg0 : gSlot (r + 1 - 1) = 0 := if_neg (by omega)
    rw [hg0] at m2
    obtain ⟨_, _, g3, g4⟩ := o1 _ (owner_lt gd hr)
    obtain ⟨g3, g5⟩ := g3 rfl
    have slot : ∀ j < 47, j = 0 ∨ 1 + eEnd (r + 1) ≤ j → ∀ x ∈ rdR 0 (eEnd (r + 1)) 0 (s.getReg .x2).toNat, slotA j + 16 < x.1 ∨ x.2 ≤ slotA j := fun j hj hj' => by
      refine rdR_out ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> unfold slotA <;> omega
    have hfb : (if r % 2 = 0 then src else dst) = if (r + 1) % 2 = 0 then dst else src := by split_ifs <;> first | rfl | omega
    rw [hfb] at b8 b2
    refine ⟨⟨p2, b8, b2, l2, a18, a21, r1.trans r2 (fun _ h => h) (fun _ h => h), ?_, fun c => ?_, ?_, fun i hi => ?_⟩,
      cost_mono (cost_add k1 k2) (by simp only [rK]; omega) (by simp only [rB]; omega)⟩
    · refine (frame_sub m1 fun n hn => ?_).trans (frame_sub m2 fun n hn => ?_) <;>
      · simp only [rdR, List.forall_mem_cons] at hn
        obtain ⟨q1, q1', q2, q3, q4, q5, q6, q7, _⟩ := hn
        refine rdR_out (w := 0) q1 q1' q2 q3 q4 q5 ?_ ?_ <;> simp only [Nat.add_sub_cancel] at q7 <;> unfold slotA at * <;> omega
    · have c' : r + 1 = 14 := by omega
      change NodeAt v _ (if r + 1 = 14 then _ else _)
      rw [if_pos c']
      exact node_frame m2 (by decide) (slot 0 (by decide) (Or.inl rfl)) (g3 c')
    · change (x.2.2 ++ _).length = _
      rw [List.length_append, n2, g4, hb2]
    · change NodeAt v _ ((x.2.2 ++ _).getD i 0)
      by_cases c : i < eEnd (r + 1)
      · rw [getD_app_l (by rw [n2]; exact c)]; exact d2 i c
      · rw [getD_app_r (by rw [n2]; omega), n2]
        have := g5 (i - eEnd (r + 1)) (by omega)
        rw [← eEnd_eq (r + 1) hr, show 1 + eEnd (r + 1) + (i - eEnd (r + 1)) = 1 + i by omega] at this
        exact node_frame m2 (by unfold slotA; omega) (slot (1 + i) (by omega) (Or.inr (by omega))) this

end ShrincsGolfCandidate.S2769.Machine.FtsSignP
