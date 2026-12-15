-- Modified 2026-12-15 (second follow-up entry): cost constants raised for the interpreted seed row loop.
-- Modified 2026-12-15 (third follow-up entry): round bounds restated for the higher owner costs (interpreted chain loop).
import ShrincsGolfCandidate.Match.Machine.SgMerge
import ShrincsGolfCandidate.Match.Machine.FtsSignOwn

/-! # `bgs_sign`: the 15 rounds, with the two buffers swapped after each -/

namespace ShrincsGolfCandidate.S2769.Machine.FtsSignP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

shrincs_block bO5 := symRun {} ((CODE_bgs_sign.drop 50).take 5) 0x2f78#64 40

def rdClob : List Reg := callerClob ++ [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23]

def Bufs (src dst : Nat) : Prop := src = 0xa0000 ∧ dst = 0xa8000 ∨ src = 0xa8000 ∧ dst = 0xa0000
theorem Bufs.swap {src dst : Nat} (h : Bufs src dst) : Bufs dst src := by unfold Bufs at *; omega

/-- State at the head of round `r`. -/
structure RdEnv (s : MachineState) (seed : BitVec 128) (gd : GoodDigest) (r src dst : Nat) (tops : List (Node × Node)) : Prop where
  pc : s.pc = 0x2ee8#64
  ro : RodataAt s
  dig : DigestInMem s gd
  sd : SkSeedInMem s seed
  tp : r = 14 ∨ tops.length = nOwners gd.pos.U (r + 1) ∧ TopsAt s src tops
  sp : StackMS s 144
  hi : (s.getReg .x2).toNat ≤ RODATA_LO
  h8 : s.getReg .x8 = BitVec.ofNat 64 src
  h9 : s.getReg .x9 = BitVec.ofNat 64 dst
  h22 : s.getReg .x22 = BitVec.ofNat 64 r

/-- Words changed when the edges go to slots `[1 + a, 1 + b)` and the guard to `g` slots from slot 0. -/
def rdR (a b g sp : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1240, 0x1260), (0x4500, 0x4540), (0x5c200, 0x5c600), (0xa0000, 0xf0000), (0x610000,0x620000), (sp - 144, sp), (slotA (1 + a), slotA (1 + b)),
    (slotA 0, slotA g)]

theorem rdR_out {a b g sp n w : Nat} (h1 : n + w < 0x1000 ∨ 0x1060 ≤ n) (h1' : n + w < 0x1240 ∨ 0x1260 ≤ n) (h2 : n + w < 0x4500 ∨ 0x4540 ≤ n)
    (h3 : n + w < 0x5c200 ∨ 0x5c600 ≤ n) (h4 : n + w < 0xa0000 ∨ 0xf0000 ≤ n) (hd : n + w < 0x610000 ∨ 0x620000 ≤ n) (h5 : n + w < sp - 144 ∨ sp ≤ n)
    (h6 : n + w < slotA (1 + a) ∨ slotA (1 + b) ≤ n) (h7 : n + w < slotA 0 ∨ slotA g ≤ n) : ∀ x ∈ rdR a b g sp, n + w < x.1 ∨ x.2 ≤ n := by
  simp only [rdR, List.forall_mem_cons]
  exact ⟨h1, h1', h2, h3, h4, hd, h5, h6, h7, fun _ h => absurd h List.not_mem_nil⟩

open SgRow (rowK rowB prepareM)

def roundDst (r dst : Nat) := if r = 0 then 0xc0000 else dst

/-- Cycles besides the hash calls, steps and compressions of a round. -/
def rdK (r : Nat) : Nat := nCap r * 11011 + 335 + rowK r

theorem bge_val {r : Nat} (hr : r < 15) {x : Word} (hx : x = BitVec.ofNat 64 r) :
    (if !(x + 18446744073709551615#64).slt 0#64 then 0x2ee8#64 else 0x2f8c#64) = (if r = 0 then 0x2f8c#64 else 0x2ee8#64) ∧
      (r ≠ 0 → x + 18446744073709551615#64 = BitVec.ofNat 64 (r - 1)) := by
  subst hx; revert r; decide

def buildRound (seed : BitVec 128) (gd : GoodDigest) (r : Nat) (tops : List (Node × Node)) := do
  let p ← prepareM seed gd r tops
  seqM (ftsOwnerM p.1 gd.pos.nat r tops p.2 (gd.ch.leaf r) (gd.ch.digits r)) (nOwners gd.pos.U r) 0

theorem passBind {s : MachineState} {α β : Type} {p : OracleComp HashSpec α} {f : α → OracleComp HashSpec β}
    {m₁ m₂ m : Nat} {P : MachineState → α → ExecCost → Prop} {Q : MachineState → β → ExecCost → Prop}
    (h : SimRun signImage s p m₁ P)
    (hf : ∀ t a c, P t a c → SimRun signImage t (f a) m₂ (fun u b c' => Q u b (c.add c')))
    (hm : m₁ + m₂ ≤ m) : SimRun signImage s (p >>= f) m Q :=
  (h.bind fun t a c hp _ => hf t a c hp).conseq hm (by rintro _ _ _ ⟨_, _, _, _, _, _, h, _, rfl⟩ _; exact h)

attribute [local irreducible] seqM ftsMergeRowM

theorem oneRound {F : Nat} {B : Nat → Nat} (hO : FtsOwn.OwnerSignSpec F B) {s : MachineState} {seed : BitVec 128} {gd : GoodDigest} {r src dst : Nat}
    {tops : List (Node × Node)} (h : RdEnv s seed gd r src dst tops) (hr : r < 15) (hbuf : Bufs src dst) :
    SimRun signImage s (buildRound seed gd r tops) (nCap r * (F + 11) + 335 + rowK r)
      (fun t os c => t.pc = (if r = 0 then 0x2f8c#64 else 0x2ee8#64) ∧ (r ≠ 0 → t.getReg .x22 = BitVec.ofNat 64 (r - 1)) ∧
        t.getReg .x8 = BitVec.ofNat 64 (roundDst r dst) ∧ t.getReg .x9 = BitVec.ofNat 64 src ∧ t.getReg .x18 = BitVec.ofNat 64 (gd.owner r) ∧
        t.getReg .x21 = BitVec.ofNat 64 (nOwners gd.pos.U r) ∧ RegsPreserved rdClob s t ∧
        MemEqOutside (rdR (eEnd r) (eEnd (r + 1)) (gSlot r) (s.getReg .x2).toNat) s t ∧ os.length = nOwners gd.pos.U r ∧
        (∀ j < nOwners gd.pos.U r, OwnOut t gd r (roundDst r dst) j (os.getD j ([], 0, []))) ∧ FDigs t r (gd.ch.digits r) ∧ Cost c (rdK r) (nCap r * B r + rowB r)) := by
  obtain ⟨hc, hc0⟩ := nOwners_cap gd.pos r
  obtain ⟨v,k,y,hk,hy,sv,pv,v18,v19,v21,v23,vf,rv,mv⟩ := roundPre s h.pc gd r hr h.h22 h.ro h.dig
  have v2 := rv .x2 (by decide)
  obtain ⟨e1,e2,e3⟩ := h.sp
  change 0xdd3000 + 144 ≤ _ at e2
  have hL := h.hi
  have hs : src = 0xa0000 ∨ src = 0xa8000 := by unfold Bufs at hbuf; omega
  have vtp : r = 14 ∨ tops.length = nOwners gd.pos.U (r+1) ∧ TopsAt v src tops := by
    refine h.tp.imp id fun ⟨a,b⟩ => ⟨a,tops_frame mv (by omega) ?_ (fun n hn hn' => by simp; omega) b⟩
    rw [a]; exact (nOwners_cap gd.pos (r+1)).1
  have pass := SgRow.prepare SgRow.rowImage (seed := seed) (gd := gd) hr hbuf vtp pv (by unfold StackMS; rw [v2]; exact h.sp)
    (by rw [v2]; exact hL) ((rv _ (by decide)).trans h.h8) ((rv _ (by decide)).trans h.h9)
    v21 ((rv _ (by decide)).trans h.h22) v23 ((mv _ (by decide)).trans h.dig.pos)
    (seed_frame mv (by simp) h.sd)
  unfold buildRound
  refine passBind (SimRun.steps_then sv pass) (m₂ := nOwners gd.pos.U r * (F+11) + 5) ?_ (by
    have := Nat.mul_le_mul_right (F+11) hc; omega)
  rintro u ⟨seeds,mg⟩ c ⟨c0,⟨⟨pu,u20,u9,u23,⟨rpu,mpu⟩,sd,len,row⟩,cc⟩,_,rfl⟩
  have ru := rv.trans rpu (c := callerClob ++ [.x9,.x18,.x19,.x20,.x21,.x23]) (by decide) (by decide)
  have u2 := ru .x2 (by decide)
  have u18 := (rpu _ (by decide)).trans v18
  have u19 := (rpu _ (by decide)).trans v19
  have u21 := (rpu _ (by decide)).trans v21
  simp only [stk,v2] at mpu
  have mu : MemEqOutside [(0x1240,0x1260),FtsOwn.hbR,(0xb0000,0xf0000),(0x610000,0x620000),stk s 144] s u :=
    fun a ha => (mpu a (fun x hx => ha x (List.mem_cons_of_mem _ hx))).trans (mv a (fun x hx => ha x (by simp at hx; simp [hx])))
  have hu : OwEnv u seeds gd r src (roundDst r dst) tops mg := by
    refine ⟨len,row,ro_frame mu ?_ h.ro,dig_frame mu ?_ h.dig,sd,?_,
      h.tp.imp id fun ⟨a,b⟩ => ⟨a,tops_frame mu (by omega) ?_ ?_ b⟩,
      by unfold StackMS; rw [u2]; exact h.sp,by rw [u2];exact hL,
      (ru _ (by decide)).trans h.h8,u9,u18,u19,u21,(ru _ (by decide)).trans h.h22,u23⟩
    · intro n hn; simp [FtsOwn.hbR,stk]; unfold RODATA_LO at *; omega
    · intro n a b c; simp [FtsOwn.hbR,stk]; omega
    · intro d hd
      have h4 : (S2795.caps r).length ≤ 4 := by unfold S2795.caps; split_ifs <;> decide
      rw [← vf d hd,bv_ofNat_add 0x1240]
      exact getMem_frame mpu (by omega) (by simp [FtsOwn.hbR]; omega)
    · rw [a]; exact (nOwners_cap gd.pos (r+1)).1
    · intro n l u; simp [FtsOwn.hbR,stk]; omega
  have hb : buffers r src (roundDst r dst) := by
    unfold buffers roundDst; split_ifs <;> simp [hs]; exact hbuf
  have hdst : 0xa0000 ≤ roundDst r dst ∧ roundDst r dst + 0x8000 ≤ 0xf0000 := by
    unfold Bufs at hbuf; unfold roundDst; split <;> omega
  obtain ⟨m, hm⟩ : ∃ m, nOwners gd.pos.U r = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hc0).symm⟩
  have h1 := ownLoop hO hr hb m 0 u (by omega) hu pu u20
  rw [← hm, Nat.zero_add] at h1
  have hB : nOwners gd.pos.U r * B r ≤ nCap r * B r := Nat.mul_le_mul_right _ hc
  have hst : 64 * nOwners gd.pos.U r ≤ 0x8000 := by
    unfold nCap at hc; split_ifs at hc <;> omega
  refine SimRun.then_steps_var (M := 5) h1 ?_
  rintro t os c ⟨pt,rt,mt,hl,ho,hcost⟩ _
  rw [u2] at mt
  have q : ∀ x ∉ callerClob ++ [.x9, .x18, .x19, .x20, .x21, .x23], t.getReg x = s.getReg x := fun x hx => by
    rw [rt x, ru x hx]
    intro h'; apply hx
    rcases List.mem_cons.1 h' with rfl | h'
    · decide
    · exact List.mem_append_left _ h'
  have t22 : t.getReg .x22 = BitVec.ofNat 64 r := (q _ (by decide)).trans h.h22
  refine ⟨5, 5, _, le_rfl, symRun_sound bO5 (bsAt 50 5 (by decide)) t pt trivial, ?_, fun h0 => ?_, (rt .x9 (by decide)).trans u9,
    (q .x8 (by decide)).trans h.h8, (rt .x18 (by decide)).trans u18, (rt .x21 (by decide)).trans u21, ?_, ?_, hl, fun j hj => by have := ho j hj; rw [Nat.zero_add] at this; exact this, ?_, ?_⟩
  · have e := (bge_val hr t22).1
    simp only [Result.toState, SymState.toState_pc, bO5.res, E.eval, CmpOp.eval, BinOp.eval]
    exact e
  · exact (bge_val hr t22).2 h0
  · exact (ru.trans rt (c := rdClob) (by decide) (by decide)).trans (SymState.regsPreserved (clob := rdClob) rfl t _) (fun _ h => h) (fun _ h => h)
  · refine fun a ha => (frame_sub mt (fun n hn => ?_) a ha).trans (frame_sub mu (fun n hn => ?_) a ha)
    · simp only [rdR, List.forall_mem_cons] at hn
      obtain ⟨q1, q1', q2, q3, q4, qd, q5, q6, q7, _⟩ := hn
      rw [eEnd_eq r hr, eEnd_succ r hr, eEnd_eq r hr, ← Nat.add_assoc] at q6
      have w1 := wL_le (decide (0 ≤ gd.owner r)) r
      have w2 := wG_le (decide (0 ≤ gd.owner r)) r
      refine owR_out (w := 0) q1 q2 q3 ?_ q5 ?_ ?_
      · have hb := owner_room_at (gd := gd) (dst := roundDst r dst) (r := r) le_rfl
        simp only [ownerBase,Nat.mul_zero,Nat.add_zero] at hb ⊢
        omega
      · have e := edgeCount_eq r
        have : wL (decide (0 ≤ gd.owner r)) r = edgeCount r (roundL r) := by simp [wL]
        have : ftsEdgeOff r ≤ edgeStart r := by by_cases h : r = 0 <;> simp [edgeStart,h]; decide
        unfold slotA at *; omega
      · unfold slotA at *; omega
    · simp only [rdR, List.forall_mem_cons] at hn
      obtain ⟨q1,q1',_,_,q4,qd,q5,_⟩ := hn
      simp [FtsOwn.hbR,stk]; omega
  · intro d hd
    have h4 : (S2795.caps r).length ≤ 4 := by unfold S2795.caps; split_ifs <;> decide
    have hh := hu.ds d hd
    rw [bv_ofNat_add 0x1240] at hh ⊢
    have lo := Nat.le_add_right (roundDst r dst) (64 * ownerPairs r * 0)
    exact (getMem_frame mt (n := 0x1240 + 8*d) (by omega)
      (owR_far (n := 0x1240 + 8*d) (w := 0) hr (by omega) (by omega) (by unfold ownerBase; omega) (by omega))).trans hh
  · exact cost_mono (cost_add (cost_add (cost_steps (K := 330) hy) (show Cost c0 (rowK r) (rowB r) from cc)) (cost_add hcost (cost_steps (K := 5) le_rfl))) (by unfold rdK; omega) (by omega)

/-! ### All rounds -/

def rF (F : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => nCap r * (F + 11) + 335 + rowK r + rF F r
def rK : Nat → Nat
  | 0 => 0
  | r + 1 => rdK r + rK r
def rB (B : Nat → Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => nCap r * B r + rowB r + rB B r

theorem tops_append {s : MachineState} {dst : Nat} {xs ys : List (Node × Node)}
    (h : TopsAt s dst xs) (g : TopsAt s (dst + 64 * xs.length) ys) :
    TopsAt s dst (xs ++ ys) := by
  intro i hi
  by_cases hi' : i < xs.length
  · rw [List.getD_eq_getElem?_getD,List.getElem?_append_left hi']
    exact h i hi'
  · rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega)]
    rw [List.length_append] at hi
    have := g (i-xs.length) (by omega)
    rw [show dst + 64*xs.length + 64*(i-xs.length) = dst + 64*i by omega] at this
    exact this

abbrev OwnerOut := List (Node × Node) × Node × List Node

theorem tops_flat {s : MachineState} {dst r : Nat} (os : List OwnerOut)
    (h : ∀ i < os.length, (os.getD i ([],0,[])).1.length = ownerPairs r ∧
      TopsAt s (ownerBase dst r i) (os.getD i ([],0,[])).1) :
    (os.flatMap Prod.fst).length = ownerPairs r * os.length ∧ TopsAt s dst (os.flatMap Prod.fst) := by
  induction os generalizing dst with
  | nil => exact ⟨by simp,fun _ hi => by simp at hi⟩
  | cons o os ih =>
    obtain ⟨hl,ht⟩ := h 0 (by simp)
    change o.1.length = ownerPairs r at hl
    simp only [ownerBase,Nat.mul_zero,Nat.add_zero] at ht
    obtain ⟨len,tail⟩ := ih (dst := dst + 64 * o.1.length) fun i hi => by
      have hh := h (i+1) (by simpa using hi)
      rw [show ownerBase dst r (i+1) = ownerBase (dst + 64*o.1.length) r i by
        unfold ownerBase; rw [hl,Nat.mul_succ]; omega] at hh
      exact hh
    rw [List.flatMap_cons]
    exact ⟨by rw [List.length_append,len,hl,List.length_cons,Nat.mul_succ]; omega,tops_append ht tail⟩

theorem rounds_bound :
    rB ownB 15 ≤ BG_BASE ∧ rK 15 + 1000000 ≤ 90000000 + SG_D ∧ rF 11000 15 = rK 15 := by
  decide +kernel

theorem getD_app_l {l r : List Node} {i : Nat} (h : i < l.length) : (l ++ r).getD i 0 = l.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem getD_app_r {l r : List Node} {i : Nat} (h : l.length ≤ i) : (l ++ r).getD i 0 = r.getD (i - l.length) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-- The rounds leave the round-0 tops in a buffer, and the guard value and all edges in their slots. -/
def RdOut (s t : MachineState) (gd : GoodDigest) (fb n : Nat) (o : List (Node × Node) × Node × List Node) : Prop :=
  t.pc = 0x2f8c#64 ∧ t.getReg .x8 = BitVec.ofNat 64 fb ∧ TopsAt t fb o.1 ∧ o.1.length = 4 * gd.pos.U ∧
  t.getReg .x18 = BitVec.ofNat 64 (gd.owner 0) ∧ t.getReg .x21 = BitVec.ofNat 64 gd.pos.U ∧ RegsPreserved rdClob s t ∧
  MemEqOutside (rdR 0 (eEnd n) (gSlot (n - 1)) (s.getReg .x2).toNat) s t ∧ (n = 15 → NodeAt t (BitVec.ofNat 64 (slotA 0)) o.2.1) ∧
  FDigs t 0 (gd.ch.digits 0) ∧ o.2.2.length = eEnd n - 2 ∧ ∀ i < eEnd n - 2, NodeAt t (BitVec.ofNat 64 (slotA (3 + i))) (o.2.2.getD i 0)

theorem allRounds {F : Nat} {B : Nat → Nat} (hO : FtsOwn.OwnerSignSpec F B) {seed : BitVec 128} {gd : GoodDigest} :
    ∀ (r : Nat), r < 15 → ∀ (s : MachineState) (src dst : Nat) (tops : List (Node × Node)), RdEnv s seed gd r src dst tops → Bufs src dst →
    SimRun signImage s (ftsRoundsM seed gd (r + 1) tops) (rF F (r + 1)) (fun t o c => RdOut s t gd 0xc0000 (r + 1) o ∧ Cost c (rK (r + 1)) (rB B (r + 1))) := by
  intro r
  induction r with
  | zero =>
    intro hr s src dst tops h hbuf
    have h1 := (oneRound hO h hr hbuf).map (fun os => ((os.flatMap Prod.fst, (0 : Node), [] ++ (os.getD (gd.owner 0) ([], 0, [])).2.2) :
      List (Node × Node) × Node × List Node))
    have e : ftsRoundsM seed gd (0 + 1) tops = (fun os => ((os.flatMap Prod.fst, (0 : Node), [] ++ (os.getD (gd.owner 0) ([], 0, [])).2.2) :
        List (Node × Node) × Node × List Node)) <$> buildRound seed gd 0 tops := by
      simp only [ftsRoundsM, map_eq_bind_pure_comp,buildRound,prepareM,if_neg (by decide : ¬ (0:Nat) = 14),bind_assoc,pure_bind]; rfl
    rw [e]
    refine h1.conseq (by simp only [rF]; omega) ?_
    rintro t o c ⟨os, ⟨p1, _, a8, _, a18, a21, r1, m1, l1, o1, fd, c1⟩, rfl⟩ _
    obtain ⟨_, _, g3, g4⟩ := o1 _ (owner_lt gd hr)
    have g3 := (g3 rfl).2
    obtain ⟨len,ts⟩ := tops_flat (s := t) (dst := 0xc0000) (r := 0) os fun i hi => by
      rw [l1] at hi
      exact ⟨(o1 i hi).1,(o1 i hi).2.1⟩
    rw [l1] at len
    exact ⟨⟨p1,a8,ts,len,a18,a21,r1,m1,fun c => absurd c (by decide),fd,g4,g3⟩,
      cost_mono c1 (by simp only [rK]; omega) (by simp only [rB]; omega)⟩
  | succ r ih =>
    intro hr s src dst tops h hbuf
    have h1 := oneRound hO h hr hbuf
    let fin := fun (os : List OwnerOut) (x : List (Node × Node) × Node × List Node) =>
      ((x.1, if r + 1 = 14 then (os.getD (gd.owner (r + 1)) ([], 0, [])).2.1 else x.2.1, x.2.2 ++ (os.getD (gd.owner (r + 1)) ([], 0, [])).2.2) :
        List (Node × Node) × Node × List Node)
    have e : ftsRoundsM seed gd (r + 1 + 1) tops = buildRound seed gd (r+1) tops >>= fun os => fin os <$> ftsRoundsM seed gd (r + 1) (os.flatMap Prod.fst) := by
      rw [ftsRoundsM,buildRound,prepareM]
      by_cases he : r+1 = 14 <;> simp only [fin,Function.comp_def,he, if_true, if_false, bind_assoc,pure_bind,map_eq_bind_pure_comp]
    rw [e]
    obtain ⟨e1, e2, e3⟩ := h.sp
    have hL := h.hi
    have hb1 := eEnd_le (r + 1 + 1) (by omega)
    have hb2 := eEnd_succ (r + 1) hr
    have low : 2 ≤ eEnd (r+1) := by
      rw [eEnd]
      have : 2 ≤ roundL r := by unfold roundL; split_ifs <;> decide
      omega
    change 0xdd3000 + 144 ≤ _ at e2
    have hg := gSlot_le (r + 1)
    have h2 := h1.bind (ideal₂ := fun os => fin os <$> ftsRoundsM seed gd (r + 1) (os.flatMap Prod.fst)) (m₂ := rF F (r + 1)) (fun t os c ht _ => by
      obtain ⟨p1, a22, a8, a9, _, _, r1, m1, l1, o1, _, _⟩ := ht
      have g2 := r1 .x2 (by decide)
      have far : ∀ n w, n + w < 0x1000 ∨ 0x1060 ≤ n → n + w < 0x1240 ∨ 0x1260 ≤ n → n + w < 0x2000 ∨ 0x620000 ≤ n → n + w < (s.getReg .x2).toNat - 144 ∨ (s.getReg .x2).toNat ≤ n →
          ∀ x ∈ rdR (eEnd (r + 1)) (eEnd (r + 1 + 1)) (gSlot (r + 1)) (s.getReg .x2).toNat, n + w < x.1 ∨ x.2 ≤ n := fun n w a b c d => by
        refine rdR_out a b ?_ ?_ ?_ ?_ d ?_ ?_ <;> (try unfold slotA) <;> omega
      obtain ⟨len,ts⟩ := tops_flat (s := t) (dst := dst) (r := r+1) os fun i hi => by
        rw [l1] at hi
        exact ⟨(o1 i hi).1,(o1 i hi).2.1⟩
      rw [l1,ownerPairs,if_neg (by omega),one_mul] at len
      refine (ih (by omega) t dst src (os.flatMap Prod.fst) ⟨p1, ?_, ?_, ?_, Or.inr ⟨len,ts⟩, ?_, ?_, a8, a9, a22 (by omega)⟩ hbuf.swap).map (fin os)
      · exact ro_frame m1 (fun n hn => far n 0 (by unfold RODATA_LO at hn; omega) (by unfold RODATA_LO at hn; omega) (by unfold RODATA_LO at hn; omega) (by omega)) h.ro
      · exact dig_frame m1 (fun n a b c => far n 0 (by omega) (by omega) (by omega) (by omega)) h.dig
      · exact seed_frame m1 (far 0x10 8 (by omega) (by omega) (by omega) (by omega)) h.sd
      · unfold StackMS; rw [g2]; exact h.sp
      · rw [g2]; exact hL)
    refine h2.conseq (by simp only [rF]; omega) ?_
    rintro v o c ⟨t, os, c1, c2, ⟨_, _, _, _, _, _, r1, m1, l1, o1, _, k1⟩, _, ⟨x, ⟨⟨p2, b8, b2, l2, a18, a21, r2, m2, _, fd, n2, d2⟩, k2⟩, rfl⟩, _, rfl⟩ _
    rw [r1 .x2 (by decide)] at m2
    have hg0 : gSlot (r + 1 - 1) = 0 := if_neg (by omega)
    rw [hg0] at m2
    obtain ⟨_, _, g3, g4⟩ := o1 _ (owner_lt gd hr)
    obtain ⟨g3, g5⟩ := g3 rfl
    have slot : ∀ j < 47, j = 0 ∨ 1 + eEnd (r + 1) ≤ j → ∀ x ∈ rdR 0 (eEnd (r + 1)) 0 (s.getReg .x2).toNat, slotA j + 16 < x.1 ∨ x.2 ≤ slotA j := fun j hj hj' => by
      refine rdR_out ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> unfold slotA <;> omega
    simp only [edgeCount,edgeStart,if_neg (show r+1 ≠ 0 by omega),Nat.sub_zero] at g4 g5
    refine ⟨⟨p2, b8, b2, l2, a18, a21, r1.trans r2 (fun _ h => h) (fun _ h => h), ?_, fun c => ?_, fd, ?_, fun i hi => ?_⟩,
      cost_mono (cost_add k1 k2) (by simp only [rK]; omega) (by simp only [rB]; omega)⟩
    · refine (frame_sub m1 fun n hn => ?_).trans (frame_sub m2 fun n hn => ?_) <;>
      · simp only [rdR, List.forall_mem_cons] at hn
        obtain ⟨q1, q1', q2, q3, q4, qd, q5, q6, q7, _⟩ := hn
        refine rdR_out (w := 0) q1 q1' q2 q3 q4 qd q5 ?_ ?_ <;> simp only [Nat.add_sub_cancel] at q7 <;> unfold slotA at * <;> omega
    · have c' : r + 1 = 14 := by omega
      change NodeAt v _ (if r + 1 = 14 then _ else _)
      rw [if_pos c']
      exact node_frame m2 (by decide) (slot 0 (by decide) (Or.inl rfl)) (g3 c')
    · change (x.2.2 ++ _).length = _
      rw [List.length_append, n2, g4, hb2]; omega
    · change NodeAt v _ ((x.2.2 ++ _).getD i 0)
      by_cases c : i < eEnd (r + 1) - 2
      · rw [getD_app_l (by rw [n2]; exact c)]; exact d2 i c
      · rw [getD_app_r (by rw [n2]; omega), n2]
        have := g5 (i - (eEnd (r + 1) - 2)) (by omega)
        rw [← eEnd_eq (r + 1) hr, show 1 + eEnd (r + 1) + (i - (eEnd (r + 1) - 2)) = 3 + i by omega] at this
        exact node_frame m2 (by unfold slotA; omega) (slot (3 + i) (by omega) (Or.inr (by omega))) this

/-! ### Hybrid VM (`ColdSteps` + `TopRun`) lift -/

section Hyb

open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe
open SgRow (rowB rowKHyb prepareM prepare_hyb)

/-- Hybrid non-oracle cycle bound for one round (`1` active owner, `nCap r - 1` inactive owners). -/
def rdKHyb (C : Nat → Bool → Nat) (r : Nat) : Nat :=
  nCap r * (C r false + 231) + (C r true - C r false) + 7035 + rowKHyb r

theorem passBind_top {s : MachineState} {α β : Type} {p : OracleComp HashSpec α} {f : α → OracleComp HashSpec β}
    {m₁ m₂ m : Nat} {P : MachineState → α → ExecCost → Prop} {Q : MachineState → β → ExecCost → Prop}
    (h : TopRun s p m₁ P)
    (hf : ∀ t a c, P t a c → TopRun t (f a) m₂ (fun u b c' => Q u b (c.add c')))
    (hm : m₁ + m₂ ≤ m) : TopRun s (p >>= f) m Q :=
  (h.bind fun t a c hp _ => hf t a c hp).conseq hm (by rintro _ _ _ ⟨_, _, _, _, _, _, h, _, rfl⟩ _; exact h)

theorem oneRound_hyb {F : Nat} {C : Nat → Bool → Nat} {B : Nat → Nat} (hO : OwnerSpecHyb F C B)
    (hC_le : ∀ r < 15, C r false ≤ C r true) {s : MachineState} {seed : BitVec 128} {gd : GoodDigest} {r src dst : Nat}
    {tops : List (Node × Node)} (h : RdEnv s seed gd r src dst tops) (hsp : StackSignSafe s 144) (hr : r < 15) (hbuf : Bufs src dst) :
    TopRun s (buildRound seed gd r tops) (nCap r * (F + 231) + 7035 + rowKHyb r + 18 * rowB r)
      (fun t os c => t.pc = (if r = 0 then 0x2f8c#64 else 0x2ee8#64) ∧ (r ≠ 0 → t.getReg .x22 = BitVec.ofNat 64 (r - 1)) ∧
        t.getReg .x8 = BitVec.ofNat 64 (roundDst r dst) ∧ t.getReg .x9 = BitVec.ofNat 64 src ∧ t.getReg .x18 = BitVec.ofNat 64 (gd.owner r) ∧
        t.getReg .x21 = BitVec.ofNat 64 (nOwners gd.pos.U r) ∧ RegsPreserved rdClob s t ∧
        MemEqOutside (rdR (eEnd r) (eEnd (r + 1)) (gSlot r) (s.getReg .x2).toNat) s t ∧ os.length = nOwners gd.pos.U r ∧
        (∀ j < nOwners gd.pos.U r, OwnOut t gd r (roundDst r dst) j (os.getD j ([], 0, []))) ∧ FDigs t r (gd.ch.digits r) ∧ Cost c (rdKHyb C r) (nCap r * B r + rowB r)) := by
  obtain ⟨hc, hc0⟩ := nOwners_cap gd.pos r
  obtain ⟨v, k, y, hk, hy, sv, pv, v18, v19, v21, v23, vf, rv, mv⟩ := roundPre_cold s h.pc gd r hr h.h22 h.ro h.dig
  have v2 := rv .x2 (by decide)
  obtain ⟨e1, e2, e3⟩ := h.sp
  change 0xdd3000 + 144 ≤ _ at e2
  have hL := h.hi
  have hs : src = 0xa0000 ∨ src = 0xa8000 := by unfold Bufs at hbuf; omega
  have vtp : r = 14 ∨ tops.length = nOwners gd.pos.U (r + 1) ∧ TopsAt v src tops := by
    refine h.tp.imp id fun ⟨a, b⟩ => ⟨a, tops_frame mv (by omega) ?_ (fun n hn hn' => by simp; omega) b⟩
    rw [a]; exact (nOwners_cap gd.pos (r + 1)).1
  have vsp : StackSignSafe v 144 := by unfold StackSignSafe StackSign StackMS; rw [v2]; exact hsp
  have pass := prepare_hyb SgRow.rowImage (seed := seed) (gd := gd) hr hbuf vtp pv vsp
    (by rw [v2]; exact hL) ((rv _ (by decide)).trans h.h8) ((rv _ (by decide)).trans h.h9)
    v21 ((rv _ (by decide)).trans h.h22) v23 ((mv _ (by decide)).trans h.dig.pos)
    (seed_frame mv (by simp) h.sd)
  unfold buildRound
  refine passBind_top (TopRun.steps_then sv pass) (m₂ := nOwners gd.pos.U r * (F + 231) + 21 * 5) ?_ (by
    have := Nat.mul_le_mul_right (F + 231) hc; omega)
  rintro u ⟨seeds, mg⟩ c ⟨c0, c1, _, hc0c, hc0b, _, ⟨⟨pu, u20, u9, u23, ⟨rpu, mpu⟩, sd, len, row⟩, cc⟩, _, rfl⟩
  have ru := rv.trans rpu (c := callerClob ++ [.x9, .x18, .x19, .x20, .x21, .x23]) (by decide) (by decide)
  have u2 := ru .x2 (by decide)
  have u18 := (rpu _ (by decide)).trans v18
  have u19 := (rpu _ (by decide)).trans v19
  have u21 := (rpu _ (by decide)).trans v21
  simp only [stk, v2] at mpu
  have mu : MemEqOutside [(0x1240, 0x1260), FtsOwn.hbR, (0xb0000, 0xf0000), (0x610000, 0x620000), stk s 144] s u :=
    fun a ha => (mpu a (fun x hx => ha x (List.mem_cons_of_mem _ hx))).trans (mv a (fun x hx => ha x (by simp at hx; simp [hx])))
  have hu : OwEnv u seeds gd r src (roundDst r dst) tops mg := by
    refine ⟨len, row, ro_frame mu ?_ h.ro, dig_frame mu ?_ h.dig, sd, ?_,
      h.tp.imp id fun ⟨a, b⟩ => ⟨a, tops_frame mu (by omega) ?_ ?_ b⟩,
      by unfold StackMS; rw [u2]; exact h.sp, by rw [u2]; exact hL,
      (ru _ (by decide)).trans h.h8, u9, u18, u19, u21, (ru _ (by decide)).trans h.h22, u23⟩
    · intro n hn; simp [FtsOwn.hbR, stk]; unfold RODATA_LO at *; omega
    · intro n a b c; simp [FtsOwn.hbR, stk]; omega
    · intro d hd
      have h4 : (S2795.caps r).length ≤ 4 := by unfold S2795.caps; split_ifs <;> decide
      rw [← vf d hd, bv_ofNat_add 0x1240]
      exact getMem_frame mpu (by omega) (by simp [FtsOwn.hbR]; omega)
    · rw [a]; exact (nOwners_cap gd.pos (r + 1)).1
    · intro n l u; simp [FtsOwn.hbR, stk]; omega
  have usp : StackSignSafe u 144 := by unfold StackSignSafe StackSign StackMS; rw [u2]; exact hsp
  have hb : buffers r src (roundDst r dst) := by
    unfold buffers roundDst; split_ifs <;> simp [hs]; exact hbuf
  have hdst : 0xa0000 ≤ roundDst r dst ∧ roundDst r dst + 0x8000 ≤ 0xf0000 := by
    unfold Bufs at hbuf; unfold roundDst; split <;> omega
  obtain ⟨m, hm⟩ : ∃ m, nOwners gd.pos.U r = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hc0).symm⟩
  have h1 := ownLoop_hyb hO hC_le hr hb m 0 u (by omega) hu usp pu u20
  rw [← hm, Nat.zero_add] at h1
  have hB : nOwners gd.pos.U r * B r ≤ nCap r * B r := Nat.mul_le_mul_right _ hc
  have hC : nOwners gd.pos.U r * (C r false + 231) ≤ nCap r * (C r false + 231) := Nat.mul_le_mul_right _ hc
  have hst : 64 * nOwners gd.pos.U r ≤ 0x8000 := by
    unfold nCap at hc; split_ifs at hc <;> omega
  refine TopRun.then_steps_var (M := 5) h1 ?_
  rintro t os c ⟨pt, rt, mt, hl, ho, hcost⟩ _
  rw [u2] at mt
  have q : ∀ x ∉ callerClob ++ [.x9, .x18, .x19, .x20, .x21, .x23], t.getReg x = s.getReg x := fun x hx => by
    rw [rt x, ru x hx]
    intro h'; apply hx
    rcases List.mem_cons.1 h' with rfl | h'
    · decide
    · exact List.mem_append_left _ h'
  have t22 : t.getReg .x22 = BitVec.ofNat 64 r := (q _ (by decide)).trans h.h22
  refine ⟨5, 5, _, le_rfl, symRun_cold_sound bO5 (bsAt 50 5 (by decide)) t pt trivial, fun hk5 hc5 _ h5c => ⟨?_, fun h0 => ?_, (rt .x9 (by decide)).trans u9,
    (q .x8 (by decide)).trans h.h8, (rt .x18 (by decide)).trans u18, (rt .x21 (by decide)).trans u21, ?_, ?_, hl, fun j hj => by have := ho j hj; rw [Nat.zero_add] at this; exact this, ?_, ?_⟩⟩
  · have e := (bge_val hr t22).1
    simp only [Result.toState, SymState.toState_pc, bO5.res, E.eval, CmpOp.eval, BinOp.eval]
    exact e
  · exact (bge_val hr t22).2 h0
  · exact (ru.trans rt (c := rdClob) (by decide) (by decide)).trans (SymState.regsPreserved (clob := rdClob) rfl t _) (fun _ h => h) (fun _ h => h)
  · refine fun a ha => (frame_sub mt (fun n hn => ?_) a ha).trans (frame_sub mu (fun n hn => ?_) a ha)
    · simp only [rdR, List.forall_mem_cons] at hn
      obtain ⟨q1, q1', q2, q3, q4, qd, q5, q6, q7, _⟩ := hn
      rw [eEnd_eq r hr, eEnd_succ r hr, eEnd_eq r hr, ← Nat.add_assoc] at q6
      have w1 := wL_le (decide (0 ≤ gd.owner r)) r
      have w2 := wG_le (decide (0 ≤ gd.owner r)) r
      refine owR_out (w := 0) q1 q2 q3 ?_ q5 ?_ ?_
      · have hb := owner_room_at (gd := gd) (dst := roundDst r dst) (r := r) le_rfl
        simp only [ownerBase, Nat.mul_zero, Nat.add_zero] at hb ⊢
        omega
      · have e := edgeCount_eq r
        have : wL (decide (0 ≤ gd.owner r)) r = edgeCount r (roundL r) := by simp [wL]
        have : ftsEdgeOff r ≤ edgeStart r := by by_cases h : r = 0 <;> simp [edgeStart, h]; decide
        unfold slotA at *; omega
      · unfold slotA at *; omega
    · simp only [rdR, List.forall_mem_cons] at hn
      obtain ⟨q1, q1', _, _, q4, qd, q5, _⟩ := hn
      simp [FtsOwn.hbR, stk]; omega
  · intro d hd
    have h4 : (S2795.caps r).length ≤ 4 := by unfold S2795.caps; split_ifs <;> decide
    have hh := hu.ds d hd
    rw [bv_ofNat_add 0x1240] at hh ⊢
    have lo := Nat.le_add_right (roundDst r dst) (64 * ownerPairs r * 0)
    exact (getMem_frame mt (n := 0x1240 + 8 * d) (by omega)
      (owR_far (n := 0x1240 + 8 * d) (w := 0) hr (by omega) (by omega) (by unfold ownerBase; omega) (by omega))).trans hh
  · have hc0 : Cost c0 6930 0 := by simp only [Cost, hc0b]; omega
    exact cost_mono (cost_add (cost_add hc0 (show Cost c1 (rowKHyb r) (rowB r) from cc)) (cost_add hcost (cost_steps (K := 105) (by omega)))) (by unfold rdKHyb; split_ifs <;> omega) (by omega)

def rFHyb (F : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => nCap r * (F + 231) + 7035 + rowKHyb r + 18 * rowB r + rFHyb F r

def rKHyb (C : Nat → Bool → Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => rdKHyb C r + rKHyb C r

theorem rounds_bound_hyb :
    rB ownB 15 ≤ BG_BASE ∧ rKHyb ownCHyb 15 ≤ 453_720_000 ∧ rFHyb 56100 15 ≤ 671_470_000 := by
  decide +kernel

theorem allRounds_hyb {F : Nat} {C : Nat → Bool → Nat} {B : Nat → Nat} (hO : OwnerSpecHyb F C B)
    (hC_le : ∀ r < 15, C r false ≤ C r true) {seed : BitVec 128} {gd : GoodDigest} :
    ∀ (r : Nat), r < 15 → ∀ (s : MachineState) (src dst : Nat) (tops : List (Node × Node)),
    RdEnv s seed gd r src dst tops → StackSignSafe s 144 → Bufs src dst →
    TopRun s (ftsRoundsM seed gd (r + 1) tops) (rFHyb F (r + 1)) (fun t o c => RdOut s t gd 0xc0000 (r + 1) o ∧ Cost c (rKHyb C (r + 1)) (rB B (r + 1))) := by
  intro r
  induction r with
  | zero =>
    intro hr s src dst tops h hsp hbuf
    have h1 := (oneRound_hyb hO hC_le h hsp hr hbuf).map (fun os => ((os.flatMap Prod.fst, (0 : Node), [] ++ (os.getD (gd.owner 0) ([], 0, [])).2.2) :
      List (Node × Node) × Node × List Node))
    have e : ftsRoundsM seed gd (0 + 1) tops = (fun os => ((os.flatMap Prod.fst, (0 : Node), [] ++ (os.getD (gd.owner 0) ([], 0, [])).2.2) :
        List (Node × Node) × Node × List Node)) <$> buildRound seed gd 0 tops := by
      simp only [ftsRoundsM, map_eq_bind_pure_comp, buildRound, prepareM, if_neg (by decide : ¬ (0 : Nat) = 14), bind_assoc, pure_bind]; rfl
    rw [e]
    refine h1.conseq (by simp only [rFHyb]; omega) ?_
    rintro t o c ⟨os, ⟨p1, _, a8, _, a18, a21, r1, m1, l1, o1, fd, c1⟩, rfl⟩ _
    obtain ⟨_, _, g3, g4⟩ := o1 _ (owner_lt gd hr)
    have g3 := (g3 rfl).2
    obtain ⟨len, ts⟩ := tops_flat (s := t) (dst := 0xc0000) (r := 0) os fun i hi => by
      rw [l1] at hi
      exact ⟨(o1 i hi).1, (o1 i hi).2.1⟩
    rw [l1] at len
    exact ⟨⟨p1, a8, ts, len, a18, a21, r1, m1, fun c => absurd c (by decide), fd, g4, g3⟩,
      cost_mono c1 (by simp only [rKHyb]; omega) (by simp only [rB]; omega)⟩
  | succ r ih =>
    intro hr s src dst tops h hsp hbuf
    have h1 := oneRound_hyb hO hC_le h hsp hr hbuf
    let fin := fun (os : List OwnerOut) (x : List (Node × Node) × Node × List Node) =>
      ((x.1, if r + 1 = 14 then (os.getD (gd.owner (r + 1)) ([], 0, [])).2.1 else x.2.1, x.2.2 ++ (os.getD (gd.owner (r + 1)) ([], 0, [])).2.2) :
        List (Node × Node) × Node × List Node)
    have e : ftsRoundsM seed gd (r + 1 + 1) tops = buildRound seed gd (r + 1) tops >>= fun os => fin os <$> ftsRoundsM seed gd (r + 1) (os.flatMap Prod.fst) := by
      rw [ftsRoundsM, buildRound, prepareM]
      by_cases he : r + 1 = 14 <;> simp only [fin, Function.comp_def, he, if_true, if_false, bind_assoc, pure_bind, map_eq_bind_pure_comp]
    rw [e]
    obtain ⟨e1, e2, e3⟩ := h.sp
    have hL := h.hi
    have hb1 := eEnd_le (r + 1 + 1) (by omega)
    have hb2 := eEnd_succ (r + 1) hr
    have low : 2 ≤ eEnd (r + 1) := by
      rw [eEnd]
      have : 2 ≤ roundL r := by unfold roundL; split_ifs <;> decide
      omega
    change 0xdd3000 + 144 ≤ _ at e2
    have hg := gSlot_le (r + 1)
    have h2 := h1.bind (ideal₂ := fun os => fin os <$> ftsRoundsM seed gd (r + 1) (os.flatMap Prod.fst)) (m₂ := rFHyb F (r + 1)) (fun t os c ht _ => by
      obtain ⟨p1, a22, a8, a9, _, _, r1, m1, l1, o1, _, _⟩ := ht
      have g2 := r1 .x2 (by decide)
      have far : ∀ n w, n + w < 0x1000 ∨ 0x1060 ≤ n → n + w < 0x1240 ∨ 0x1260 ≤ n → n + w < 0x2000 ∨ 0x620000 ≤ n → n + w < (s.getReg .x2).toNat - 144 ∨ (s.getReg .x2).toNat ≤ n →
          ∀ x ∈ rdR (eEnd (r + 1)) (eEnd (r + 1 + 1)) (gSlot (r + 1)) (s.getReg .x2).toNat, n + w < x.1 ∨ x.2 ≤ n := fun n w a b c d => by
        refine rdR_out a b ?_ ?_ ?_ ?_ d ?_ ?_ <;> (try unfold slotA) <;> omega
      obtain ⟨len, ts⟩ := tops_flat (s := t) (dst := dst) (r := r + 1) os fun i hi => by
        rw [l1] at hi
        exact ⟨(o1 i hi).1, (o1 i hi).2.1⟩
      rw [l1, ownerPairs, if_neg (by omega), one_mul] at len
      refine (ih (by omega) t dst src (os.flatMap Prod.fst) ⟨p1, ?_, ?_, ?_, Or.inr ⟨len, ts⟩, ?_, ?_, a8, a9, a22 (by omega)⟩
        (by unfold StackSignSafe StackSign StackMS; rw [g2]; exact hsp) hbuf.swap).map (fin os)
      · exact ro_frame m1 (fun n hn => far n 0 (by unfold RODATA_LO at hn; omega) (by unfold RODATA_LO at hn; omega) (by unfold RODATA_LO at hn; omega) (by omega)) h.ro
      · exact dig_frame m1 (fun n a b c => far n 0 (by omega) (by omega) (by omega) (by omega)) h.dig
      · exact seed_frame m1 (far 0x10 8 (by omega) (by omega) (by omega) (by omega)) h.sd
      · unfold StackMS; rw [g2]; exact h.sp
      · rw [g2]; exact hL)
    refine h2.conseq (by simp only [rFHyb]; omega) ?_
    rintro v o c ⟨t, os, c1, c2, ⟨_, _, _, _, _, _, r1, m1, l1, o1, _, k1⟩, _, ⟨x, ⟨⟨p2, b8, b2, l2, a18, a21, r2, m2, _, fd, n2, d2⟩, k2⟩, rfl⟩, _, rfl⟩ _
    rw [r1 .x2 (by decide)] at m2
    have hg0 : gSlot (r + 1 - 1) = 0 := if_neg (by omega)
    rw [hg0] at m2
    obtain ⟨_, _, g3, g4⟩ := o1 _ (owner_lt gd hr)
    obtain ⟨g3, g5⟩ := g3 rfl
    have slot : ∀ j < 47, j = 0 ∨ 1 + eEnd (r + 1) ≤ j → ∀ x ∈ rdR 0 (eEnd (r + 1)) 0 (s.getReg .x2).toNat, slotA j + 16 < x.1 ∨ x.2 ≤ slotA j := fun j hj hj' => by
      refine rdR_out ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> unfold slotA <;> omega
    simp only [edgeCount, edgeStart, if_neg (show r + 1 ≠ 0 by omega), Nat.sub_zero] at g4 g5
    refine ⟨⟨p2, b8, b2, l2, a18, a21, r1.trans r2 (fun _ h => h) (fun _ h => h), ?_, fun c => ?_, fd, ?_, fun i hi => ?_⟩,
      cost_mono (cost_add k1 k2) (by simp only [rKHyb]; omega) (by simp only [rB]; omega)⟩
    · refine (frame_sub m1 fun n hn => ?_).trans (frame_sub m2 fun n hn => ?_) <;>
      · simp only [rdR, List.forall_mem_cons] at hn
        obtain ⟨q1, q1', q2, q3, q4, qd, q5, q6, q7, _⟩ := hn
        refine rdR_out (w := 0) q1 q1' q2 q3 q4 qd q5 ?_ ?_ <;> simp only [Nat.add_sub_cancel] at q7 <;> unfold slotA at * <;> omega
    · have c' : r + 1 = 14 := by omega
      change NodeAt v _ (if r + 1 = 14 then _ else _)
      rw [if_pos c']
      exact node_frame m2 (by decide) (slot 0 (by decide) (Or.inl rfl)) (g3 c')
    · change (x.2.2 ++ _).length = _
      rw [List.length_append, n2, g4, hb2]; omega
    · change NodeAt v _ ((x.2.2 ++ _).getD i 0)
      by_cases c : i < eEnd (r + 1) - 2
      · rw [getD_app_l (by rw [n2]; exact c)]; exact d2 i c
      · rw [getD_app_r (by rw [n2]; omega), n2]
        have := g5 (i - (eEnd (r + 1) - 2)) (by omega)
        rw [← eEnd_eq (r + 1) hr, show 1 + eEnd (r + 1) + (i - (eEnd (r + 1) - 2)) = 3 + i by omega] at this
        exact node_frame m2 (by unfold slotA; omega) (slot (3 + i) (by omega) (Or.inr (by omega))) this

theorem allRounds_bgs_hyb {seed : BitVec 128} {gd : GoodDigest}
    (r : Nat) (hr : r < 15) (s : MachineState) (src dst : Nat) (tops : List (Node × Node))
    (h : RdEnv s seed gd r src dst tops) (hsp : StackSignSafe s 144) (hbuf : Bufs src dst) :
    TopRun s (ftsRoundsM seed gd (r + 1) tops) (rFHyb 56100 (r + 1)) (fun t o c => RdOut s t gd 0xc0000 (r + 1) o ∧ Cost c (rKHyb ownCHyb (r + 1)) (rB ownB (r + 1))) :=
  allRounds_hyb FtsOwn.bgsOwner_hyb ownCHyb_bounds.2.1 r hr s src dst tops h hsp hbuf

end Hyb

end ShrincsGolfCandidate.S2769.Machine.FtsSignP
