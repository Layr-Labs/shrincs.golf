-- Modified 2026-12-21 (Yukon, S4b: four runs identical in the three Row blocks (carry residue+save, setup tag/stack, the driver's carry and tree-word loads, the stage tail) become calls to one shared copy at 0x4c00; the rows are packed from 0x47ac and the image end's `setup` and `carryCode` (49 words) move into the freed words at 0x4c98; signer 21844 -> 21648 bytes; ours): `Ready.pos` = 0x4c98 (the moved setup).
-- Yukon, C18: the signer's fallback calls the lazy walk's pieces (idea: RKursatV, submission 979dcf0d, change 18); the signer relinked -368 B (ours)
-- Modified 2026-12-20 (Yukon, R3B: site 1's unrolled init calls the shared init; the shared init's stores as a loop; the signer relinked -116 B; ours)
-- Modified 2026-12-20 (Yukon, R3A: dead/no-op words removed (C: decoder words 51..57; parent; D) and the signer relinked -72 B; ours)
-- Modified 2026-12-20 (Yukon, F1: signer fallback cut 1, the signer's schedule becomes a copy of the keygen's `scheduleK` (K schedule proofs restored from our U2 tree; xori fold in the copy, xori idea: gunjoh001, submission 9261ebb4) and the signer is relinked -180 B; ours)
-- Modified 2026-12-20 (Yukon, XO: the signer's slot pair `xori x7,x7,4; add x6,x6,x7` becomes `xori x6,x28,4` at its 6 sites (SrRead.indexCode 14 -> 13 words) and the signer is relinked; idea: gunjoh001, submission 9261ebb4 (peephole), relink ours)
-- Modified 2026-12-19 (Yukon, SR: mechanical signer relink, 3 dead nop words dropped from the signer image and every jump and code address across them re-encoded; ours)
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.FtsSignOwn

namespace ShrincsGolfCandidate.S2769.Machine.FtsSignP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

set_option maxHeartbeats 1500000
variable {im : Image}

def Bufs (src dst : Nat) : Prop := src = 0xa0000 ∧ dst = 0xa8000 ∨ src = 0xa8000 ∧ dst = 0xa0000
theorem Bufs.swap {src dst : Nat} (h : Bufs src dst) : Bufs dst src := by unfold Bufs at *; omega

structure RdEnv (s : MachineState) (seed : BitVec 128) (gd : GoodDigest) (r src dst : Nat) (tops : List (Node × Node)) : Prop where
  pc : s.pc = FtsSignP.pc 4
  ro : Survive.RodataAt s
  dig : Survive.DigMem s gd
  sd : SkSeedInMem s seed
  tp : r = 14 ∨ tops.length = nOwners gd.pos.U (r + 1) ∧ TopsAt s src tops
  sp : s.getReg .x2 = 0xfa0000
  h8 : s.getReg .x8 = BitVec.ofNat 64 src
  h9 : s.getReg .x9 = BitVec.ofNat 64 dst
  h22 : s.getReg .x22 = BitVec.ofNat 64 r

def rdR (a b g sp : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1240, 0x1260), (0x4500, 0x4540), (0x5c200, 0x5c600), (0xa0000, 0xf0000), (0x40000,0x60000), (sp - 144, sp), (slotA (1 + a), slotA (1 + b)),
    (slotA 0, slotA g)]

theorem rdR_out {a b g sp n w : Nat} (h1 : n + w < 0x1000 ∨ 0x1060 ≤ n) (h1' : n + w < 0x1240 ∨ 0x1260 ≤ n) (h2 : n + w < 0x4500 ∨ 0x4540 ≤ n)
    (h3 : n + w < 0x5c200 ∨ 0x5c600 ≤ n) (h4 : n + w < 0xa0000 ∨ 0xf0000 ≤ n) (hd : n + w < 0x40000 ∨ 0x60000 ≤ n) (h5 : n + w < sp - 144 ∨ sp ≤ n)
    (h6 : n + w < slotA (1 + a) ∨ slotA (1 + b) ≤ n) (h7 : n + w < slotA 0 ∨ slotA g ≤ n) : ∀ x ∈ rdR a b g sp, n + w < x.1 ∨ x.2 ≤ n := by
  simp only [rdR, List.forall_mem_cons]
  exact ⟨h1, h1', h2, h3, h4, hd, h5, h6, h7, fun _ h => absurd h List.not_mem_nil⟩

def rowK (r : Nat) : Nat :=
  if r = 14 then SG_D else if r = 1 then 1240000 else if 2 ≤ r ∧ r < 14 then 620000 else 32
def rowB (r : Nat) : Nat :=
  if r = 14 then D_CALLS else if r = 1 then 8192 else if 2 ≤ r ∧ r < 14 then 4096 else 0
def prepareM (seed : BitVec 128) (gd : GoodDigest) (r : Nat) (tops : List (Node × Node)) := do
  let seeds ← if r = 14 then ftsSeedsM seed gd.pos.nat else pure []
  let mg ← ftsMergeRowM gd.pos.nat gd.pos.U r tops
  pure (seeds,mg)

def RowRun (im : Image) : Prop :=
  ∀ {s : MachineState} {seed : BitVec 128} {gd : GoodDigest} {r src dst : Nat} {tops : List (Node × Node)},
    r < 15 → buffers r src dst → s.pc = 0x5328 → s.getReg .x1 = pc 51 →
    s.getReg .x20 = 0 → Args s gd r src dst → Survive.RodataAt s → Survive.DigMem s gd →
    SkSeedInMem s seed → (r = 14 ∨ tops.length = nOwners gd.pos.U (r+1) ∧ TopsAt s src tops) →
    SimRun im s (prepareM seed gd r tops) (rowK r) (fun u p c =>
      u.pc = pc 51 ∧ u.getReg .x20 = 0 ∧ OwEnv u p.1 gd r src dst tops p.2 ∧
      MemEqOutside [(0x1000,0x1060),(0xb0000,0xf0000),(0x40000,0x60000),stk s 144] s u ∧
      Cost c (rowK r) (rowB r))

def rdK (r : Nat) : Nat := nCap r * 11029 + 33 + rowK r

theorem bge_val {r : Nat} (hr : r < 15) {x : Word} (hx : x = BitVec.ofNat 64 r) :
    (if !(x + 18446744073709551615#64).slt 0#64 then FtsSignP.pc 4 else pc 85) = (if r = 0 then pc 85 else FtsSignP.pc 4) ∧
      (r ≠ 0 → x + 18446744073709551615#64 = BitVec.ofNat 64 (r - 1)) := by
  subst hx; revert r; decide

def buildRound (seed : BitVec 128) (gd : GoodDigest) (r : Nat) (tops : List (Node × Node)) := do
  let p ← prepareM seed gd r tops
  seqM (buildOwner p.1 gd r tops p.2) (nOwners gd.pos.U r) 0

theorem passBind {s : MachineState} {α β : Type} {p : OracleComp HashSpec α} {f : α → OracleComp HashSpec β}
    {m₁ m₂ m : Nat} {P : MachineState → α → ExecCost → Prop} {Q : MachineState → β → ExecCost → Prop}
    (h : SimRun im s p m₁ P)
    (hf : ∀ t a c, P t a c → SimRun im t (f a) m₂ (fun u b c' => Q u b (c.add c')))
    (hm : m₁ + m₂ ≤ m) : SimRun im s (p >>= f) m Q :=
  (h.bind fun t a c hp _ => hf t a c hp).conseq hm (by rintro _ _ _ ⟨_, _, _, _, _, _, h, _, rfl⟩ _; exact h)

attribute [local irreducible] seqM ftsMergeRowM

theorem oneRound (hc : At im) (hO : OwnerRun im) (hP : RowRun im) {s : MachineState} {seed : BitVec 128} {gd : GoodDigest} {r src dst : Nat}
    {tops : List (Node × Node)} (h : RdEnv s seed gd r src dst tops) (hr : r < 15) (hbuf : Bufs src dst) :
    SimRun im s (buildRound seed gd r tops) (rdK r)
      (fun t os c => t.pc = (if r = 0 then pc 85 else FtsSignP.pc 4) ∧ (r ≠ 0 → t.getReg .x22 = BitVec.ofNat 64 (r - 1)) ∧
        t.getReg .x8 = BitVec.ofNat 64 (roundDst r dst) ∧ t.getReg .x9 = BitVec.ofNat 64 src ∧ t.getReg .x18 = BitVec.ofNat 64 (gd.owner r) ∧
        t.getReg .x21 = BitVec.ofNat 64 (nOwners gd.pos.U r) ∧ t.getReg .x2 = s.getReg .x2 ∧
        MemEqOutside (rdR (eEnd r) (eEnd (r + 1)) (gSlot r) (s.getReg .x2).toNat) s t ∧ os.length = nOwners gd.pos.U r ∧
        (∀ j < nOwners gd.pos.U r, OwnOut t gd r (roundDst r dst) j (os.getD j ([], 0, []))) ∧ (r = 0 → OwnerDigs t gd 0 (gd.owner 0)) ∧ Cost c (rdK r) (nCap r * ownB r + rowB r)) := by
  obtain ⟨hn, hn0⟩ := nOwners_cap gd.pos r
  obtain ⟨v,k,hk,sv,pv,ra,z,args,mv⟩ := roundPre hc h.pc hr h.dig h.sp h.h8 h.h9 h.h22
  have eq : ∀ a, v.getMem a = s.getMem a := congrFun mv
  have hb : buffers r src (roundDst r dst) := by
    have hs : src = 0xa0000 ∨ src = 0xa8000 := by unfold Bufs at hbuf; omega
    unfold buffers roundDst; split_ifs <;> simp [hs]; exact hbuf
  have hdst : 0xa0000 ≤ roundDst r dst ∧ roundDst r dst + 0x8000 ≤ 0xf0000 := by
    unfold Bufs at hbuf; unfold roundDst; split <;> omega
  have vtp : r = 14 ∨ tops.length = nOwners gd.pos.U (r+1) ∧ TopsAt v src tops := by
    refine h.tp.imp id fun ⟨a,b⟩ => ⟨a,tops_frame (frame_of_eq eq) (by unfold Bufs at hbuf; omega) ?_ (by simp) b⟩
    rw [a]; exact (nOwners_cap gd.pos (r+1)).1.trans (by unfold nCap; split <;> decide)
  have pass := hP hr hb pv ra z args (fun j hj => (eq _).trans (h.ro j hj))
    (dig_frame (frame_of_eq eq) (by simp) h.dig) (seed_frame (frame_of_eq eq) (by simp) h.sd) vtp
  unfold buildRound
  refine passBind (SimRun.steps_then sv pass) (m₂ := nOwners gd.pos.U r * 11029 + 5) ?_ (by unfold rdK; omega)
  rintro u ⟨seeds,mg⟩ c ⟨c0,⟨pu,u20,hu,mpu,cc⟩,_,rfl⟩
  have u2 := hu.args.sp.trans h.sp.symm
  have mu : MemEqOutside [(0x1000,0x1060),(0xb0000,0xf0000),(0x40000,0x60000),stk s 144] s u := by
    simp only [stk,args.sp,h.sp] at mpu ⊢
    exact fun a ha => (mpu a ha).trans (eq a)
  obtain ⟨m, hm⟩ : ∃ m, nOwners gd.pos.U r = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hn0).symm⟩
  have h1 := ownLoop hc hO hr hb m 0 u (by omega) hu pu u20
  rw [← hm,Nat.zero_add] at h1
  have hB := Nat.mul_le_mul_right (ownB r) hn
  refine SimRun.then_steps_var (M := 5) h1 ?_
  rintro t os c ⟨pt,rt,mt,hl,ho,fd,hcost⟩ _
  rw [u2] at mt
  have t22 := (rt _ (by decide)).trans hu.args.h22
  refine ⟨5,5,_,le_rfl,symRun_sound swapRound (hc.sub 80 5 (by decide)) t pt trivial,?_,
    fun h0 => ?_,(rt .x9 (by decide)).trans hu.args.h9,(rt .x8 (by decide)).trans hu.args.h8,
    (rt .x18 (by decide)).trans hu.args.h18,(rt .x21 (by decide)).trans hu.args.h21,
    (rt .x2 (by decide)).trans u2,?_,hl,fun j hj => by have := ho j hj; rw [Nat.zero_add] at this; exact this,fd,?_⟩
  · simp only [Result.toState_pc, swapRound.res, E.eval, CmpOp.eval, BinOp.eval]
    exact (bge_val hr t22).1
  · exact (bge_val hr t22).2 h0
  · refine fun a ha => (frame_sub mt (fun n hn => ?_) a ha).trans (frame_sub mu (fun n hn => ?_) a ha)
    · simp only [rdR, List.forall_mem_cons] at hn
      obtain ⟨q1, q1', q2, q3, q4, qd, q5, q6, q7, _⟩ := hn
      rw [eEnd_eq r hr, eEnd_succ r hr, eEnd_eq r hr, ← Nat.add_assoc] at q6
      have w1 := wL_le (decide (0 ≤ gd.owner r)) r
      have w2 := wG_le (decide (0 ≤ gd.owner r)) r
      refine owR_out (w := 0) q1 q1' q2 q3 ?_ q5 ?_ ?_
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
      simp [stk]; omega
  · exact cost_mono (cost_add (cost_add (cost_steps (K := 28) hk) cc)
      (cost_add hcost (cost_steps (K := 5) le_rfl))) (by unfold rdK; omega) (by omega)

def rK : Nat → Nat
  | 0 => 0
  | r + 1 => rdK r + rK r
def rB : Nat → Nat
  | 0 => 0
  | r + 1 => nCap r * ownB r + rowB r + rB r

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

theorem getD_app_l {l r : List Node} {i : Nat} (h : i < l.length) : (l ++ r).getD i 0 = l.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem getD_app_r {l r : List Node} {i : Nat} (h : l.length ≤ i) : (l ++ r).getD i 0 = r.getD (i - l.length) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right h]

def RdOut (s t : MachineState) (gd : GoodDigest) (fb n : Nat) (o : List (Node × Node) × Node × List Node) : Prop :=
  t.pc = pc 85 ∧ t.getReg .x8 = BitVec.ofNat 64 fb ∧ TopsAt t fb o.1 ∧ o.1.length = 8 * gd.pos.U ∧
  t.getReg .x18 = BitVec.ofNat 64 (gd.owner 0) ∧ t.getReg .x21 = BitVec.ofNat 64 gd.pos.U ∧ t.getReg .x2 = s.getReg .x2 ∧
  MemEqOutside (rdR 0 (eEnd n) (gSlot (n - 1)) (s.getReg .x2).toNat) s t ∧ (n = 15 → NodeAt t (BitVec.ofNat 64 (slotA 0)) o.2.1) ∧
  OwnerDigs t gd 0 (gd.owner 0) ∧ o.2.2.length = eEnd n - 3 ∧ ∀ i < eEnd n - 3, NodeAt t (BitVec.ofNat 64 (slotA (4 + i))) (o.2.2.getD i 0)

theorem allRounds (hc : At im) (hO : OwnerRun im) (hP : RowRun im) {seed : BitVec 128} {gd : GoodDigest} :
    ∀ (r : Nat), r < 15 → ∀ (s : MachineState) (src dst : Nat) (tops : List (Node × Node)), RdEnv s seed gd r src dst tops → Bufs src dst →
    SimRun im s (ftsRoundsM seed gd (r + 1) tops) (rK (r + 1)) (fun t o c => RdOut s t gd 0xc0000 (r + 1) o ∧ Cost c (rK (r + 1)) (rB (r + 1))) := by
  intro r
  induction r with
  | zero =>
    intro hr s src dst tops h hbuf
    have h1 := (oneRound hc hO hP h hr hbuf).map (fun os => ((os.flatMap Prod.fst, (0 : Node), [] ++ (os.getD (gd.owner 0) ([], 0, [])).2.2) :
      List (Node × Node) × Node × List Node))
    have e : ftsRoundsM seed gd (0 + 1) tops = (fun os => ((os.flatMap Prod.fst, (0 : Node), [] ++ (os.getD (gd.owner 0) ([], 0, [])).2.2) :
        List (Node × Node) × Node × List Node)) <$> buildRound seed gd 0 tops := by
      simp only [ftsRoundsM, map_eq_bind_pure_comp,buildRound,prepareM,if_neg (by decide : ¬ (0:Nat) = 14),bind_assoc,pure_bind]; rfl
    rw [e]
    refine h1.conseq (by simp only [rK]; omega) ?_
    rintro t o c ⟨os, ⟨p1, _, a8, _, a18, a21, r1, m1, l1, o1, fd, c1⟩, rfl⟩ _
    obtain ⟨_, _, g3, g4⟩ := o1 _ (owner_lt gd hr)
    have g3 := (g3 rfl).2
    obtain ⟨len,ts⟩ := tops_flat (s := t) (dst := 0xc0000) (r := 0) os fun i hi => by
      rw [l1] at hi
      exact ⟨(o1 i hi).1,(o1 i hi).2.1⟩
    rw [l1] at len
    exact ⟨⟨p1,a8,ts,len,a18,a21,r1,m1,fun c => absurd c (by decide),fd rfl,g4,g3⟩,
      cost_mono c1 (by simp only [rK]; omega) (by simp only [rB]; omega)⟩
  | succ r ih =>
    intro hr s src dst tops h hbuf
    have h1 := oneRound hc hO hP h hr hbuf
    let fin := fun (os : List OwnerOut) (x : List (Node × Node) × Node × List Node) =>
      ((x.1, if r + 1 = 14 then (os.getD (gd.owner (r + 1)) ([], 0, [])).2.1 else x.2.1, x.2.2 ++ (os.getD (gd.owner (r + 1)) ([], 0, [])).2.2) :
        List (Node × Node) × Node × List Node)
    have e : ftsRoundsM seed gd (r + 1 + 1) tops = buildRound seed gd (r+1) tops >>= fun os => fin os <$> ftsRoundsM seed gd (r + 1) (os.flatMap Prod.fst) := by
      rw [ftsRoundsM,buildRound,prepareM]
      by_cases he : r+1 = 14
      · simp only [fin,Function.comp_def,if_pos he,bind_assoc,pure_bind,map_eq_bind_pure_comp]; rfl
      · simp only [fin,Function.comp_def,if_neg he,bind_assoc,pure_bind,map_eq_bind_pure_comp]; rfl
    rw [e]
    have e2 : (s.getReg .x2).toNat = 0xfa0000 := by rw [h.sp]; rfl
    have hb1 := eEnd_le (r + 1 + 1) (by omega)
    have hb2 := eEnd_succ (r + 1) hr
    have low : 3 ≤ eEnd (r+1) := by
      rw [eEnd]
      have : 3 ≤ roundL r := by unfold roundL; split_ifs <;> omega
      omega
    have hg := gSlot_le (r + 1)
    have h2 := h1.bind (ideal₂ := fun os => fin os <$> ftsRoundsM seed gd (r + 1) (os.flatMap Prod.fst)) (m₂ := rK (r + 1)) (fun t os c ht _ => by
      obtain ⟨p1, a22, a8, a9, _, _, r1, m1, l1, o1, _, _⟩ := ht
      have g2 := r1
      have far : ∀ n w, n + w < 0x1000 ∨ 0x1060 ≤ n → n + w < 0x1240 ∨ 0x1260 ≤ n → n + w < 0x2000 ∨ 0xf0000 ≤ n → n + w < (s.getReg .x2).toNat - 144 ∨ (s.getReg .x2).toNat ≤ n →
          ∀ x ∈ rdR (eEnd (r + 1)) (eEnd (r + 1 + 1)) (gSlot (r + 1)) (s.getReg .x2).toNat, n + w < x.1 ∨ x.2 ≤ n := fun n w a b c d => by
        refine rdR_out a b ?_ ?_ ?_ ?_ d ?_ ?_ <;> (try unfold slotA) <;> omega
      obtain ⟨len,ts⟩ := tops_flat (s := t) (dst := dst) (r := r+1) os fun i hi => by
        rw [l1] at hi
        exact ⟨(o1 i hi).1,(o1 i hi).2.1⟩
      rw [l1,ownerPairs,if_neg (by omega),one_mul] at len
      refine (ih (by omega) t dst src (os.flatMap Prod.fst) ⟨p1, ?_, ?_, ?_, Or.inr ⟨len,ts⟩, ?_, a8, a9, a22 (by omega)⟩ hbuf.swap).map (fin os)
      · exact ro_frame m1 (fun n hn => far n 0 (by unfold Survive.RO_FOLD_ODD at hn; omega) (by unfold Survive.RO_FOLD_ODD at hn; omega) (by unfold Survive.RO_FOLD_ODD at hn; omega) (by unfold Survive.RO_FOLD_ODD at hn; omega)) h.ro
      · exact dig_frame m1 (fun n a b c => far n 0 (by omega) (by omega) (by omega) (by omega)) h.dig
      · exact seed_frame m1 (far 0x10 8 (by omega) (by omega) (by omega) (by omega)) h.sd
      · exact g2.trans h.sp)
    refine h2.conseq (by simp only [rK]; omega) ?_
    rintro v o c ⟨t, os, c1, c2, ⟨_, _, _, _, _, _, r1, m1, l1, o1, _, k1⟩, _, ⟨x, ⟨⟨p2, b8, b2, l2, a18, a21, r2, m2, _, fd, n2, d2⟩, k2⟩, rfl⟩, _, rfl⟩ _
    rw [r1] at m2
    have hg0 : gSlot (r + 1 - 1) = 0 := if_neg (by omega)
    rw [hg0] at m2
    obtain ⟨_, _, g3, g4⟩ := o1 _ (owner_lt gd hr)
    obtain ⟨g3, g5⟩ := g3 rfl
    have slot : ∀ j < 47, j = 0 ∨ 1 + eEnd (r + 1) ≤ j → ∀ x ∈ rdR 0 (eEnd (r + 1)) 0 (s.getReg .x2).toNat, slotA j + 16 < x.1 ∨ x.2 ≤ slotA j := fun j hj hj' => by
      refine rdR_out ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> unfold slotA <;> omega
    simp only [edgeCount,edgeStart,if_neg (show r+1 ≠ 0 by omega),Nat.sub_zero] at g4 g5
    refine ⟨⟨p2, b8, b2, l2, a18, a21, r2.trans r1, ?_, fun c => ?_, fd, ?_, fun i hi => ?_⟩,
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
      by_cases c : i < eEnd (r + 1) - 3
      · rw [getD_app_l (by rw [n2]; exact c)]; exact d2 i c
      · rw [getD_app_r (by rw [n2]; omega), n2]
        have := g5 (i - (eEnd (r + 1) - 3)) (by omega)
        rw [← eEnd_eq (r + 1) hr, show 1 + eEnd (r + 1) + (i - (eEnd (r + 1) - 3)) = 4 + i by omega] at this
        exact node_frame m2 (by unfold slotA; omega) (slot (4 + i) (by omega) (Or.inr (by omega))) this

structure Ready (s t : MachineState) (gd : GoodDigest) (o : OwnerOut) : Prop where
  pos : t.pc = 0x4ac4
  stack : t.getReg .x2 = 0xfa0000
  base : t.getReg .x8 = 0xc0000
  owner : t.getReg .x18 = W (gd.owner 0)
  count : t.getReg .x21 = W gd.pos.U
  frame : MemEqOutside (rdR 0 46 1 0xfa0000) s t
  tops : TopsAt t 0xc0000 o.1
  length : o.1.length = 8 * gd.pos.U
  guard : NodeAt t (W (slotA 0)) o.2.1
  digits : OwnerDigs t gd 0 (gd.owner 0)
  size : o.2.2.length = 43
  edges : ∀ i < 43, NodeAt t (W (slotA (4+i))) (o.2.2.getD i 0)

theorem charges : 4 + rK 15 + 1 = 96771332 ∧ rB 15 = 858175 ∧
    96771332 + ORACLE_QUERY_RISCV_CYCLES * 858175 = 208334082 := by decide

theorem rounds_run (hc : At im) (hO : OwnerRun im) (hP : RowRun im)
    {s : MachineState} {seed : BitVec 128} {gd : GoodDigest} (hp : s.pc = 0x51d0)
    (ro : Survive.RodataAt s) (dig : Survive.DigMem s gd) (sd : SkSeedInMem s seed) :
    SimRun im s (ftsRoundsM seed gd ROUNDS []) 96771332 fun t o c =>
      Ready s t gd o ∧ c.blocks ≤ 858175 ∧ c.cycles ≤ 208334082 := by
  obtain ⟨v,start,pv,sp,a,b,rr,m⟩ := start_run hc hp
  have eq : ∀ j, v.getMem j = s.getMem j := congrFun m
  have pass := allRounds hc hO hP (seed := seed) (gd := gd) 14 (by decide)
    v 0xa0000 0xa8000 [] ⟨pv,fun i hi => (eq _).trans (ro i hi),
      dig_frame (frame_of_eq eq) (by simp) dig, seed_frame (frame_of_eq eq) (by simp) sd,
      Or.inl rfl,sp,a,b,rr⟩ (Or.inl ⟨rfl,rfl⟩)
  rw [← charges.1]
  refine SimRun.then_steps_var (M := 1) (SimRun.steps_then start pass) ?_
  rintro t o c ⟨k,⟨⟨pt,base,tops,len,ow,cnt,st,fr,g,d,sz,ed⟩,cy,bl⟩,_,rfl⟩ _
  rw [sp] at fr st
  rw [charges.2.1] at bl
  refine ⟨1,1,_,le_rfl,symRun_sound search (hc.sub 85 1 (by decide)) t pt trivial,
    ⟨rfl,st,base,ow,cnt,fun i hi => (fr i hi).trans (eq i),tops,len,g rfl,d,sz,ed⟩,?_,?_⟩
  · simp only [ExecCost.add,Nat.zero_add,Nat.add_zero]; exact bl
  · simp only [ExecCost.add]
    have := charges.1
    change k.cycles ≤ 130 * k.blocks + rK 15 at cy
    omega

end ShrincsGolfCandidate.S2769.Machine.FtsSignP
