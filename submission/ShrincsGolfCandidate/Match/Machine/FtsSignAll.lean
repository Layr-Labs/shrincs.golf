import ShrincsGolfCandidate.Match.Machine.FtsSignOwn
namespace ShrincsGolfCandidate.S2769.Machine.Mid.Sign
open PairedVerify (Item signRounds)
open FtsSignP (getMem_frame node_frame frame_of_eq frame_sub cost_add cost_steps cost_mono
    gSlot eEnd eEnd_eq eEnd_le eEnd_succ uLog_mem nCap nOwners_cap)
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
structure RdEnv (s : MachineState) (seed : BitVec 128) (gd : Item) (r src dst : Nat) (tops : List (Node × Node)) : Prop where
  pc : s.pc = Mid.Sign.pc 4
  ro : BookMem s
  dig : DigMem s gd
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
  if r = 14 then SG_D else if r = 1 then 7500000 else if 2 ≤ r ∧ r < 14 then 3800000 else 17
def rowB (r : Nat) : Nat :=
  if r = 14 then D_CALLS else if r = 1 then 8192 else if 2 ≤ r ∧ r < 14 then 4096 else 0
def prepareM (seed : BitVec 128) (gd : Item) (r : Nat) (tops : List (Node × Node)) := do
  let seeds ← if r = 14 then ftsSeedsM seed gd.pos.nat else pure []
  let mg ← ftsMergeRowM gd.pos.nat gd.pos.U r tops
  pure (seeds,mg)
def RowRun (im : Image) : Prop :=
  ∀ {s : MachineState} {seed : BitVec 128} {gd : Item} {r src dst : Nat} {tops : List (Node × Node)},
    1 ≤ r → r < 15 → buffers r src dst → s.pc = (if r = 14 then 0x41e8 else 0x4bd8) →
    (r = 14 → s.getReg .x5 = 0#64) → s.getReg .x7 = 0x1000#64 →
    s.getReg .x20 = 0 → Args s gd r src dst → BookMem s → DigMem s gd →
    SkSeedInMem s seed → (r = 14 ∨ tops.length = nOwners gd.pos.U (r+1) ∧ TopsAt s src tops) →
    SimRun im s (prepareM seed gd r tops) (rowK r) (fun u p c =>
      u.pc = pc 47 ∧ u.getReg .x20 = 0 ∧ OwEnv u p.1 gd r src dst tops p.2 ∧
      MemEqOutside [(0x1000,0x1060),(0xb0000,0xf0000),(0x40000,0x60000),stk s 144] s u ∧
      Cost c (rowK r) (rowB r))
def rdK (r : Nat) : Nat := nCap r * (ownK r + 42) + 35 + rowK r
theorem bge_val {r : Nat} (hr : r < 15) {x : Word} (hx : x = BitVec.ofNat 64 r) :
    (if !(x + 18446744073709551615#64).slt 0#64 then Mid.Sign.pc 4 else pc 78) = (if r = 0 then pc 78 else Mid.Sign.pc 4) ∧
      (r ≠ 0 → x + 18446744073709551615#64 = BitVec.ofNat 64 (r - 1)) := by
  subst hx; revert r; decide
def buildRound (seed : BitVec 128) (gd : Item) (r : Nat) (tops : List (Node × Node)) := do
  let p ← prepareM seed gd r tops
  seqM (buildOwner p.1 gd r tops p.2) (nOwners gd.pos.U r) 0
theorem passBind {s : MachineState} {α β : Type} {p : OracleComp HashSpec α} {f : α → OracleComp HashSpec β}
    {m₁ m₂ m : Nat} {P : MachineState → α → ExecCost → Prop} {Q : MachineState → β → ExecCost → Prop}
    (h : SimRun im s p m₁ P)
    (hf : ∀ t a c, P t a c → SimRun im t (f a) m₂ (fun u b c' => Q u b (c.add c')))
    (hm : m₁ + m₂ ≤ m) : SimRun im s (p >>= f) m Q :=
  (h.bind fun t a c hp _ => hf t a c hp).conseq hm (by rintro _ _ _ ⟨_, _, _, _, _, _, h, _, rfl⟩ _; exact h)
attribute [local irreducible] seqM ftsMergeRowM
theorem oneRound (hc : At im) (hO : OwnerRun im) (hP : RowRun im) {s : MachineState} {seed : BitVec 128} {gd : Item} {r src dst : Nat}
    {tops : List (Node × Node)} (h : RdEnv s seed gd r src dst tops) (hr : r < 15) (hbuf : Bufs src dst) :
    SimRun im s (buildRound seed gd r tops) (rdK r)
      (fun t os c => t.pc = (if r = 0 then pc 78 else Mid.Sign.pc 4) ∧ (r ≠ 0 → t.getReg .x22 = BitVec.ofNat 64 (r - 1)) ∧
        t.getReg .x8 = BitVec.ofNat 64 (roundDst r dst) ∧ t.getReg .x9 = BitVec.ofNat 64 src ∧ t.getReg .x18 = BitVec.ofNat 64 (gd.owner r) ∧
        t.getReg .x21 = BitVec.ofNat 64 (nOwners gd.pos.U r) ∧ t.getReg .x2 = s.getReg .x2 ∧
        MemEqOutside (rdR (eEnd r) (eEnd (r + 1)) (gSlot r) (s.getReg .x2).toNat) s t ∧ os.length = nOwners gd.pos.U r ∧
        (∀ j < nOwners gd.pos.U r, OwnOut t gd r (roundDst r dst) j (os.getD j ([], 0, []))) ∧ (r = 0 → OwnerDigs t gd 0 (gd.owner 0)) ∧ Cost c (rdK r) (nCap r * ownB r + rowB r)) := by
  obtain ⟨hn, hn0⟩ := nOwners_cap gd.pos r
  obtain ⟨v,k,hk,sv,pv,h5,v7,z,args,mv⟩ := roundPre hc h.pc hr h.dig h.sp h.h8 h.h9 h.h22
  have eq : ∀ a, v.getMem a = s.getMem a := congrFun mv
  have hb : buffers r src (roundDst r dst) := by
    have hs : src = 0xa0000 ∨ src = 0xa8000 := by unfold Bufs at hbuf; omega
    unfold buffers roundDst; split_ifs <;> simp [hs]; exact hbuf
  have hdst : 0xa0000 ≤ roundDst r dst ∧ roundDst r dst + 0x8000 ≤ 0xf0000 := by
    unfold Bufs at hbuf; unfold roundDst; split <;> omega
  have vtp : r = 14 ∨ tops.length = nOwners gd.pos.U (r+1) ∧ TopsAt v src tops := by
    refine h.tp.imp id fun ⟨a,b⟩ => ⟨a,tops_frame (frame_of_eq eq) (by unfold Bufs at hbuf; omega) ?_ (by simp) b⟩
    rw [a]; exact (nOwners_cap gd.pos (r+1)).1.trans (by unfold nCap; split <;> decide)
  have vro : BookMem v := ⟨fun j hj => (eq _).trans (h.ro.edge j hj),fun j hj => (eq _).trans (h.ro.mid j hj)⟩
  have vdig : DigMem v gd := dig_frame (frame_of_eq eq) (by simp) h.dig
  have pass : SimRun im v (prepareM seed gd r tops) (rowK r) (fun u p c =>
      u.pc = pc 47 ∧ u.getReg .x20 = 0 ∧ OwEnv u p.1 gd r src (roundDst r dst) tops p.2 ∧
      MemEqOutside [(0x1000,0x1060),(0xb0000,0xf0000),(0x40000,0x60000),stk v 144] v u ∧
      Cost c (rowK r) (rowB r)) := by
    by_cases hr0 : r = 0
    · subst hr0
      rw [if_pos rfl] at pv
      simp only [prepareM, if_neg (by decide : ¬ (0 : Nat) = 14), pure_bind, ftsMergeRowM,
        show smGroups gd.pos.U 0 = 0 from rfl, seqM]
      refine (SimRun.of_steps_val (([], []) : List Node × List (List Node)) (Steps.refl v)).conseq
        (by unfold rowK; decide) ?_
      rintro u p c ⟨rfl, rfl, rfl⟩ _
      exact ⟨pv, z, ⟨rfl, fun h => by omega, vro, vdig, fun h => by omega, args, vtp⟩,
        fun _ _ => rfl, by unfold rowK rowB Cost; decide⟩
    · rw [if_neg hr0] at pv
      exact hP (by omega) hr hb pv h5 v7 z args vro vdig (seed_frame (frame_of_eq eq) (by simp) h.sd) vtp
  unfold buildRound
  refine passBind (SimRun.steps_then sv pass) (m₂ := nOwners gd.pos.U r * (ownK r + 42) + 6) ?_ (by have := Nat.mul_le_mul_right (ownK r + 42) hn; unfold rdK; omega)
  rintro u ⟨seeds,mg⟩ c ⟨c0,⟨pu,u20,hu,mpu,cc⟩,_,rfl⟩
  have u2 := hu.args.sp.trans h.sp.symm
  have mu : MemEqOutside [(0x1000,0x1060),(0xb0000,0xf0000),(0x40000,0x60000),stk s 144] s u := by
    simp only [stk,args.sp,h.sp] at mpu ⊢
    exact fun a ha => (mpu a ha).trans (eq a)
  obtain ⟨m, hm⟩ : ∃ m, nOwners gd.pos.U r = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hn0).symm⟩
  have h1 := ownLoop hc hO hr hb m 0 u (by omega) hu pu u20
  rw [← hm,Nat.zero_add] at h1
  have hB := Nat.mul_le_mul_right (ownB r) hn
  refine SimRun.then_steps_var (M := 6) h1 ?_
  rintro t os c ⟨pt,rt,mt,hl,ho,fd,hcost⟩ _
  rw [u2] at mt
  have t22 := (rt _ (by decide)).trans hu.args.h22
  have sP := symRun_sound swapPre (hc.sub 73 2 (by decide)) t pt trivial
  obtain ⟨t1, ht1⟩ : ∃ u, u = swapPre.res.toState t := ⟨_, rfl⟩
  rw [← ht1] at sP
  have rP : RegsPreserved [.x5] t t1 := ht1 ▸ SymState.regsPreserved rfl t _
  have p1 : t1.pc = pc 74 := by rw [ht1]; simp only [Result.toState_pc, swapPre.res, E.eval]; rfl
  have sR := symRun_sound swapRound (hc.sub 74 4 (by decide)) t1 p1 trivial
  obtain ⟨t2, ht2⟩ : ∃ u, u = swapRound.res.toState t1 := ⟨_, rfl⟩
  rw [← ht2] at sR
  have rR : RegsPreserved [.x8, .x9, .x22] t1 t2 := ht2 ▸ SymState.regsPreserved rfl t1 _
  have hget1 : ∀ a, t1.getMem a = t.getMem a := fun a => by
    rw [ht1]; exact SymState.memEq_of_nil (st := swapPre.res.st) rfl t _ a
  have hget2 : ∀ a, t2.getMem a = t1.getMem a := fun a => by
    rw [ht2]; exact SymState.memEq_of_nil (st := swapRound.res.st) rfl t1 _ a
  have hget : ∀ a, t2.getMem a = t.getMem a := fun a => (hget2 a).trans (hget1 a)
  have t1_22 : t1.getReg .x22 = W r := (rP .x22 (by decide)).trans t22
  have t1_5 : t1.getReg .x5 = W src := by
    rw [ht1]; simp only [Result.toState_getReg, swapPre.res, RegFile.get, E.eval]
    exact (rt .x8 (by decide)).trans hu.args.h8
  have t1_9 : t1.getReg .x9 = W (roundDst r dst) := (rP .x9 (by decide)).trans ((rt .x9 (by decide)).trans hu.args.h9)
  have t2_8 : t2.getReg .x8 = W (roundDst r dst) := by
    rw [ht2]; simp only [Result.toState_getReg, swapRound.res, RegFile.get, E.eval]; exact t1_9
  have t2_9 : t2.getReg .x9 = W src := by
    rw [ht2]; simp only [Result.toState_getReg, swapRound.res, RegFile.get, E.eval]; exact t1_5
  refine ⟨6,6,t2,le_rfl,sP.trans sR,?_,
    fun h0 => ?_,t2_8,t2_9,
    (rR .x18 (by decide)).trans ((rP .x18 (by decide)).trans ((rt .x18 (by decide)).trans hu.args.h18)),
    (rR .x21 (by decide)).trans ((rP .x21 (by decide)).trans ((rt .x21 (by decide)).trans hu.args.h21)),
    (rR .x2 (by decide)).trans ((rP .x2 (by decide)).trans ((rt .x2 (by decide)).trans u2)),?_,hl,
    fun j hj => by
      have h := ho j hj; rw [Nat.zero_add] at h
      have nfr : ∀ {a x}, NodeAt t a x → NodeAt t2 a x := fun hn => by simp only [NodeAt, hget]; exact hn
      exact ⟨h.1, fun i hi => ⟨nfr (h.2.1 i hi).1, nfr (h.2.1 i hi).2⟩,
        fun hi => ⟨fun hr14 => nfr ((h.2.2.1 hi).1 hr14), fun d hd => nfr ((h.2.2.1 hi).2 d hd)⟩, h.2.2.2⟩,
    fun hr0 d hd => (hget _).trans (fd hr0 d hd),?_⟩
  · rw [ht2]; simp only [Result.toState_pc, swapRound.res, E.eval, CmpOp.eval, BinOp.eval]
    exact (bge_val hr t1_22).1
  · rw [ht2]; simp only [Result.toState_getReg, swapRound.res, RegFile.get, E.eval, BinOp.eval]
    exact (bge_val hr t1_22).2 h0
  · refine fun a ha => (hget a).trans ((frame_sub mt (fun n hn => ?_) a ha).trans (frame_sub mu (fun n hn => ?_) a ha))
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
  · exact cost_mono (cost_add (cost_add (cost_steps (K := 29) hk) cc)
      (cost_add hcost (cost_steps (K := 6) le_rfl))) (by have := Nat.mul_le_mul_right (ownK r + 42) hn; unfold rdK; omega) (by omega)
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
theorem rounds_bound :
    rB 15 ≤ BG_BASE ∧ rK 15 + 1000000 ≤ 90000000 + SG_D := by
  decide +kernel
theorem getD_app_l {l r : List Node} {i : Nat} (h : i < l.length) : (l ++ r).getD i 0 = l.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem getD_app_r {l r : List Node} {i : Nat} (h : l.length ≤ i) : (l ++ r).getD i 0 = r.getD (i - l.length) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right h]
def RdOut (s t : MachineState) (gd : Item) (fb n : Nat) (o : List (Node × Node) × Node × List Node) : Prop :=
  t.pc = pc 78 ∧ t.getReg .x8 = BitVec.ofNat 64 fb ∧ TopsAt t fb o.1 ∧ o.1.length = 8 * gd.pos.U ∧
  t.getReg .x18 = BitVec.ofNat 64 (gd.owner 0) ∧ t.getReg .x21 = BitVec.ofNat 64 gd.pos.U ∧ t.getReg .x2 = s.getReg .x2 ∧
  MemEqOutside (rdR 0 (eEnd n) (gSlot (n - 1)) (s.getReg .x2).toNat) s t ∧ (n = 15 → NodeAt t (BitVec.ofNat 64 (slotA 0)) o.2.1) ∧
  OwnerDigs t gd 0 (gd.owner 0) ∧ o.2.2.length = eEnd n - 3 ∧ ∀ i < eEnd n - 3, NodeAt t (BitVec.ofNat 64 (slotA (4 + i))) (o.2.2.getD i 0)
theorem allRounds (hc : At im) (hO : OwnerRun im) (hP : RowRun im) {seed : BitVec 128} {gd : Item} :
    ∀ (r : Nat), r < 15 → ∀ (s : MachineState) (src dst : Nat) (tops : List (Node × Node)), RdEnv s seed gd r src dst tops → Bufs src dst →
    SimRun im s (signRounds seed gd (r + 1) tops) (rK (r + 1)) (fun t o c => RdOut s t gd 0xc0000 (r + 1) o ∧ Cost c (rK (r + 1)) (rB (r + 1))) := by
  intro r
  induction r with
  | zero =>
    intro hr s src dst tops h hbuf
    have h1 := (oneRound hc hO hP h hr hbuf).map (fun os => ((os.flatMap Prod.fst, (0 : Node), [] ++ (os.getD (gd.owner 0) ([], 0, [])).2.2) :
      List (Node × Node) × Node × List Node))
    have e : signRounds seed gd (0 + 1) tops = (fun os => ((os.flatMap Prod.fst, (0 : Node), [] ++ (os.getD (gd.owner 0) ([], 0, [])).2.2) :
        List (Node × Node) × Node × List Node)) <$> buildRound seed gd 0 tops := by
      simp only [signRounds, map_eq_bind_pure_comp,buildRound,prepareM,if_neg (by decide : ¬ (0:Nat) = 14),bind_assoc,pure_bind]; rfl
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
    have e : signRounds seed gd (r + 1 + 1) tops = buildRound seed gd (r+1) tops >>= fun os => fin os <$> signRounds seed gd (r + 1) (os.flatMap Prod.fst) := by
      rw [signRounds,buildRound,prepareM]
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
    have h2 := h1.bind (ideal₂ := fun os => fin os <$> signRounds seed gd (r + 1) (os.flatMap Prod.fst)) (m₂ := rK (r + 1)) (fun t os c ht _ => by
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
      · exact ro_frame m1 (fun n hn => far n 0 (by unfold bookBase at hn; omega) (by unfold bookBase at hn; omega) (by unfold bookBase at hn; omega) (by unfold bookBase at hn; omega)) h.ro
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
structure Ready (s t : MachineState) (gd : Item) (o : OwnerOut) : Prop where
  pos : t.pc = 0x37f8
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
theorem charges : 4 + rK 15 + 1 ≤ 96771332 ∧ rB 15 = 858175 ∧
    96771332 + ORACLE_QUERY_RISCV_CYCLES * 858175 = 208334082 := by decide
theorem rounds_run (hc : At im) (hO : OwnerRun im) (hP : RowRun im)
    {s : MachineState} {seed : BitVec 128} {gd : Item} (hp : s.pc = 0x462c)
    (ro : BookMem s) (dig : DigMem s gd) (sd : SkSeedInMem s seed) :
    SimRun im s (signRounds seed gd ROUNDS []) 96771332 fun t o c =>
      Ready s t gd o ∧ c.blocks ≤ 858175 ∧ c.cycles ≤ 208334082 := by
  obtain ⟨v,start,pv,sp,a,b,rr,m⟩ := start_run hc hp
  have eq : ∀ j, v.getMem j = s.getMem j := congrFun m
  have pass := allRounds hc hO hP (seed := seed) (gd := gd) 14 (by decide)
    v 0xa0000 0xa8000 [] ⟨pv,⟨fun i hi => (eq _).trans (ro.edge i hi),fun i hi => (eq _).trans (ro.mid i hi)⟩,
      dig_frame (frame_of_eq eq) (by simp) dig, seed_frame (frame_of_eq eq) (by simp) sd,
      Or.inl rfl,sp,a,b,rr⟩ (Or.inl ⟨rfl,rfl⟩)
  refine (SimRun.then_steps_var (M := 1) (SimRun.steps_then start pass) ?_).conseq charges.1 (fun _ _ _ h _ => h)
  rintro t o c ⟨k,⟨⟨pt,base,tops,len,ow,cnt,st,fr,g,d,sz,ed⟩,cy,bl⟩,_,rfl⟩ _
  rw [sp] at fr st
  rw [charges.2.1] at bl
  refine ⟨1,1,_,le_rfl,symRun_sound search (hc.sub 78 1 (by decide)) t pt trivial,
    ⟨rfl,st,base,ow,cnt,fun i hi => (fr i hi).trans (eq i),tops,len,g rfl,d,sz,ed⟩,?_,?_⟩
  · simp only [ExecCost.add,Nat.zero_add,Nat.add_zero]; exact bl
  · simp only [ExecCost.add]
    have := charges.1
    change k.cycles ≤ 130 * k.blocks + rK 15 at cy
    omega
end ShrincsGolfCandidate.S2769.Machine.Mid.Sign
