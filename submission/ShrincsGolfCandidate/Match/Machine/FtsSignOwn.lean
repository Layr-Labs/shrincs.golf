-- 2026-12-18, Kasimir. Paired rank dispatch and memory frames adapted from PR 1008, 95b69c39d6fd.
import ShrincsGolfCandidate.Match.Machine.FtsSignRound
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
set_option maxHeartbeats 1300000
mid_fts_block bO1 62 5
mid_fts_block bO2a 67 3
mid_fts_block bO3a 68 2
mid_fts_block bOCall 69 2
def ownK (r : Nat) : Nat := if r = 1 then 7187 else if r = 0 then 5087 else 3987
variable {im : Image}
theorem shift_nat (a k : Nat) : W a <<< k = W (a * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]
theorem dst_arith (r i dst : Nat) : BitVec.ofNat 64 dst + BitVec.ofNat 64 i <<< ((BitVec.ofNat 64 (ownerShift r)).toNat % 64) = BitVec.ofNat 64 (ownerBase dst r i) := by
  have hb : (ownerShift r) < 64 := by unfold ownerShift; split <;> decide
  rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hb,shift_nat,bv_ofNat_add]
  unfold ownerBase ownerShift ownerPairs
  split <;> congr 1 <;> omega
theorem owner_room_at {gd : Item} {i r dst : Nat} (hi : i ≤ nOwners gd.pos.U r) :
    ownerBase dst r i ≤ dst + 0x8000 := by
  have h := (nOwners_cap gd.pos r).1
  unfold ownerBase ownerPairs
  unfold nCap at h
  split_ifs at * <;> omega
theorem owner_mono (dst r : Nat) {i j : Nat} (h : i ≤ j) :
    ownerBase dst r i ≤ ownerBase dst r j :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _
theorem callOw (hc : At im) {s : MachineState} {seed : List Node} {gd : Item} {r src dst i : Nat} {tops : List (Node × Node)} {mg : List (List Node)}
    (h : OwEnv s seed gd r src dst tops mg) (hr : r < 15) (hpc : s.pc = pc 62) (h20 : s.getReg .x20 = BitVec.ofNat 64 i)
    (_hi : i < 512) : ∃ t k, k ≤ 10 ∧ Steps im s k k t ∧ t.pc = 0x4ac4 ∧ t.getReg .x1 = pc 71 ∧
      t.getReg .x10 = BitVec.ofNat 64 r ∧ t.getReg .x11 = BitVec.ofNat 64 i ∧ t.getReg .x12 = BitVec.ofNat 64 src ∧
      t.getReg .x13 = (if decide (i = gd.owner r) then BitVec.ofNat 64 (gd.ch.leaf r) else -1) ∧
      t.getReg .x14 = BitVec.ofNat 64 (ownerBase dst r i) ∧ t.getReg .x15 = s.getReg .x15 ∧
      RegsPreserved callerClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hw : gd.owner r < 512 := lt_of_lt_of_le (owner_lt gd hr) ((nOwners_cap gd.pos r).1.trans (by unfold nCap; split_ifs <;> decide))
  have s1 := symRun_sound bO1 (hc.sub 62 5 (by decide)) s hpc trivial
  have r1 : RegsPreserved [.x10,.x11,.x12,.x13] s (bO1.res.toState s) := SymState.regsPreserved rfl s _
  have p1 : (bO1.res.toState s).pc = if i = gd.owner r then pc 67 else pc 68 := by
    change (if s.getReg .x20 != s.getReg .x18 then pc 68 else pc 67) = _
    rw [h20, h.args.h18]
    by_cases c : i = gd.owner r
    · rw [if_pos c, c, if_neg (by simp)]
    · rw [if_neg c, if_pos]
      rw [bne_iff_ne]; intro e
      have := congrArg BitVec.toNat e
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact c this
  have a1 : (bO1.res.toState s).getReg .x10 = BitVec.ofNat 64 r ∧ (bO1.res.toState s).getReg .x11 = BitVec.ofNat 64 i ∧
    (bO1.res.toState s).getReg .x12 = BitVec.ofNat 64 src ∧ (bO1.res.toState s).getReg .x13 = -1 := ⟨h.args.h22, h20, h.args.h8, rfl⟩
  have m1 : ∀ a, (bO1.res.toState s).getMem a = s.getMem a := fun a => rfl
  generalize bO1.res.toState s = t at *
  obtain ⟨a10, a11, a12, a13⟩ := a1
  have hd := dst_arith r i dst
  have q9 := (r1 .x9 (by decide)).trans h.args.h9
  have q20 := (r1 .x20 (by decide)).trans h20
  have q23 := (r1 .x23 (by decide)).trans h.args.h23
  have q19 := (r1 .x19 (by decide)).trans h.args.h19
  unfold W at q9 q23
  by_cases c : i = gd.owner r
  · rw [if_pos c] at p1
    have s2a := symRun_sound bO2a (hc.sub 67 3 (by decide)) t p1 trivial
    let t2 := bO2a.res.toState t
    have r2a : RegsPreserved [.x13,.x14] t t2 := SymState.regsPreserved rfl t _
    have s2b := symRun_sound bOCall (hc.sub 69 2 (by decide)) t2 rfl trivial
    let t3 := bOCall.res.toState t2
    have r2b : RegsPreserved [.x1,.x14] t2 t3 := SymState.regsPreserved rfl t2 _
    have rt3 : RegsPreserved callerClob s t3 :=
      (r1.trans r2a (by decide) (by decide) : RegsPreserved callerClob s t2).trans r2b (fun _ h => h) (by decide)
    refine ⟨t3, 10, le_rfl, (s1.trans s2a).trans s2b, rfl, rfl,
      (r2b .x10 (by decide)).trans ((r2a .x10 (by decide)).trans a10),
      (r2b .x11 (by decide)).trans ((r2a .x11 (by decide)).trans a11),
      (r2b .x12 (by decide)).trans ((r2a .x12 (by decide)).trans a12),
      ?_, ?_, (r2b .x15 (by decide)).trans ((r2a .x15 (by decide)).trans (r1 .x15 (by decide))),
      rt3, m1⟩
    · rw [if_pos (decide_eq_true c), r2b .x13 (by decide)]; exact q19
    · change t2.getReg .x9 + t2.getReg .x14 = _; rw [r2a .x9 (by decide), ← hd, ← q9, ← q20, ← q23]; rfl
  · rw [if_neg c] at p1
    have s2a := symRun_sound bO3a (hc.sub 68 2 (by decide)) t p1 trivial
    let t2 := bO3a.res.toState t
    have r2a : RegsPreserved [.x14] t t2 := SymState.regsPreserved rfl t _
    have s2b := symRun_sound bOCall (hc.sub 69 2 (by decide)) t2 rfl trivial
    let t3 := bOCall.res.toState t2
    have r2b : RegsPreserved [.x1,.x14] t2 t3 := SymState.regsPreserved rfl t2 _
    have rt3 : RegsPreserved callerClob s t3 :=
      (r1.trans r2a (by decide) (by decide) : RegsPreserved callerClob s t2).trans r2b (fun _ h => h) (by decide)
    refine ⟨t3, 9, by decide, (s1.trans s2a).trans s2b, rfl, rfl,
      (r2b .x10 (by decide)).trans ((r2a .x10 (by decide)).trans a10),
      (r2b .x11 (by decide)).trans ((r2a .x11 (by decide)).trans a11),
      (r2b .x12 (by decide)).trans ((r2a .x12 (by decide)).trans a12),
      ?_, ?_, (r2b .x15 (by decide)).trans ((r2a .x15 (by decide)).trans (r1 .x15 (by decide))),
      rt3, m1⟩
    · rw [if_neg (by simpa using c), r2b .x13 (by decide), r2a .x13 (by decide)]; exact a13
    · change t2.getReg .x9 + t2.getReg .x14 = _; rw [r2a .x9 (by decide), ← hd, ← q9, ← q20, ← q23]; rfl
def OwnOut (t : MachineState) (gd : Item) (r dst i : Nat) (o : List (Node × Node) × Node × List Node) : Prop :=
  o.1.length = ownerPairs r ∧ TopsAt t (ownerBase dst r i) o.1 ∧
  (i = gd.owner r → (r = 14 → NodeAt t (BitVec.ofNat 64 (slotA 0)) o.2.1) ∧
    ∀ d < edgeCount r (roundL r), NodeAt t (BitVec.ofNat 64 (slotA (1 + edgeStart r + d))) (o.2.2.getD d 0)) ∧ o.2.2.length = edgeCount r (roundL r)
def buildOwner (seeds : List Node) (gd : Item) (r : Nat) (tops : List (Node × Node))
    (mg : List (List Node)) (i : Nat) :=
  ftsOwnerM gd.pos.U seeds gd.pos.nat r tops mg (gd.ch.leaf r) (ownerDigits gd r i) i
def OwnerRun (im : Image) : Prop :=
  ∀ {s : MachineState} {seed : List Node} {gd : Item} {r src dst i : Nat}
    {tops : List (Node × Node)} {mg : List (List Node)},
    OwEnv s seed gd r src dst tops mg → r < 15 → i < nOwners gd.pos.U r → buffers r src dst →
    s.pc = 0x4ac4 → s.getReg .x1 = pc 71 →
    s.getReg .x10 = W r → s.getReg .x11 = W i → s.getReg .x12 = W src →
    s.getReg .x13 = (if decide (i = gd.owner r) then W (gd.ch.leaf r) else -1) →
    s.getReg .x14 = W (ownerBase dst r i) → s.getReg .x15 = W (Survive.roundCap gd.pos.U i r) →
    OwnerDigs s gd r i →
    SimRun im s (buildOwner seed gd r tops mg i) (ownK r) (fun t o c =>
      t.pc = pc 71 ∧ RegsPreserved callerClob s t ∧
      MemEqOutside (owR (decide (i = gd.owner r)) r (ownerBase dst r i)
        (ownerBase dst r (i+1)) (s.getReg .x2).toNat) s t ∧
      OwnOut t gd r dst i o ∧ OwnerDigs t gd r i ∧ Cost c (ownK r) (ownB r))
theorem ownStep (hc : At im) (hO : OwnerRun im) {s : MachineState} {seed : List Node} {gd : Item} {r src dst i : Nat}
    {tops : List (Node × Node)} {mg : List (List Node)} (h : OwEnv s seed gd r src dst tops mg) (hr : r < 15)
    (hbuf : buffers r src dst) (hpc : s.pc = pc 47) (h20 : s.getReg .x20 = W i) (hi : i < nOwners gd.pos.U r) :
    SimRun im s (buildOwner seed gd r tops mg i) (ownK r + 42) (fun t o c =>
      t.pc = (if i + 1 < nOwners gd.pos.U r then pc 47 else pc 73) ∧ t.getReg .x20 = W (i+1) ∧
      RegsPreserved (.x20 :: callerClob) s t ∧ MemEqOutside (owR (decide (i = gd.owner r)) r (ownerBase dst r i) (ownerBase dst r (i+1)) (s.getReg .x2).toNat) s t ∧
      OwnOut t gd r dst i o ∧ (r = 0 → OwnerDigs t gd 0 (gd.owner 0)) ∧ Cost c (ownK r + 42) (ownB r)) := by
  have hn : nOwners gd.pos.U r ≤ 512 := (nOwners_cap gd.pos r).1.trans (by unfold nCap; split_ifs <;> decide)
  obtain ⟨v,n,bn,ld,pv,rv,mv,dg,cap⟩ := lookup hc hpc h.args h20 hi hr h.ro
  have lift : ∀ {t}, RegsPreserved callerClob s t → MemEqOutside [(0x1240,0x1260)] s t →
      OwEnv t seed gd r src dst tops mg := by
    intro t rg mm
    refine h.next (a := false) (lo := dst) (hi := dst) hr hbuf le_rfl (by omega)
      (rg.mono (by decide)) ?_
    intro z hz
    exact mm z fun b hb => hz b (by simp [owR,List.mem_singleton.1 hb])
  have v20 := (rv _ (by decide)).trans h20
  obtain ⟨u,k,hk,su,pu,u1,u10,u11,u12,u13,u14,u15,ru,mu⟩ :=
    callOw hc (lift rv mv) hr pv v20 (by omega)
  have rg := rv.trans ru (c := callerClob) (by decide) (by decide)
  have mm : MemEqOutside [(0x1240,0x1260)] s u := fun z hz => (mu z).trans (mv z hz)
  have h1 := hO (lift rg mm) hr hi hbuf pu u1 u10 u11 u12 u13 u14
    (u15.trans cap) (fun j hj => (mu _).trans (dg j hj))
  refine SimRun.conseq (m₁ := n+k+(ownK r)+2) (SimRun.then_steps_var (SimRun.steps_then (ld.trans su) h1) ?_)
    (by omega) (fun _ _ _ a _ => a)
  rintro t o c ⟨cost,⟨pt,rt,mt,out,digs,bill⟩,_,rfl⟩ _
  have keep := rg.trans rt (c := callerClob) (by decide) (by decide)
  have t20 := (keep _ (by decide)).trans h20
  have t21 := (keep _ (by decide)).trans h.args.h21
  rw [rg _ (by decide)] at mt
  refine ⟨2,2,_,le_rfl,symRun_sound returnOwner (hc.sub 71 2 (by decide)) t pt trivial,?_,?_,
    keep.trans (SymState.regsPreserved (clob := .x20 :: callerClob) rfl t _) (by decide) (by decide),?_,?_,?_,?_⟩
  · change (if (t.getReg .x20 + 1#64).ult (t.getReg .x21) then pc 47 else pc 73) = _
    rw [t20,t21,bv_ofNat_add i 1,Dig.bv_ult_nat (by omega) (by omega)]
    simp only [decide_eq_true_eq]
  · change t.getReg .x20 + 1#64 = _
    rw [t20,bv_ofNat_add i 1]
  · intro z hz
    exact (mt z hz).trans (mm z fun b hb => hz b (by simp [owR,List.mem_singleton.1 hb]))
  · exact ⟨out.1,out.2.1,fun e => ⟨(out.2.2.1 e).1,(out.2.2.1 e).2⟩,out.2.2.2⟩
  · intro eq
    subst r
    exact digs
  · exact cost_mono (cost_add (cost_add (cost_steps (K := 40) (by omega)) bill)
      (cost_steps (K := 2) le_rfl)) (by omega) (by omega)
theorem NodeAt.same {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) {a : Word} {nd : Node} (g : NodeAt s a nd) : NodeAt t a nd :=
  ⟨(h _).trans g.1, (h _).trans g.2.1, (h _).trans g.2.2⟩
theorem ownLoop (hc : At im) (hO : OwnerRun im) {seed : List Node} {gd : Item} {r src dst : Nat}
    {tops : List (Node × Node)} {mg : List (List Node)} (hr : r < 15) (hbuf : buffers r src dst) :
    ∀ (m i : Nat) (s : MachineState), i + (m + 1) = nOwners gd.pos.U r → OwEnv s seed gd r src dst tops mg → s.pc = pc 47 →
    s.getReg .x20 = BitVec.ofNat 64 i →
    SimRun im s (seqM (buildOwner seed gd r tops mg) (m + 1) i) ((m + 1) * ((ownK r + 42))) (fun t os c =>
      t.pc = pc 73 ∧ RegsPreserved (.x20 :: callerClob) s t ∧
      MemEqOutside (owR (decide (i ≤ gd.owner r)) r (ownerBase dst r i) (ownerBase dst r (i + (m + 1))) (s.getReg .x2).toNat) s t ∧ os.length = m + 1 ∧
      (∀ j < m + 1, OwnOut t gd r dst (i + j) (os.getD j ([], 0, []))) ∧ (r = 0 → OwnerDigs t gd 0 (gd.owner 0)) ∧ Cost c ((m + 1) * (ownK r + 42)) ((m + 1) * ownB r)) := by
  have hn : nOwners gd.pos.U r ≤ 512 := (nOwners_cap gd.pos r).1.trans (by unfold nCap; split_ifs <;> decide)
  intro m
  induction m with
  | zero =>
    intro i s hi h hpc h20
    have h1 := (ownStep hc hO h hr hbuf hpc h20 (by omega)).map (fun o => [o])
    have e : seqM (buildOwner seed gd r tops mg) (0 + 1) i =
        (fun o => [o]) <$> buildOwner seed gd r tops mg i := by
      simp only [seqM, pure_bind, map_eq_bind_pure_comp]; rfl
    rw [e]
    refine h1.conseq (by omega) ?_
    rintro t os c ⟨o, ⟨p1, _, r1, m1, o1, d1, c1⟩, rfl⟩ _
    rw [if_neg (by omega)] at p1
    have ho := owner_lt gd hr
    rw [show decide (i = gd.owner r) = decide (i ≤ gd.owner r) from decide_eq_decide.2 (by omega)] at m1
    refine ⟨p1, r1, m1, rfl, fun j hj => ?_, d1, cost_mono c1 (by omega) (by omega)⟩
    obtain rfl : j = 0 := by omega
    exact o1
  | succ m ih =>
    intro i s hi h hpc h20
    have h1 := ownStep hc hO h hr hbuf hpc h20 (by omega)
    have e : seqM (buildOwner seed gd r tops mg) (m + 1 + 1) i =
        buildOwner seed gd r tops mg i >>= fun o =>
          (fun os => o :: os) <$> seqM (buildOwner seed gd r tops mg) (m + 1) (i + 1) := by
      rw [seqM]; simp only [map_eq_bind_pure_comp]; rfl
    rw [e]
    have h2 := h1.bind (ideal₂ := fun o => (fun os => o :: os) <$> seqM (buildOwner seed gd r tops mg) (m + 1) (i + 1))
      (m₂ := (m + 1) * ((ownK r + 42))) (fun t o c ht _ => (ih (i + 1) t (by omega)
        (h.next hr hbuf (Nat.le_add_right _ _) (owner_room_at (gd := gd) (by omega)) ht.2.2.1 ht.2.2.2.1)
        (ht.1.trans (if_pos (by omega))) ht.2.1).map (fun os => o :: os))
    refine h2.conseq (by rw [Nat.succ_mul (m + 1)]; omega) ?_
    rintro v l c ⟨t, o, c1, c2, ⟨_, _, r1, m1, o1, _, k1⟩, _, ⟨os, ⟨p2, r2, m2, l2, o2, d2, k2⟩, rfl⟩, _, rfl⟩ _
    have g2 := r1 .x2 (by decide)
    have e2 : (s.getReg .x2).toNat = 0xfa0000 := by rw [h.args.sp]; rfl
    have hdst : dst = 0xa0000 ∨ dst = 0xa8000 ∨ dst = 0xc0000 := by
      unfold buffers at hbuf; split_ifs at hbuf <;> omega
    have dlo : dst ≤ ownerBase dst r (i+1) := Nat.le_add_right _ _
    rw [g2] at m2
    have hio : i + 1 + (m + 1) = i + (m + 1 + 1) := by omega
    refine ⟨p2, r1.trans r2 (fun _ h => h) (fun _ h => h), ?_, by rw [List.length_cons, l2], fun j hj => ?_,d2,
      cost_mono (cost_add k1 k2) (by rw [Nat.succ_mul (m + 1)]; omega) (by rw [Nat.succ_mul (m + 1)]; omega)⟩
    · have wide : ∀ (a : Bool) lo hi, (a = true → i ≤ gd.owner r) → ownerBase dst r i ≤ lo → hi ≤ ownerBase dst r (i + (m + 1 + 1)) → ∀ n : Nat,
          (∀ x ∈ owR (decide (i ≤ gd.owner r)) r (ownerBase dst r i) (ownerBase dst r (i + (m + 1 + 1))) (s.getReg .x2).toNat, n < x.1 ∨ x.2 ≤ n) →
          ∀ x ∈ owR a r lo hi (s.getReg .x2).toNat, n < x.1 ∨ x.2 ≤ n := fun a lo hi ha h1 h2 n hn => by
        simp only [owR, List.forall_mem_cons] at hn
        obtain ⟨q1, qd, q2, q3, q4, q5, q6, q7, _⟩ := hn
        refine owR_out (w := 0) q1 qd q2 q3 (by omega) q5 ?_ ?_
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
        have out : ∀ n, dst ≤ n → n + 16 < ownerBase dst r (i + 1) → ∀ x ∈ owR (decide (i + 1 ≤ gd.owner r)) r (ownerBase dst r (i + 1)) (ownerBase dst r (i + 1 + (m + 1)))
            (s.getReg .x2).toNat, n + 16 < x.1 ∨ x.2 ≤ n := fun n a b => by
          have := owner_room_at (gd := gd) (dst := dst) (r := r) (i := i+1) (by omega)
          exact owR_far hr (by omega) (by omega) (by omega) (Or.inl b) (by omega)
        rw [Nat.add_zero]
        refine ⟨q1,fun j hj => ?_,fun c => ?_,q4⟩
        · have hb := owner_room_at (gd := gd) (dst := dst) (r := r) (i := i+1) (by omega)
          have a : dst ≤ ownerBase dst r i := Nat.le_add_right _ _
          have b : ownerBase dst r (i+1) = ownerBase dst r i + 64 * ownerPairs r := by
            unfold ownerBase; rw [Nat.mul_succ,Nat.add_assoc]
          change j < o.1.length at hj
          have hj₀ := hj
          rw [q1] at hj
          refine ⟨node_frame m2 ?_ (out _ ?_ ?_) (q2 j hj₀).1,
            node_frame m2 ?_ (out _ ?_ ?_) (q2 j hj₀).2⟩ <;> omega
        have hcnt := edgeCount_eq r
        rw [decide_eq_false (by omega)] at m2
        have slot : ∀ j < 47, ∀ x ∈ owR false r (ownerBase dst r (i + 1)) (ownerBase dst r (i + 1 + (m + 1))) (s.getReg .x2).toNat,
            slotA j + 16 < x.1 ∨ x.2 ≤ slotA j := fun j hj =>
          owR_out (by unfold slotA; omega) (by unfold slotA; omega) (by unfold slotA; omega) (by unfold slotA; omega) (Or.inl (by unfold slotA; omega))
            (by unfold slotA; omega) (by simp only [wL, slotA, Bool.false_eq_true, if_false]; omega) (by simp only [wG, slotA, Bool.false_eq_true, if_false]; omega)
        exact ⟨fun c' => node_frame m2 (by decide) (slot 0 (by decide)) ((q3 c).1 c'),
          fun d hd => node_frame m2 (by unfold slotA; omega) (slot _ (by omega)) ((q3 c).2 d hd)⟩
      · have := o2 j (by omega)
        rw [show i + (j + 1) = i + 1 + j by omega]; exact this
end ShrincsGolfCandidate.S2769.Machine.Mid.Sign
