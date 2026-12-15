-- Modified 2026-12-15 (second follow-up entry): cost constants raised for the interpreted seed row loop.
-- Modified 2026-12-15 (third follow-up entry): offer bounds restated for the higher owner costs (interpreted chain loop).
import ShrincsGolfCandidate.Match.Machine.USearch
import ShrincsGolfCandidate.Match.Machine.FtsSignTop

/-! # `bgs_sign`: the whole routine

`bgsSign_spec`: `BgsSpec` from the specs of `ms_search` (`MsUFSpec`: the few-time top offers its pairs to layer 0) and `bgs_build_owner`.
 -/

namespace ShrincsGolfCandidate.S2769.Machine.FtsSignP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

theorem eEnd15 : eEnd 15 = 46 := by decide
/-- All that the routine writes. -/
abbrev outR (s : MachineState) (gd : GoodDigest) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1240, 0x1310), (0x1a40, 0x1a48), (slotA 0, slotA 47), (mnodeA 0, mnodeA gd.pos.uLog), (0x4500, 0x4540),
    (ADDR_UB, ADDR_UB + 0xb8), (0x5c200, 0x5c600), (0xa0000,0xf0000), (MS_STATE,0x620000), (0x640000,0x740000), stk s 272]
/-- What it returns. -/
abbrev outV (t : MachineState) (gd : GoodDigest) (r : Option (FtsOut × List Nat)) : Prop :=
  match r with
  | none => t.getReg .x16 = 0#64
  | some (f, d0) => t.getReg .x16 = 1#64 ∧ NodeRegs t .x10 .x11 .x12 f.top.1 ∧ NodeRegs t .x13 .x14 .x15 f.top.2 ∧ FtsInMem t gd f ∧ WDigs t d0 (htL 0) ∧
      InMerkle f.top.1 ∧ InMerkle f.top.2

/-! ### What the search of the top reads besides its table and heap -/

theorem up0_frame {rs : List (Nat × Nat)} {s t : MachineState} {m : Word} (h : Up0At s m) (hm : MemEqOutside rs s t) (h2 : (t.getReg .x2).toNat ≤ m.toNat)
    (hd : ∀ n, m.toNat ≤ n ∨ 0x28000 ≤ n ∧ n < 0x40000 → ∀ r ∈ rs, n < r.1 ∨ r.2 ≤ n) : Up0At t m := by
  have hM : MEMORY_BYTES < 2 ^ 64 := by decide
  have hi := h.hi
  refine ⟨fun i hi' => ?_, h.al, h2, h.hi, fun k hk x hx => ?_⟩
  · have e : (m + BitVec.ofNat 64 (8 * i)).toNat = m.toNat + 8 * i := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; exact Nat.mod_eq_of_lt (by omega)
    rw [← h.row i hi']
    exact hm _ (by rw [e]; exact hd _ (Or.inl (by omega)))
  · have hV : htV 0 = 440 := rfl
    have hA : dpA 0 = 0x28000 := rfl
    rw [← h.dp k hk x hx]
    rw [hA] at *
    exact getMem_frame hm (by omega) (hd _ (Or.inr ⟨by omega, by omega⟩))

theorem ubf_frame {rs : List (Nat × Nat)} {s t : MachineState} {tr lf cr : Nat} {m : Word} (h : UBFAt s tr lf cr m) (hm : MemEqOutside rs s t)
    (hd : ∀ n, 0x4900 ≤ n → n < 0x4998 → ∀ r ∈ rs, n < r.1 ∨ r.2 ≤ n) : UBFAt t tr lf cr m := by
  have hA : ADDR_UB = 0x4900 := rfl
  have q : ∀ k, k < 0x98 → t.getMem (ubA k) = s.getMem (ubA k) := fun k hk => getMem_frame hm (by omega) (hd _ (by omega) (by omega))
  exact ⟨(q 0 (by decide)).trans h.hdr, (q 8 (by decide)).trans h.tree, (q 48 (by decide)).trans h.z0, (q 56 (by decide)).trans h.z1,
    (q 96 (by decide)).trans h.carry, (q 104 (by decide)).trans h.row, (q 112 (by decide)).trans h.offers, (q 120 (by decide)).trans h.refused,
    (q 144 (by decide)).trans h.state⟩

theorem wdigs_frame {rs : List (Nat × Nat)} {s t : MachineState} {ds : List Nat} (h : WDigs s ds (htL 0)) (hm : MemEqOutside rs s t)
    (hd : ∀ n, 0x1260 ≤ n → n < 0x1310 → ∀ r ∈ rs, n < r.1 ∨ r.2 ≤ n) : WDigs t ds (htL 0) := fun c hc => by
  have hL : htL 0 ≤ 22 := by decide
  rw [← h c hc, show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl, bv_ofNat_add]
  exact getMem_frame hm (by omega) (hd _ (by omega) (by omega))

shrincs_block bI := symRun {} ((CODE_bgs_sign.drop 55).take 4) 0x2f8c#64 40
shrincs_block bH := symRun {} ((CODE_bgs_sign.drop 59).take 3) 0x2f9c#64 40
shrincs_block bS := symRun {} (CODE_SG_quarter.take 10) 0x4bf0#64 40
shrincs_block bT := symRun {} ((CODE_bgs_sign.drop 62).take 4) 0x2fa8#64 40
shrincs_block bU := symRun {} ((CODE_bgs_sign.drop 66).take 1) 0x2fb8#64 40
shrincs_block bV := symRun {} ((CODE_bgs_sign.drop 67).take 1) 0x2fbc#64 40
shrincs_block bW := symRun {} ((CODE_bgs_sign.drop 68).take 1) 0x2fc0#64 40
shrincs_block bY := symRun {} ((CODE_bgs_sign.drop 69).take 2) 0x2fc4#64 40

theorem table (t : MachineState) (pc : t.pc = 0x2fa8#64) {L : Nat} (h : L = 4 ∨ L = 5 ∨ L = 6)
    (tx : t.getReg .x24 = BitVec.ofNat 64 L) :
    ∃ w k, k ≤ 9 ∧ Steps signImage t k k w ∧ w.pc = SG_PC_ms_search ∧ w.getReg .x1 = 0x2fcc#64 ∧
      w.getReg .x10 = BitVec.ofNat 64 (RO_MS + 8 * msOffset L) ∧ w.getReg .x11 = t.getReg .x23 ∧
      RegsPreserved [.x1,.x6,.x10,.x11] t w ∧ ∀ a, w.getMem a = t.getMem a := by
  let C := [Reg.x1,.x6,.x10,.x11]
  have tr : ∀ {a b c}, RegsPreserved C a b → RegsPreserved C b c → RegsPreserved C a c :=
    fun r s => r.trans s (fun _ h => h) (fun _ h => h)
  have f : ∀ (u : MachineState) k, k ≤ 7 → Steps signImage t k k u → u.pc = 0x2fc4#64 →
      u.getReg .x10 = BitVec.ofNat 64 (RO_MS + 8 * msOffset L) →
      RegsPreserved C t u → (∀ a, u.getMem a = t.getMem a) →
      ∃ w k, k ≤ 9 ∧ Steps signImage t k k w ∧ w.pc = SG_PC_ms_search ∧ w.getReg .x1 = 0x2fcc#64 ∧
        w.getReg .x10 = BitVec.ofNat 64 (RO_MS + 8 * msOffset L) ∧ w.getReg .x11 = t.getReg .x23 ∧
        RegsPreserved C t w ∧ ∀ a, w.getMem a = t.getMem a := fun u k hk su pu x r m =>
    ⟨_,k+2,by omega,su.trans (symRun_sound bY (bsAt 69 2 (by decide)) u pu trivial),rfl,rfl,x,
      r .x23 (by decide),tr r (SymState.regsPreserved rfl _ _),m⟩
  have st := symRun_sound bT (bsAt 62 4 (by decide)) t pc trivial
  have rt : RegsPreserved C t (bT.res.toState t) := SymState.regsPreserved rfl _ _
  have pt : (bT.res.toState t).pc = if L = 4 then 0x2fc4#64 else 0x2fb8#64 := by
    simp only [Result.toState,SymState.toState,bT.res,E.eval,BinOp.eval,tx]
    rcases h with rfl | rfl | rfl <;> decide
  by_cases a : L = 4
  · subst L; exact f _ 4 (by decide) st pt rfl rt (fun _ => rfl)
  rw [if_neg a] at pt
  have su := symRun_sound bU (bsAt 66 1 (by decide)) _ pt trivial
  let v := bU.res.toState (bT.res.toState t)
  have ru : RegsPreserved C t v := tr rt (SymState.regsPreserved rfl _ _)
  have pu : v.pc = if L = 5 then 0x2fc0#64 else 0x2fbc#64 := by
    have tt : (bT.res.toState t).getReg .x6 = t.getReg .x24 + 0xfffffffffffffffb#64 := rfl
    have pu' : ∀ s : MachineState, (bU.res.toState s).pc = if CmpOp.eq.eval (s.getReg .x6) 0#64 then 0x2fc0#64 else 0x2fbc#64 := fun _ => rfl
    unfold v; rw [pu',tt,tx]
    rcases (show L = 5 ∨ L = 6 by omega) with rfl | rfl <;> decide
  by_cases b : L = 5
  · subst L
    exact f _ 6 (by decide) ((st.trans su).trans (symRun_sound bW (bsAt 68 1 (by decide)) v pu trivial))
      rfl rfl (tr ru (SymState.regsPreserved rfl _ _)) (fun _ => rfl)
  obtain rfl : L = 6 := by omega
  have sv := symRun_sound bV (bsAt 67 1 (by decide)) v pu trivial
  have sw := symRun_sound bW (bsAt 68 1 (by decide)) (bV.res.toState v) rfl trivial
  refine f _ 7 (by decide) (((st.trans su).trans sv).trans sw) rfl ?_
    (tr (tr ru (SymState.regsPreserved rfl _ _)) (SymState.regsPreserved rfl _ _)) (fun _ => rfl)
  change 0xfff1f0#64 + 0xfffffffffffff8c0#64 + 640#64 = _
  decide

theorem digits_zero (gd : GoodDigest) (d : Nat) (hd : d < 2) :
    (gd.ch.digits 0).getD d 0 ≤ CodeW.cap 0 d := by
  rw [CodeW.Choice.digits, dif_pos (by decide : 0 < 15)]
  have hk : (gd.ch.wd ⟨0, by decide⟩).val < (CodeW.words 0).length := by
    rw [CodeW.words_length 0 (by decide)]; exact (gd.ch.wd ⟨0, by decide⟩).isLt
  obtain ⟨hl, _, h⟩ := CodeW.words_spec 0 (by decide) (CodeW.digitsOf 0 (gd.ch.wd ⟨0,by decide⟩).val)
    (by rw [CodeW.digitsOf,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk]; exact List.getElem_mem hk)
  exact h d (by rw [hl]; exact lt_of_lt_of_le hd (by decide))

/-- Select the quarter, stage the first two digits and call the F table. -/
theorem runI (u : MachineState) (hpc : u.pc = 0x2f8c#64) (gd : GoodDigest)
    (h18 : u.getReg .x18 = BitVec.ofNat 64 (gd.owner 0))
    (h21 : u.getReg .x21 = BitVec.ofNat 64 gd.pos.U) (hL : u.getMem 0x1118#64 = BitVec.ofNat 64 gd.pos.uLog)
    (hp : u.getMem 0x10e0#64 = BitVec.ofNat 64 gd.pos.nat)
    (lf : u.getMem 0x1400#64 = BitVec.ofNat 64 (gd.ch.leaf 0)) (fd : FDigs u 0 (gd.ch.digits 0)) :
    ∃ w k, k ≤ 26 ∧ Steps signImage u k k w ∧ w.pc = SG_PC_ms_search ∧ w.getReg .x1 = 0x2fcc#64 ∧
      w.getReg .x10 = BitVec.ofNat 64 (RO_MS + 8 * msOffset gd.pos.uLog) ∧
      w.getReg .x11 = 0xb0000#64 ∧ w.getReg .x23 = 0xb0000#64 ∧
      w.getReg .x12 = BitVec.ofNat 64 gd.pos.nat ∧ w.getReg .x18 = BitVec.ofNat 64 (quarterIdx gd) ∧
      RegsPreserved (.x18 :: .x23 :: .x24 :: callerClob) u w ∧ MemEqOutside [(0x4998,0x49a8)] u w ∧
      ∀ d < 2, (gd.ch.digits 0).getD d 0 ≤ CodeW.cap 0 d ∧
        w.getMem (ubA (152+8*d)) = BitVec.ofNat 64 ((gd.ch.digits 0).getD d 0) := by
  have si := symRun_sound bI (bsAt 55 4 (by decide)) u hpc trivial
  have sh := symRun_sound bH (bsAt 59 3 (by decide)) (bI.res.toState u) rfl trivial
  let v := bH.res.toState (bI.res.toState u)
  have ss := symRun_sound bS (CodeAt.sub codeAt_SG_quarter 0 10 (by decide)) v rfl (by
    simp only [Result.obligs,bS.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,show v.getReg .x5 = 0x10e0#64 from rfl]
    decide)
  let t := bS.res.toState v
  let C := Reg.x18 :: .x23 :: .x24 :: callerClob
  have ri : RegsPreserved C u (bI.res.toState u) := SymState.regsPreserved rfl _ _
  have rh : RegsPreserved C (bI.res.toState u) v := SymState.regsPreserved rfl _ _
  have rs : RegsPreserved C v t := SymState.regsPreserved rfl _ _
  have tx : t.getReg .x24 = BitVec.ofNat 64 gd.pos.uLog := hL
  have mt : ∀ a, t.getMem a =
      if a = 0x49a0#64 then u.getMem 0x1248#64 else if a = 0x4998#64 then u.getMem 0x1240#64 else u.getMem a := fun _ => rfl
  obtain ⟨w,k,hk,st,pw,w1,w10,w11,rt,mw⟩ := table t rfl (uLog_mem gd.pos) tx
  refine ⟨w,17+k,by omega,((si.trans sh).trans ss).trans st,pw,w1,w10,w11,rt _ (by decide),
    (rt _ (by decide)).trans hp,(rt _ (by decide)).trans ?_,
    ((ri.trans rh (c := C) (fun _ h => h) (fun _ h => h)).trans rs (c := C) (fun _ h => h) (fun _ h => h)).trans rt (fun _ h => h) (by decide),?_,fun d hd => ⟨digits_zero gd d hd,?_⟩⟩
  · change ((u.getReg .x18 + u.getReg .x21) <<< 2) + (u.getMem 0x1400#64 >>> 2) = _
    have hl : gd.ch.leaf 0 < 16 := by rw [CodeW.Choice.leaf,dif_pos (by decide : 0 < 15)]; exact (gd.ch.lf ⟨0,by decide⟩).isLt
    have e : BitVec.ofNat 64 (gd.ch.leaf 0) >>> 2 = BitVec.ofNat 64 (gd.ch.leaf 0 / 4) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega),Nat.shiftRight_eq_div_pow]
    have h := (quarter_bounds gd).2.1
    unfold quarterIdx at *
    rw [h18,h21,lf,e,bv_ofNat_add,bv_shl_ofNat_eq _ 2 (by decide) (by omega),bv_ofNat_add]; congr 1; omega
  · intro a ha
    rw [mw,mt,if_neg,if_neg] <;> rintro rfl <;> have := ha _ List.mem_cons_self <;> simp at this
  · rw [mw]
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
    · exact fd 0 (by decide)
    · exact fd 1 (by decide)

theorem pos_nat_lt (p : HTPos) : p.nat < 2 ^ 40 := by
  have h0 : p.lf0.val < 512 := p.lf0.isLt
  have h1 : p.lf1.val < 992 := p.lf1.isLt
  have h2 : p.lf2.val < 512 := p.lf2.isLt
  have h3 : p.lf3.val < 412 := p.lf3.isLt
  unfold HTPos.nat; omega

theorem pair_same {s t : MachineState} {heap : Word} {u : Nat} {p : VT × VT}
    (m : ∀ a, t.getMem a = s.getMem a) (h : PairFAt s heap u p) : PairFAt t heap u p := by
  have v : ∀ (x : VT) (i : Nat), VTAt s heap x i → VTAt t heap x i := by
    intro x
    induction x with
    | low => exact fun i h => ⟨NodeAt.same m h.1, (m _).trans h.2⟩
    | up _ _ _ _ l r => exact fun i h => ⟨NodeAt.same m h.1,l _ h.2.1,r _ h.2.2⟩
  have a : ∀ (x : VT) (k i : Nat), MidAt s x k i → MidAt t x k i := by
    intro x
    induction x with
    | low => exact fun k i h => NodeAt.same m h
    | up _ _ _ _ l r => exact fun k i h => ⟨fun e => NodeAt.same m (h.1 e),l _ _ h.2.1,r _ _ h.2.2⟩
  exact ⟨h.fit,v _ _ h.left,v _ _ h.right,a _ _ _ h.mids.1,a _ _ _ h.mids.2⟩

theorem sums (L : Nat) (lo : 4 ≤ L) (hi : L ≤ 6) :
    14 + rF 11000 15 + (26 + (fOwn + fCost L) + 140) ≤ BG_OWN + BG_BL ∧
    14 + rK 15 + (fOwn + 200) ≤ BG_OWN ∧ 0 + rB ownB 15 + fCost L ≤ BG_BL := by
  obtain ⟨a,b,c⟩ := rounds_bound
  have h := bg_bl L lo hi
  rw [c]; unfold BG_OWN; omega

attribute [local irreducible] rF rK rB fOwn fCost

theorem bgsSign_spec (hM : MsUFSpec) (hO : FtsOwn.OwnerSignSpec 11000 ownB) : BgsSpec := by
  intro s seed gd sib m hpc hro htab hgd hseed hub hup hsp hhi
  have hB : MS_TAB_END = 14495744 := rfl
  obtain ⟨e1, e2, e3⟩ : StackOK s 224 := ⟨hsp.1, by have := hsp.2.1; omega, hsp.2.2⟩
  have e4 : 14495744 + 272 ≤ (s.getReg .x2).toNat := by have := hsp.2.1; omega
  have e5 : (s.getReg .x2).toNat ≤ 0xffe7f0 := hhi
  have hM64 : MEMORY_BYTES < 2 ^ 64 := by decide
  have hMB : 0xfffa70 ≤ MEMORY_BYTES := by decide
  have hmlo := hup.lo
  have hmhi := hup.hi
  obtain ⟨t1, s1, p1, a2, a8, a9, a22, r1, m1, v1⟩ := runP s hpc ⟨e1, e2, e3⟩
  obtain ⟨q, hq⟩ : ∃ q, q + 80 = (s.getReg .x2).toNat := ⟨_, Nat.sub_add_cancel (by omega)⟩
  have eqq : (s.getReg .x2).toNat - 80 = q := by omega
  rw [eqq] at a2 m1 v1
  rw [← hq] at m1
  have a2n : (t1.getReg .x2).toNat = q := by rw [a2]; exact bv_ofNat_toNat_of_lt (by omega)
  have near : ∀ n w, n + w < q ∨ q + 80 ≤ n → ∀ x ∈ [(q, q + 80)], n + w < x.1 ∨ x.2 ≤ n := fun n w h => by simpa using h
  have hlo : (0xffe7f0 : Nat) ≤ RODATA_LO := by decide
  have h2 := SimRun.steps_then s1 (allRounds hO (seed := seed) (gd := gd) 14 (by decide) t1 0xa0000 0xa8000 [] ⟨p1,
    ro_frame m1 (fun n hn => near n 0 (by omega)) hro, dig_frame m1 (fun n a b c => near n 0 (by omega)) hgd, seed_frame m1 (near 0x10 8 (by omega)) hseed, Or.inl rfl,
    ⟨by rw [a2n]; omega, by rw [a2n]; omega, by rw [a2n]; omega⟩, by rw [a2n]; omega, a8, a9, a22⟩ (Or.inl ⟨rfl, rfl⟩))
  obtain ⟨cr, hcr⟩ : ∃ cr, cr = (auth0Strip 0 sib).2 := ⟨_, rfl⟩
  rw [← hcr] at hub
  let fin := fun (x : List (Node × Node) × Node × List Node) (y : Option ((VT × VT) × BitVec 256)) =>
    y.map fun z => (openFts gd z.1 x.2.1 x.2.2, (decodeHWotsTarget 0 cr z.2).getD [])
  have e : ftsOfferU fullUP seed gd sib = ftsRoundsM seed gd 15 [] >>= fun x => fin x <$> fullUP (upCtx (ftsCtx gd.pos.nat x.1 (gd.ch.digits 0)) (gd.pos.uLog+2) 0 (htTree 0 gd.pos.nat)
      (gd.pos.leafAt 0)) (accU (skipOK 0) 0 cr) (ftsShape gd.pos.uLog) (gd.pos.uLog+2) := by
    subst hcr
    rw [ftsOfferU]
    refine bind_congr fun x => ?_
    rcases x with ⟨tops, g, eds⟩
    rw [map_eq_bind_pure_comp]; rfl
  rw [e]
  have hU := uLog_mem gd.pos
  have hpos : gd.pos.nat < 2 ^ 40 := pos_nat_lt gd.pos
  have htr : htTree 0 gd.pos.nat < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hlf : gd.pos.leafAt 0 < htN 0 := gd.pos.lf0.isLt
  have hcrT : cr < htCarryT 0 := by rw [hcr]; exact Nat.mod_lt _ (by decide)
  have total := sums gd.pos.uLog (by omega) (by omega)
  have htip : tip0 gd.pos.uLog = 4 * gd.pos.U := if_neg (by omega)
  have h64 : gd.pos.U ≤ 64 := by unfold HTPos.U; rcases hU with h | h | h <;> rw [h] <;> decide
  have h3 := h2.bind (ideal₂ := fun x => fin x <$> fullUP (upCtx (ftsCtx gd.pos.nat x.1 (gd.ch.digits 0)) (gd.pos.uLog+2) 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0)) (accU (skipOK 0) 0 cr)
      (ftsShape gd.pos.uLog) (gd.pos.uLog+2)) (m₂ := 26 + (fOwn + fCost gd.pos.uLog) + 140)
    (P₂ := fun _ _ _ t o c => Ret s t callerClob (outR s gd) ∧ Cost c (fOwn + 200) (fCost gd.pos.uLog) ∧ outV t gd o) (by
    rintro u x c ⟨c, ⟨⟨pu, _, nu, lu, u18, u21, ru, mu, gu, fd, _, du⟩, _⟩, _, rfl⟩ _
    rw [a2n, eEnd15, show gSlot (14 + 1 - 1) = 1 from rfl] at mu
    have hsa : slotA 0 = 0x2000 ∧ slotA 47 = 0x25e0 ∧ slotA (1 + 0) = 0x2020 ∧ slotA (1 + 46) = 0x25e0 ∧ slotA 1 = 0x2020 := by decide
    have mm : ∀ n, n < 2 ^ 64 → n + 0 < 0x1000 ∨ 0x1060 ≤ n → n + 0 < 0x1240 ∨ 0x1260 ≤ n → n < 0x2000 ∨ q + 80 ≤ n →
        u.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n h a b c =>
      (getMem_frame mu h (rdR_out (w := 0) a b (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))).trans (getMem_frame m1 h (near n 0 (by omega)))
    -- what the rounds keep: the block `UB`, row 0 and the counting table of layer 0
    have mU : MemEqOutside (rdR 0 46 1 q ++ [(q, q + 80)]) s u := fun a ha => by
      simp only [List.forall_mem_append, List.forall_mem_singleton] at ha
      exact (mu a ha.1).trans (m1 a (by simpa using ha.2))
    have ubU : UBFAt u (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) cr m := ubf_frame hub mU fun n h1 h2 => by
      simp only [List.forall_mem_append, List.forall_mem_singleton]
      exact ⟨rdR_out (w := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold slotA; omega) (by unfold slotA; omega), by omega⟩
    have upU : Up0At u m := up0_frame hup mU (by rw [ru _ (by decide), a2n]; omega) fun n hn => by
      simp only [List.forall_mem_append, List.forall_mem_singleton]
      exact ⟨rdR_out (w := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold slotA; omega) (by unfold slotA; omega), by omega⟩
    obtain ⟨w, k, hk, s2, pw, w1, w10, w11, w23, w12, w18, r2, m2, wd⟩ := runI u pu gd u18 u21
      ((mm 0x1118 (by decide) (by decide) (by decide) (Or.inl (by decide))).trans hgd.uLog)
      ((mm 0x10e0 (by decide) (by decide) (by decide) (Or.inl (by decide))).trans hgd.pos)
      ((mm 0x1400 (by decide) (by decide) (by decide) (Or.inl (by decide))).trans (hgd.leaves 0 (by decide))) fd
    have w2 : w.getReg .x2 = BitVec.ofNat 64 q := by rw [r2 _ (by decide), ru _ (by decide)]; exact a2
    have w2n : (w.getReg .x2).toNat = q := by rw [w2]; exact bv_ofNat_toNat_of_lt (by omega)
    have tb : msOffset gd.pos.uLog + msCount gd.pos.uLog ≤ 560 := (ms_room.1 _ (by omega)).1
    have tbn : (BitVec.ofNat 64 (RO_MS + 8 * msOffset gd.pos.uLog)).toNat = 0xffe7f0 + 8 * msOffset gd.pos.uLog :=
      bv_ofNat_toNat_of_lt (by simp only [RO_MS]; omega)
    have ubW := ubf_frame ubU m2 fun n h1 h2 => by simp only [List.forall_mem_singleton]; omega
    have upW := up0_frame upU m2 (by rw [w2n];omega) fun n hn => by simp only [List.forall_mem_singleton]; omega
    have h4 := hM w gd.pos.nat (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) cr gd.pos.uLog x.1 (gd.ch.digits 0) m
      (BitVec.ofNat 64 (RO_MS + 8 * msOffset gd.pos.uLog)) 0xb0000#64 pw
      (by omega) (by omega) hpos htr hlf hcrT ubW upW
      (fun i hi => by
        rw [← htab _ (by omega : gd.pos.uLog < 7) i hi,bv_ofNat_add]
        simp only [RO_MS]
        exact (getMem_frame m2 (by omega) (by simp only [List.forall_mem_singleton]; omega)).trans
          (mm _ (by omega) (by omega) (by omega) (by omega)))
      (by rw [tbn]; omega) (by rw [tbn, w2n]; omega) (by rw [tbn]; omega) rfl wd
      (fun i hi => by
        rw [htip] at hi
        have h := nu i (by omega)
        rw [show 0xc0020 + 64*i = 0xc0000 + 64*i + 32 by omega]
        exact ⟨node_frame m2 (by omega) (by simp only [List.forall_mem_singleton]; omega) h.1,
          node_frame m2 (by omega) (by simp only [List.forall_mem_singleton]; omega) h.2⟩)
      ⟨by rw [w2n]; omega, by rw [w2n]; omega, by rw [w2n]; omega⟩ w10 w11 w12
    refine (SimRun.then_steps_var (M := 140) ((SimRun.steps_then s2 h4).map (fin x)) ?_).conseq (by omega) fun _ _ _ h _ => h
    rintro v o c ⟨y, ⟨c, ⟨⟨pv, rv, mv⟩, kv, hy⟩, _, rfl⟩, rfl⟩ _
    rw [htip] at mv
    simp only [uMem,stk,w2n,MS_STATE,RETRY_END,List.cons_append,List.nil_append,
      show (0xb0000#64).toNat = 0xb0000 from rfl] at mv
    rw [w1] at pv
    have pv : v.pc = 0x2fcc#64 := pv
    have out : ∀ n w, n + w < 0x1000 ∨ 0x1060 ≤ n → n + w < 0x1260 ∨ 0x1310 ≤ n → n + w < 0x4900 ∨ 0x49b8 ≤ n →
        n + w < 0xa0000 ∨ 0xf0000 ≤ n → n + w < 0x110000 ∨ 0x620000 ≤ n → n + w < 0x640000 ∨ 0x740000 ≤ n →
        n + w < q - 192 ∨ q ≤ n →
        ∀ x ∈ [((0x1000 : Nat), (0x1060 : Nat)), (0x1260, 0x1310), (ADDR_UB, ADDR_UB + 0xb8),
          (0xb0000 + 64, 0xb0000 + 64 * (4 * gd.pos.U)), (0x110000, 0x610000), (0x640000,0x740000), (q - 192, q)],
          n + w < x.1 ∨ x.2 ≤ n := fun n w a b c d e f g => by
      simp only [List.forall_mem_cons, ADDR_UB]
      exact ⟨a,b,c,by omega,by omega,f,g,by simp⟩
    have mwv : MemEqOutside _ u v := fun a ha => (mv a ha).trans
      (m2 a (by simp only [List.forall_mem_singleton]; have := ha (ADDR_UB,ADDR_UB+0xb8) (by simp); unfold ADDR_UB at this; omega))
    have s3 := symRun_sound bQ (bsAt 71 2 (by decide)) v pv trivial
    have r3 : RegsPreserved callerClob v (bQ.res.toState v) := SymState.regsPreserved rfl v _
    have m3 : ∀ a, (bQ.res.toState v).getMem a = v.getMem a := fun _ => rfl
    have p3 : (bQ.res.toState v).pc = if v.getReg .x10 == 0#64 then 0x303c#64 else 0x2fd4#64 := rfl
    have a16 : (bQ.res.toState v).getReg .x16 = v.getReg .x10 := rfl
    generalize bQ.res.toState v = v' at *
    have rsw : RegsPreserved (.x2 :: rdClob ++ [.x24]) s v' := (((r1.trans ru (c := .x2 :: rdClob ++ [.x24]) (by decide) (by decide)).trans r2 (fun _ h => h) (by decide)).trans rv
      (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide)
    have muv : MemEqOutside _ u v' := fun a ha => (m3 a).trans (mwv a ha)
    have v2 : v'.getReg .x2 = BitVec.ofNat 64 q := by rw [r3 _ (by decide), rv _ (by decide)]; exact w2
    -- the saved registers
    have keep : ∀ x ∈ saves q s, v'.getMem (BitVec.ofNat 64 x.1) = x.2 ∧ q ≤ x.1 ∧ x.1 < q + 80 := fun x hx => by
      have hx' : q ≤ x.1 ∧ x.1 < q + 80 := by
        simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
      refine ⟨Eq.trans ?_ (v1 x hx), hx'⟩
      exact (getMem_frame muv (by omega) (out x.1 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))).trans
        (getMem_frame mu (by omega) (rdR_out (w := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
    have frame : ∀ {z : MachineState}, MemEqOutside [(0x1a40,0x1a48),(0x2020,0x2060),(mnodeA 0,mnodeA gd.pos.uLog)] v' z →
        MemEqOutside (outR s gd) s z := fun {z} hz a ha => by
      simp only [List.forall_mem_cons, stk, MS_STATE, ADDR_UB] at ha
      obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,_⟩ := ha
      rw [hz a (by simp only [List.forall_mem_cons]; exact ⟨b3,by omega,b5,by simp⟩),
        muv a (out a.toNat 0 b1 (by omega) b7 b9 b10 b11 (by omega)),mu a,m1 a (near a.toNat 0 (by omega))]
      exact rdR_out (n := a.toNat) (w := 0) b1 (by omega) b6 b8 b9 (by omega) (by omega)
        (by unfold slotA at *;omega) (by unfold slotA at *;omega)
    cases y with
    | none =>
      have hy : v.getReg .x10 = 0#64 := hy
      rw [hy] at p3 a16
      have s4 := symRun_sound bF (bsAt 99 2 (by decide)) v' p3 trivial
      have r4 : RegsPreserved callerClob v' (bF.res.toState v') := SymState.regsPreserved rfl v' _
      have m4 : ∀ a, (bF.res.toState v').getMem a = v'.getMem a := fun _ => rfl
      have a5 : (bF.res.toState v').getReg .x5 = BitVec.ofNat 64 (q + 80) := (congrArg (· + 80#64) v2).trans (bv_ofNat_add q 80)
      have p4 : (bF.res.toState v').pc = 0x3140#64 := rfl
      have b16 : (bF.res.toState v').getReg .x16 = 0#64 := a16
      generalize bF.res.toState v' = z at *
      obtain ⟨z', s5, p5, r5, m5, k5⟩ := runX z p4 q s hq (by omega) (by omega) ((r4 _ (by decide)).trans v2) a5 (fun x hx => (m4 _).trans (keep x hx).1)
        (rsw.trans r4 (fun _ h => h) (by decide))
      exact ⟨2 + 2 + 12, 2 + 2 + 12, z', by decide, (s3.trans s4).trans s5, ⟨p5, r5, frame fun a _ => (m5 a).trans (m4 a)⟩,
        cost_mono (cost_add (cost_add (cost_steps (K := 26) hk) kv) (cost_steps (K := 16) le_rfl)) (by omega) (by omega), (k5 _ (by decide)).trans b16⟩
    | some pa =>
      obtain ⟨p, a⟩ := pa
      obtain ⟨hy,hP,hW⟩ : v.getReg .x10 = 1#64 ∧ PairFAt v 0xb0000#64 gd.pos.uLog p ∧ WDigs v ((decodeHWotsTarget 0 cr a).getD []) (htL 0) := hy
      rw [hy] at p3
      obtain ⟨z,s4,p4,a5,b16,n1,n2,r4,m4,nc,hi,lo,np,im1,im2⟩ := runFound v' p3 (gd := gd)
        (pair_same m3 hP) x.2.1 x.2.2 v2
        (by rw [r3 _ (by decide), rv _ (by decide)]; exact w18) (by rw [r3 _ (by decide), rv _ (by decide)]; exact w23)
      have far : ∀ n w, n + w < 0x1a40 ∨ 0x1a48 ≤ n → n + w < 0x2020 ∨ 0x2060 ≤ n → n + w < 0x30a0 ∨ 0x3160 ≤ n →
          ∀ x ∈ [((0x1a40 : Nat),(0x1a48 : Nat)),(0x2020,0x2060),(mnodeA 0,mnodeA gd.pos.uLog)], n+w < x.1 ∨ x.2 ≤ n :=
        fun n w a b c => by simp only [List.forall_mem_cons,mnodeA]; exact ⟨a,b,by omega,by simp⟩
      obtain ⟨z', s5, p5, r5, m5, k5⟩ := runX z p4 q s hq (by omega) (by omega) ((r4 _ (by decide)).trans v2) a5
        (fun x hx => by
          obtain ⟨g1, g2, g3⟩ := keep x hx
          exact (getMem_frame m4 (by omega) (far x.1 0 (by omega) (by omega) (by omega))).trans g1)
        (rsw.trans r4 (fun _ h => h) (by decide))
      have sl : ∀ i < 47, i = 0 ∨ 3 ≤ i → ∀ nd, NodeAt u (BitVec.ofNat 64 (slotA i)) nd → NodeAt z' (BitVec.ofNat 64 (slotA i)) nd := fun i hi hslt nd h => by
        have hs : slotA i = 0x2000 + 32 * i := rfl
        exact NodeAt.same m5 (node_frame m4 (by omega) (far _ 16 (by omega) (by omega) (by omega))
          (node_frame muv (by omega) (out _ 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) h))
      have wz : WDigs z' ((decodeHWotsTarget 0 cr a).getD []) (htL 0) :=
        wdigs_frame (rs := []) (wdigs_frame (wdigs_frame (rs := []) hW (fun a _ => m3 a) fun _ _ _ => by simp) m4 fun n h1 h2 => far n 0 (by omega) (by omega) (by omega))
          (fun a _ => m5 a) fun _ _ _ => by simp
      refine ⟨_,_,z', (show 2 + (36 + 12*gd.pos.uLog + 9) + 12 ≤ 140 by omega),(s3.trans s4).trans s5,
        ⟨p5,r5,frame fun a ha => (m5 a).trans (m4 a ha)⟩,
        cost_mono (cost_add (cost_add (cost_steps (K := 26) hk) kv) (cost_steps (K := 140) (show 2 + (36 + 12*gd.pos.uLog + 9) + 12 ≤ 140 by omega))) (by omega) (by omega),
        (k5 _ (by decide)).trans b16,
        ⟨(k5 _ (by decide)).trans n1.1,(k5 _ (by decide)).trans n1.2.1,(k5 _ (by decide)).trans n1.2.2⟩,
        ⟨(k5 _ (by decide)).trans n2.1,(k5 _ (by decide)).trans n2.2.1,(k5 _ (by decide)).trans n2.2.2⟩,?_,wz,im1,im2⟩
      refine ⟨sl 0 (by decide) (.inl rfl) _ (gu rfl),fun i hi' => ?_,fun k hk => NodeAt.same m5 (np k hk),(m5 _).trans nc⟩
      match i with
      | 0 => exact NodeAt.same m5 hi
      | 1 => exact NodeAt.same m5 lo
      | i+2 =>
        rw [show 1+(i+2) = 3+i by omega]
        exact sl (3+i) (by omega) (.inr (by omega)) _ (du i (by rw [eEnd15];omega)))
  refine h3.conseq total.1 ?_
  rintro t o c ⟨u, x, c1, c2, ⟨c', ⟨_, k1⟩, _, rfl⟩, _, ⟨g1, k2, g2⟩, _, rfl⟩ _
  exact ⟨g1,cost_mono (cost_add (cost_add (cost_steps (K := 14) le_rfl) k1) k2) total.2.1 total.2.2,g2⟩

/-- All owner rounds and both search outcomes, given the F search refinement. -/
theorem bgsSign_of (hM : MsUFSpec) : BgsSpec :=
  bgsSign_spec hM FtsOwn.buildOwner_spec

/-- Quarter-nonce signing, including the guarded search and both outcomes. -/
theorem bgsSign : BgsSpec := bgsSign_of Sr.UO.msUF

/-! ### Hybrid Cold + `TopRun` `bgs_sign` (`table_cold`, `runI_cold`, `MsUFSpecTopAt`, `bgsSign_top`) -/

section HybridBgsSign

open ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe

theorem table_cold (t : MachineState) (pc : t.pc = 0x2fa8#64) {L : Nat} (h : L = 4 ∨ L = 5 ∨ L = 6)
    (tx : t.getReg .x24 = BitVec.ofNat 64 L) :
    ∃ w k, k ≤ 9 ∧ ColdSteps t k k w ∧ w.pc = SG_PC_ms_search ∧ w.getReg .x1 = 0x2fcc#64 ∧
      w.getReg .x10 = BitVec.ofNat 64 (RO_MS + 8 * msOffset L) ∧ w.getReg .x11 = t.getReg .x23 ∧
      RegsPreserved [.x1, .x6, .x10, .x11] t w ∧ ∀ a, w.getMem a = t.getMem a := by
  let C := [Reg.x1, .x6, .x10, .x11]
  have tr : ∀ {a b c}, RegsPreserved C a b → RegsPreserved C b c → RegsPreserved C a c :=
    fun r s => r.trans s (fun _ h => h) (fun _ h => h)
  have f : ∀ (u : MachineState) k, k ≤ 7 → ColdSteps t k k u → u.pc = 0x2fc4#64 →
      u.getReg .x10 = BitVec.ofNat 64 (RO_MS + 8 * msOffset L) →
      RegsPreserved C t u → (∀ a, u.getMem a = t.getMem a) →
      ∃ w k, k ≤ 9 ∧ ColdSteps t k k w ∧ w.pc = SG_PC_ms_search ∧ w.getReg .x1 = 0x2fcc#64 ∧
        w.getReg .x10 = BitVec.ofNat 64 (RO_MS + 8 * msOffset L) ∧ w.getReg .x11 = t.getReg .x23 ∧
        RegsPreserved C t w ∧ ∀ a, w.getMem a = t.getMem a := fun u k hk su pu x r m =>
    ⟨_, k + 2, by omega, su.trans (symRun_cold_sound bY (bsAt 69 2 (by decide)) u pu
      (by simp [Result.obligsSafe, bY.res, Oblig.allSafe])), rfl, rfl, x,
      r .x23 (by decide), tr r (SymState.regsPreserved rfl _ _), m⟩
  have st := symRun_cold_sound bT (bsAt 62 4 (by decide)) t pc (by simp [Result.obligsSafe, bT.res, Oblig.allSafe])
  have rt : RegsPreserved C t (bT.res.toState t) := SymState.regsPreserved rfl _ _
  have pt : (bT.res.toState t).pc = if L = 4 then 0x2fc4#64 else 0x2fb8#64 := by
    simp only [Result.toState, SymState.toState, bT.res, E.eval, BinOp.eval, tx]
    rcases h with rfl | rfl | rfl <;> decide
  by_cases a : L = 4
  · subst L; exact f _ 4 (by decide) st pt rfl rt (fun _ => rfl)
  rw [if_neg a] at pt
  have su := symRun_cold_sound bU (bsAt 66 1 (by decide)) _ pt (by simp [Result.obligsSafe, bU.res, Oblig.allSafe])
  let v := bU.res.toState (bT.res.toState t)
  have ru : RegsPreserved C t v := tr rt (SymState.regsPreserved rfl _ _)
  have pu : v.pc = if L = 5 then 0x2fc0#64 else 0x2fbc#64 := by
    have tt : (bT.res.toState t).getReg .x6 = t.getReg .x24 + 0xfffffffffffffffb#64 := rfl
    have pu' : ∀ s : MachineState, (bU.res.toState s).pc = if CmpOp.eq.eval (s.getReg .x6) 0#64 then 0x2fc0#64 else 0x2fbc#64 := fun _ => rfl
    unfold v; rw [pu', tt, tx]
    rcases (show L = 5 ∨ L = 6 by omega) with rfl | rfl <;> decide
  by_cases b : L = 5
  · subst L
    exact f _ 6 (by decide) ((st.trans su).trans (symRun_cold_sound bW (bsAt 68 1 (by decide)) v pu
      (by simp [Result.obligsSafe, bW.res, Oblig.allSafe])))
      rfl rfl (tr ru (SymState.regsPreserved rfl _ _)) (fun _ => rfl)
  obtain rfl : L = 6 := by omega
  have sv := symRun_cold_sound bV (bsAt 67 1 (by decide)) v pu (by simp [Result.obligsSafe, bV.res, Oblig.allSafe])
  have sw := symRun_cold_sound bW (bsAt 68 1 (by decide)) (bV.res.toState v) rfl (by simp [Result.obligsSafe, bW.res, Oblig.allSafe])
  refine f _ 7 (by decide) (((st.trans su).trans sv).trans sw) rfl ?_
    (tr (tr ru (SymState.regsPreserved rfl _ _)) (SymState.regsPreserved rfl _ _)) (fun _ => rfl)
  change 0xfff1f0#64 + 0xfffffffffffff8c0#64 + 640#64 = _
  decide

theorem runI_cold (u : MachineState) (hpc : u.pc = 0x2f8c#64) (gd : GoodDigest)
    (h18 : u.getReg .x18 = BitVec.ofNat 64 (gd.owner 0))
    (h21 : u.getReg .x21 = BitVec.ofNat 64 gd.pos.U) (hL : u.getMem 0x1118#64 = BitVec.ofNat 64 gd.pos.uLog)
    (hp : u.getMem 0x10e0#64 = BitVec.ofNat 64 gd.pos.nat)
    (lf : u.getMem 0x1400#64 = BitVec.ofNat 64 (gd.ch.leaf 0)) (fd : FDigs u 0 (gd.ch.digits 0)) :
    ∃ w k, k ≤ 26 ∧ ColdSteps u k k w ∧ w.pc = SG_PC_ms_search ∧ w.getReg .x1 = 0x2fcc#64 ∧
      w.getReg .x10 = BitVec.ofNat 64 (RO_MS + 8 * msOffset gd.pos.uLog) ∧
      w.getReg .x11 = 0xb0000#64 ∧ w.getReg .x23 = 0xb0000#64 ∧
      w.getReg .x12 = BitVec.ofNat 64 gd.pos.nat ∧ w.getReg .x18 = BitVec.ofNat 64 (quarterIdx gd) ∧
      RegsPreserved (.x18 :: .x23 :: .x24 :: callerClob) u w ∧ MemEqOutside [(0x4998, 0x49a8)] u w ∧
      ∀ d < 2, (gd.ch.digits 0).getD d 0 ≤ CodeW.cap 0 d ∧
        w.getMem (ubA (152 + 8 * d)) = BitVec.ofNat 64 ((gd.ch.digits 0).getD d 0) := by
  have si := symRun_cold_sound bI (bsAt 55 4 (by decide)) u hpc (by simp [Result.obligsSafe, bI.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval])
  have sh := symRun_cold_sound bH (bsAt 59 3 (by decide)) (bI.res.toState u) rfl (by simp [Result.obligsSafe, bH.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval])
  let v := bH.res.toState (bI.res.toState u)
  have ss := symRun_cold_sound bS (CodeAt.sub codeAt_SG_quarter 0 10 (by decide)) v rfl (by
    simp only [Result.obligsSafe, bS.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, show v.getReg .x5 = 0x10e0#64 from rfl]
    decide)
  let t := bS.res.toState v
  let C := Reg.x18 :: .x23 :: .x24 :: callerClob
  have ri : RegsPreserved C u (bI.res.toState u) := SymState.regsPreserved rfl _ _
  have rh : RegsPreserved C (bI.res.toState u) v := SymState.regsPreserved rfl _ _
  have rs : RegsPreserved C v t := SymState.regsPreserved rfl _ _
  have tx : t.getReg .x24 = BitVec.ofNat 64 gd.pos.uLog := hL
  have mt : ∀ a, t.getMem a =
      if a = 0x49a0#64 then u.getMem 0x1248#64 else if a = 0x4998#64 then u.getMem 0x1240#64 else u.getMem a := fun _ => rfl
  obtain ⟨w, k, hk, st, pw, w1, w10, w11, rt, mw⟩ := table_cold t rfl (uLog_mem gd.pos) tx
  refine ⟨w, 17 + k, by omega, ((si.trans sh).trans ss).trans st, pw, w1, w10, w11, rt _ (by decide),
    (rt _ (by decide)).trans hp, (rt _ (by decide)).trans ?_,
    ((ri.trans rh (c := C) (fun _ h => h) (fun _ h => h)).trans rs (c := C) (fun _ h => h) (fun _ h => h)).trans rt (fun _ h => h) (by decide), ?_, fun d hd => ⟨digits_zero gd d hd, ?_⟩⟩
  · change ((u.getReg .x18 + u.getReg .x21) <<< 2) + (u.getMem 0x1400#64 >>> 2) = _
    have hl : gd.ch.leaf 0 < 16 := by rw [CodeW.Choice.leaf, dif_pos (by decide : 0 < 15)]; exact (gd.ch.lf ⟨0, by decide⟩).isLt
    have e : BitVec.ofNat 64 (gd.ch.leaf 0) >>> 2 = BitVec.ofNat 64 (gd.ch.leaf 0 / 4) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.shiftRight_eq_div_pow]
    have h := (quarter_bounds gd).2.1
    unfold quarterIdx at *
    rw [h18, h21, lf, e, bv_ofNat_add, bv_shl_ofNat_eq _ 2 (by decide) (by omega), bv_ofNat_add]; congr 1; omega
  · intro a ha
    rw [mw, mt, if_neg, if_neg] <;> rintro rfl <;> have := ha _ List.mem_cons_self <;> simp at this
  · rw [mw]
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
    · exact fd 0 (by decide)
    · exact fd 1 (by decide)

/-- Parameterized `TopRun` contract for Tree F retryable `ms_search` (`u ∈ {4, 5, 6}`). -/
def MsUFSpecTopAt (fOwnH fStepH : Nat) : Prop :=
  ∀ (s : MachineState) (pos tr lf cr u : Nat) (tops : List (Node × Node)) (ds : List Nat) (m tab heap : Word),
    s.pc = SG_PC_ms_search → 4 ≤ u → u ≤ 6 → pos < 2 ^ 40 → tr < 2 ^ 64 →
    lf < htN 0 → cr < htCarryT 0 → UBFAt s tr lf cr m → Up0At s m →
    MsTabAt s tab u → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 8 * msCount u ≤ MEMORY_BYTES →
    heap = 0xb0000#64 →
    (∀ d < 2, ds.getD d 0 ≤ cap 0 d ∧ s.getMem (ubA (152 + 8 * d)) = BitVec.ofNat 64 (ds.getD d 0)) →
    (∀ i < tip0 u, NodeAt s (BitVec.ofNat 64 (0xc0000 + 64 * i)) (tops.getD i 0).1 ∧
      NodeAt s (BitVec.ofNat 64 (0xc0020 + 64 * i)) (tops.getD i 0).2) →
    StackSignSafe s 192 → s.getReg .x10 = tab → s.getReg .x11 = heap → s.getReg .x12 = BitVec.ofNat 64 pos →
    TopRun s (fullUP (upCtx (ftsCtx pos tops ds) (u + 2) 0 tr lf) (accU (skipOK 0) 0 cr) (ftsShape u) (u + 2))
      (fStepH + fCost u) (fun t r cst =>
      Ret s t callerClob (uMem ++ [(heap.toNat + 64, heap.toNat + 64 * tip0 u), (MS_STATE, RETRY_END), (0x640000, 0x740000), stk s 192]) ∧
      Cost cst fOwnH (fCost u) ∧
      match r with
      | none => t.getReg .x10 = 0#64
      | some (p, a) => t.getReg .x10 = 1#64 ∧ PairFAt t heap u p ∧ WDigs t ((decodeHWotsTarget 0 cr a).getD []) (htL 0))

theorem bgsSign_top {fOwnH fStepH : Nat} (hM : MsUFSpecTopAt fOwnH fStepH)
    (s : MachineState) (seed : BitVec 128) (gd : GoodDigest) (sib : Node) (m : Word)
    (hpc : s.pc = SG_PC_bgs_sign) (hro : RodataAt s) (htab : MsTabs s) (hgd : DigestInMem s gd) (hseed : SkSeedInMem s seed)
    (hub : UBFAt s (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) (auth0Strip 0 sib).2 m) (hup : Up0At s m)
    (hsp : StackMS s 272) (hsp_hi : VM_HI + 272 ≤ (s.getReg .x2).toNat) (hhi : (s.getReg .x2).toNat ≤ RO_MS) :
    TopRun s (ftsOfferU fullUP seed gd sib) (671_470_000 + fStepH + BG_BL + 5000) (fun t r c =>
      Ret s t callerClob (outR s gd) ∧
      Cost c (453_720_000 + fOwnH + 5000) BG_BL ∧
      outV t gd r) := by
  have hB : MS_TAB_END = 14495744 := rfl
  have e1 : (s.getReg .x2).toNat % 8 = 0 := hsp.1
  have e2 : 14495744 + 272 ≤ (s.getReg .x2).toNat := by have := hsp.2.1; omega
  have e3 : (s.getReg .x2).toNat ≤ MEMORY_BYTES := hsp.2.2
  have e5 : (s.getReg .x2).toNat ≤ 0xffe7f0 := hhi
  have hM64 : MEMORY_BYTES < 2 ^ 64 := by decide
  have hMB : 0xfffa70 ≤ MEMORY_BYTES := by decide
  have hmlo := hup.lo
  have hmhi := hup.hi
  have hvm_hi : VM_HI = 0xfe0000 := rfl
  have hsp224 : StackSignSafe s 224 := ⟨⟨⟨e1, by omega, e3⟩, by omega⟩, by omega⟩
  obtain ⟨t1, s1, p1, a2, a8, a9, a22, r1, m1, v1⟩ := runP_cold s hpc hsp224
  obtain ⟨q, hq⟩ : ∃ q, q + 80 = (s.getReg .x2).toNat := ⟨_, Nat.sub_add_cancel (by omega)⟩
  have eqq : (s.getReg .x2).toNat - 80 = q := by omega
  rw [eqq] at a2 m1 v1
  rw [← hq] at m1
  have a2n : (t1.getReg .x2).toNat = q := by rw [a2]; exact bv_ofNat_toNat_of_lt (by omega)
  have near : ∀ n w, n + w < q ∨ q + 80 ≤ n → ∀ x ∈ [(q, q + 80)], n + w < x.1 ∨ x.2 ≤ n := fun n w h => by simpa using h
  have hlo : (0xffe7f0 : Nat) ≤ RODATA_LO := by decide
  have hsp144 : StackSignSafe t1 144 := ⟨⟨⟨by rw [a2n]; omega, by rw [a2n]; omega, by rw [a2n]; omega⟩, by rw [a2n]; omega⟩, by rw [a2n]; omega⟩
  have h2 := TopRun.steps_then s1 (allRounds_bgs_hyb (seed := seed) (gd := gd) 14 (by decide) t1 0xa0000 0xa8000 [] ⟨p1,
    ro_frame m1 (fun n hn => near n 0 (by omega)) hro, dig_frame m1 (fun n a b c => near n 0 (by omega)) hgd, seed_frame m1 (near 0x10 8 (by omega)) hseed, Or.inl rfl,
    ⟨by rw [a2n]; omega, by rw [a2n]; omega, by rw [a2n]; omega⟩, by rw [a2n]; omega, a8, a9, a22⟩ hsp144 (Or.inl ⟨rfl, rfl⟩))
  obtain ⟨cr, hcr⟩ : ∃ cr, cr = (auth0Strip 0 sib).2 := ⟨_, rfl⟩
  rw [← hcr] at hub
  let fin := fun (x : List (Node × Node) × Node × List Node) (y : Option ((VT × VT) × BitVec 256)) =>
    y.map fun z => (openFts gd z.1 x.2.1 x.2.2, (decodeHWotsTarget 0 cr z.2).getD [])
  have e : ftsOfferU fullUP seed gd sib = ftsRoundsM seed gd 15 [] >>= fun x => fin x <$> fullUP (upCtx (ftsCtx gd.pos.nat x.1 (gd.ch.digits 0)) (gd.pos.uLog + 2) 0 (htTree 0 gd.pos.nat)
      (gd.pos.leafAt 0)) (accU (skipOK 0) 0 cr) (ftsShape gd.pos.uLog) (gd.pos.uLog + 2) := by
    subst hcr
    rw [ftsOfferU]
    refine bind_congr fun x => ?_
    rcases x with ⟨tops, g, eds⟩
    rw [map_eq_bind_pure_comp]; rfl
  rw [e]
  have hU := uLog_mem gd.pos
  have hpos : gd.pos.nat < 2 ^ 40 := pos_nat_lt gd.pos
  have htr : htTree 0 gd.pos.nat < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hlf : gd.pos.leafAt 0 < htN 0 := gd.pos.lf0.isLt
  have hcrT : cr < htCarryT 0 := by rw [hcr]; exact Nat.mod_lt _ (by decide)
  have hrb := rounds_bound_hyb
  have hbl := bg_bl gd.pos.uLog (by omega) (by omega)
  have htip : tip0 gd.pos.uLog = 4 * gd.pos.U := if_neg (by omega)
  have h64 : gd.pos.U ≤ 64 := by unfold HTPos.U; rcases hU with h | h | h <;> rw [h] <;> decide
  have h3 := h2.bind (ideal₂ := fun x => fin x <$> fullUP (upCtx (ftsCtx gd.pos.nat x.1 (gd.ch.digits 0)) (gd.pos.uLog + 2) 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0)) (accU (skipOK 0) 0 cr)
      (ftsShape gd.pos.uLog) (gd.pos.uLog + 2)) (m₂ := 21 * 26 + (fStepH + fCost gd.pos.uLog) + 21 * 140)
    (P₂ := fun _ _ _ t o c => Ret s t callerClob (outR s gd) ∧ Cost c (fOwnH + 3500) (fCost gd.pos.uLog) ∧ outV t gd o) (by
    rintro u x c ⟨c0, c1, _, _, _, _, ⟨⟨pu, _, nu, lu, u18, u21, ru, mu, gu, fd, _, du⟩, _⟩, _, rfl⟩ _
    rw [a2n, eEnd15, show gSlot (14 + 1 - 1) = 1 from rfl] at mu
    have hsa : slotA 0 = 0x2000 ∧ slotA 47 = 0x25e0 ∧ slotA (1 + 0) = 0x2020 ∧ slotA (1 + 46) = 0x25e0 ∧ slotA 1 = 0x2020 := by decide
    have mm : ∀ n, n < 2 ^ 64 → n + 0 < 0x1000 ∨ 0x1060 ≤ n → n + 0 < 0x1240 ∨ 0x1260 ≤ n → n < 0x2000 ∨ q + 80 ≤ n →
        u.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n h a b c =>
      (getMem_frame mu h (rdR_out (w := 0) a b (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))).trans (getMem_frame m1 h (near n 0 (by omega)))
    have mU : MemEqOutside (rdR 0 46 1 q ++ [(q, q + 80)]) s u := fun a ha => by
      simp only [List.forall_mem_append, List.forall_mem_singleton] at ha
      exact (mu a ha.1).trans (m1 a (by simpa using ha.2))
    have ubU : UBFAt u (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) cr m := ubf_frame hub mU fun n h1 h2 => by
      simp only [List.forall_mem_append, List.forall_mem_singleton]
      exact ⟨rdR_out (w := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold slotA; omega) (by unfold slotA; omega), by omega⟩
    have upU : Up0At u m := up0_frame hup mU (by rw [ru _ (by decide), a2n]; omega) fun n hn => by
      simp only [List.forall_mem_append, List.forall_mem_singleton]
      exact ⟨rdR_out (w := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold slotA; omega) (by unfold slotA; omega), by omega⟩
    obtain ⟨w, k, hk, s2, pw, w1, w10, w11, w23, w12, w18, r2, m2, wd⟩ := runI_cold u pu gd u18 u21
      ((mm 0x1118 (by decide) (by decide) (by decide) (Or.inl (by decide))).trans hgd.uLog)
      ((mm 0x10e0 (by decide) (by decide) (by decide) (Or.inl (by decide))).trans hgd.pos)
      ((mm 0x1400 (by decide) (by decide) (by decide) (Or.inl (by decide))).trans (hgd.leaves 0 (by decide))) fd
    have w2 : w.getReg .x2 = BitVec.ofNat 64 q := by rw [r2 _ (by decide), ru _ (by decide)]; exact a2
    have w2n : (w.getReg .x2).toNat = q := by rw [w2]; exact bv_ofNat_toNat_of_lt (by omega)
    have tb : msOffset gd.pos.uLog + msCount gd.pos.uLog ≤ 560 := (ms_room.1 _ (by omega)).1
    have tbn : (BitVec.ofNat 64 (RO_MS + 8 * msOffset gd.pos.uLog)).toNat = 0xffe7f0 + 8 * msOffset gd.pos.uLog :=
      bv_ofNat_toNat_of_lt (by simp only [RO_MS]; omega)
    have ubW := ubf_frame ubU m2 fun n h1 h2 => by simp only [List.forall_mem_singleton]; omega
    have upW := up0_frame upU m2 (by rw [w2n]; omega) fun n hn => by simp only [List.forall_mem_singleton]; omega
    have hsp192 : StackSignSafe w 192 := ⟨⟨⟨by rw [w2n]; omega, by rw [w2n]; omega, by rw [w2n]; omega⟩, by rw [w2n]; omega⟩, by rw [w2n]; omega⟩
    have h4 := hM w gd.pos.nat (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) cr gd.pos.uLog x.1 (gd.ch.digits 0) m
      (BitVec.ofNat 64 (RO_MS + 8 * msOffset gd.pos.uLog)) 0xb0000#64 pw
      (by omega) (by omega) hpos htr hlf hcrT ubW upW
      (fun i hi => by
        rw [← htab _ (by omega : gd.pos.uLog < 7) i hi, bv_ofNat_add]
        simp only [RO_MS]
        exact (getMem_frame m2 (by omega) (by simp only [List.forall_mem_singleton]; omega)).trans
          (mm _ (by omega) (by omega) (by omega) (by omega)))
      (by rw [tbn]; omega) (by rw [tbn, w2n]; omega) (by rw [tbn]; omega) rfl wd
      (fun i hi => by
        rw [htip] at hi
        have h := nu i (by omega)
        rw [show 0xc0020 + 64 * i = 0xc0000 + 64 * i + 32 by omega]
        exact ⟨node_frame m2 (by omega) (by simp only [List.forall_mem_singleton]; omega) h.1,
          node_frame m2 (by omega) (by simp only [List.forall_mem_singleton]; omega) h.2⟩)
      hsp192 w10 w11 w12
    refine (TopRun.then_steps_var (M := 140) ((TopRun.steps_then s2 h4).map (fin x)) ?_).conseq (by omega) fun _ _ _ h _ => h
    rintro v o c ⟨y, ⟨c20, c21, _, hc20c, hc20b, _, ⟨⟨pv, rv, mv⟩, kv, hy⟩, _, rfl⟩, rfl⟩ _
    rw [htip] at mv
    simp only [uMem, stk, w2n, MS_STATE, RETRY_END, List.cons_append, List.nil_append,
      show (0xb0000#64).toNat = 0xb0000 from rfl] at mv
    rw [w1] at pv
    have pv : v.pc = 0x2fcc#64 := pv
    have out : ∀ n w, n + w < 0x1000 ∨ 0x1060 ≤ n → n + w < 0x1260 ∨ 0x1310 ≤ n → n + w < 0x4900 ∨ 0x49b8 ≤ n →
        n + w < 0xa0000 ∨ 0xf0000 ≤ n → n + w < 0x110000 ∨ 0x620000 ≤ n → n + w < 0x640000 ∨ 0x740000 ≤ n →
        n + w < q - 192 ∨ q ≤ n →
        ∀ x ∈ [((0x1000 : Nat), (0x1060 : Nat)), (0x1260, 0x1310), (ADDR_UB, ADDR_UB + 0xb8),
          (0xb0000 + 64, 0xb0000 + 64 * (4 * gd.pos.U)), (0x110000, 0x610000), (0x640000, 0x740000), (q - 192, q)],
          n + w < x.1 ∨ x.2 ≤ n := fun n w a b c d e f g => by
      simp only [List.forall_mem_cons, ADDR_UB]
      exact ⟨a, b, c, by omega, by omega, f, g, by simp⟩
    have mwv : MemEqOutside _ u v := fun a ha => (mv a ha).trans
      (m2 a (by simp only [List.forall_mem_singleton]; have := ha (ADDR_UB, ADDR_UB + 0xb8) (by simp); unfold ADDR_UB at this; omega))
    have s3 := symRun_cold_sound bQ (bsAt 71 2 (by decide)) v pv (by simp [Result.obligsSafe, bQ.res, Oblig.allSafe])
    have r3 : RegsPreserved callerClob v (bQ.res.toState v) := SymState.regsPreserved rfl v _
    have m3 : ∀ a, (bQ.res.toState v).getMem a = v.getMem a := fun _ => rfl
    have p3 : (bQ.res.toState v).pc = if v.getReg .x10 == 0#64 then 0x303c#64 else 0x2fd4#64 := rfl
    have a16 : (bQ.res.toState v).getReg .x16 = v.getReg .x10 := rfl
    generalize bQ.res.toState v = v' at *
    have rsw : RegsPreserved (.x2 :: rdClob ++ [.x24]) s v' := (((r1.trans ru (c := .x2 :: rdClob ++ [.x24]) (by decide) (by decide)).trans r2 (fun _ h => h) (by decide)).trans rv
      (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide)
    have muv : MemEqOutside _ u v' := fun a ha => (m3 a).trans (mwv a ha)
    have v2 : v'.getReg .x2 = BitVec.ofNat 64 q := by rw [r3 _ (by decide), rv _ (by decide)]; exact w2
    have keep : ∀ x ∈ saves q s, v'.getMem (BitVec.ofNat 64 x.1) = x.2 ∧ q ≤ x.1 ∧ x.1 < q + 80 := fun x hx => by
      have hx' : q ≤ x.1 ∧ x.1 < q + 80 := by
        simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
      refine ⟨Eq.trans ?_ (v1 x hx), hx'⟩
      exact (getMem_frame muv (by omega) (out x.1 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))).trans
        (getMem_frame mu (by omega) (rdR_out (w := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
    have frame : ∀ {z : MachineState}, MemEqOutside [(0x1a40, 0x1a48), (0x2020, 0x2060), (mnodeA 0, mnodeA gd.pos.uLog)] v' z →
        MemEqOutside (outR s gd) s z := fun {z} hz a ha => by
      simp only [List.forall_mem_cons, stk, MS_STATE, ADDR_UB] at ha
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, _⟩ := ha
      rw [hz a (by simp only [List.forall_mem_cons]; exact ⟨b3, by omega, b5, by simp⟩),
        muv a (out a.toNat 0 b1 (by omega) b7 b9 b10 b11 (by omega)), mu a, m1 a (near a.toNat 0 (by omega))]
      exact rdR_out (n := a.toNat) (w := 0) b1 (by omega) b6 b8 b9 (by omega) (by omega)
        (by unfold slotA at *; omega) (by unfold slotA at *; omega)
    cases y with
    | none =>
      have hy : v.getReg .x10 = 0#64 := hy
      rw [hy] at p3 a16
      have s4 := symRun_cold_sound bF (bsAt 99 2 (by decide)) v' p3 (by simp [Result.obligsSafe, bF.res, Oblig.allSafe])
      have r4 : RegsPreserved callerClob v' (bF.res.toState v') := SymState.regsPreserved rfl v' _
      have m4 : ∀ a, (bF.res.toState v').getMem a = v'.getMem a := fun _ => rfl
      have a5 : (bF.res.toState v').getReg .x5 = BitVec.ofNat 64 (q + 80) := (congrArg (· + 80#64) v2).trans (bv_ofNat_add q 80)
      have p4 : (bF.res.toState v').pc = 0x3140#64 := rfl
      have b16 : (bF.res.toState v').getReg .x16 = 0#64 := a16
      generalize bF.res.toState v' = z at *
      obtain ⟨z', s5, p5, r5, m5, k5⟩ := runX_cold z p4 q s hq (by omega) (by omega) (by omega) ((r4 _ (by decide)).trans v2) a5 (fun x hx => (m4 _).trans (keep x hx).1)
        (rsw.trans r4 (fun _ h => h) (by decide))
      refine ⟨2 + 2 + 12, 2 + 2 + 12, z', by decide, (s3.trans s4).trans s5, fun hk' hc' _ hhc' =>
        ⟨⟨p5, r5, frame fun a _ => (m5 a).trans (m4 a)⟩, ?_, (k5 _ (by decide)).trans b16⟩⟩
      obtain ⟨kv1, kv2⟩ := kv
      simp only [Cost, ExecCost.add, hc20b, Nat.zero_add, Nat.add_zero] at kv1 kv2 ⊢; omega
    | some pa =>
      obtain ⟨p, a⟩ := pa
      obtain ⟨hy, hP, hW⟩ : v.getReg .x10 = 1#64 ∧ PairFAt v 0xb0000#64 gd.pos.uLog p ∧ WDigs v ((decodeHWotsTarget 0 cr a).getD []) (htL 0) := hy
      rw [hy] at p3
      obtain ⟨z, s4, p4, a5, b16, n1, n2, r4, m4, nc, hi, lo, np, im1, im2⟩ := runFound_cold v' p3 (gd := gd)
        (pair_same m3 hP) x.2.1 x.2.2 v2
        (by rw [r3 _ (by decide), rv _ (by decide)]; exact w18) (by rw [r3 _ (by decide), rv _ (by decide)]; exact w23)
      have far : ∀ n w, n + w < 0x1a40 ∨ 0x1a48 ≤ n → n + w < 0x2020 ∨ 0x2060 ≤ n → n + w < 0x30a0 ∨ 0x3160 ≤ n →
          ∀ x ∈ [((0x1a40 : Nat), (0x1a48 : Nat)), (0x2020, 0x2060), (mnodeA 0, mnodeA gd.pos.uLog)], n + w < x.1 ∨ x.2 ≤ n :=
        fun n w a b c => by simp only [List.forall_mem_cons, mnodeA]; exact ⟨a, b, by omega, by simp⟩
      obtain ⟨z', s5, p5, r5, m5, k5⟩ := runX_cold z p4 q s hq (by omega) (by omega) (by omega) ((r4 _ (by decide)).trans v2) a5
        (fun x hx => by
          obtain ⟨g1, g2, g3⟩ := keep x hx
          exact (getMem_frame m4 (by omega) (far x.1 0 (by omega) (by omega) (by omega))).trans g1)
        (rsw.trans r4 (fun _ h => h) (by decide))
      have sl : ∀ i < 47, i = 0 ∨ 3 ≤ i → ∀ nd, NodeAt u (BitVec.ofNat 64 (slotA i)) nd → NodeAt z' (BitVec.ofNat 64 (slotA i)) nd := fun i hi hslt nd h => by
        have hs : slotA i = 0x2000 + 32 * i := rfl
        exact NodeAt.same m5 (node_frame m4 (by omega) (far _ 16 (by omega) (by omega) (by omega))
          (node_frame muv (by omega) (out _ 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) h))
      have wz : WDigs z' ((decodeHWotsTarget 0 cr a).getD []) (htL 0) :=
        wdigs_frame (rs := []) (wdigs_frame (wdigs_frame (rs := []) hW (fun a _ => m3 a) fun _ _ _ => by simp) m4 fun n h1 h2 => far n 0 (by omega) (by omega) (by omega))
          (fun a _ => m5 a) fun _ _ _ => by simp
      refine ⟨_, _, z', (show 2 + (36 + 12 * gd.pos.uLog + 9) + 12 ≤ 140 by omega), (s3.trans s4).trans s5, fun hk' hc' _ hhc' =>
        ⟨⟨p5, r5, frame fun a ha => (m5 a).trans (m4 a ha)⟩, ?_,
        (k5 _ (by decide)).trans b16,
        ⟨(k5 _ (by decide)).trans n1.1, (k5 _ (by decide)).trans n1.2.1, (k5 _ (by decide)).trans n1.2.2⟩,
        ⟨(k5 _ (by decide)).trans n2.1, (k5 _ (by decide)).trans n2.2.1, (k5 _ (by decide)).trans n2.2.2⟩, ?_, wz, im1, im2⟩⟩
      · obtain ⟨kv1, kv2⟩ := kv
        have hbq : bQ.res.cycles = 2 := rfl
        simp only [Cost, ExecCost.add, hc20b, Nat.zero_add, Nat.add_zero, hbq] at kv1 kv2 ⊢; omega
      · refine ⟨sl 0 (by decide) (.inl rfl) _ (gu rfl), fun i hi' => ?_, fun k hk => NodeAt.same m5 (np k hk), (m5 _).trans nc⟩
        match i with
        | 0 => exact NodeAt.same m5 hi
        | 1 => exact NodeAt.same m5 lo
        | i + 2 =>
          rw [show 1 + (i + 2) = 3 + i by omega]
          exact sl (3 + i) (by omega) (.inr (by omega)) _ (du i (by rw [eEnd15]; omega)))
  refine h3.conseq (by
    have h15 : (14 : Nat) + 1 = 15 := rfl
    rw [h15]; omega) ?_
  rintro t o c ⟨u, x, c1, c2, ⟨c10, c11, _, hc10c, hc10b, _, ⟨_, k1⟩, _, rfl⟩, _, ⟨g1, k2, g2⟩, _, rfl⟩ _
  refine ⟨g1, ?_, g2⟩
  obtain ⟨k1a, k1b⟩ := k1
  obtain ⟨k2a, k2b⟩ := k2
  have h15 : (14 : Nat) + 1 = 15 := rfl
  simp only [Cost, ExecCost.add, hc10b, Nat.zero_add, h15] at k1a k1b k2a k2b ⊢
  constructor
  · have hmul : ORACLE_QUERY_RISCV_CYCLES * (c11.blocks + c2.blocks) =
        ORACLE_QUERY_RISCV_CYCLES * c11.blocks + ORACLE_QUERY_RISCV_CYCLES * c2.blocks := by ring
    rw [hmul]; omega
  · omega

end HybridBgsSign

end ShrincsGolfCandidate.S2769.Machine.FtsSignP
