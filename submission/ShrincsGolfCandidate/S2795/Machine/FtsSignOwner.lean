import ShrincsGolfCandidate.S2795.Machine.FtsSignRound

/-! # `bgs_build_owner` with sharp bounds

`buildOwner_spec` allows 13,000 steps and 260 compressions for every owner. For 7,232 owners that is too much for `bgsSign_spec`, so this file
repeats the last two steps of that proof and keeps what the parts of lane S1 give: 12,000 steps, and `ownB r` compressions in round `r`. -/

namespace ShrincsGolfCandidate.S2795.Machine.FtsSignP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

/-- Compressions of an owner of round `r`, at most. -/
def ownB (r : Nat) : Nat := if r = 0 then 256 else if r = 1 then 191 else if r < 14 then 115 else 155

section
open ShrincsGolfCandidate.S2795.Machine.FtsOwn

theorem ownB_ge : ∀ r < 15, leafB r + climbB r (roundL r) ≤ ownB r := by decide +kernel

variable {s : MachineState}

/-- `FtsOwn.owner_run` with the compressions of each round instead of 260; the proof is the same. -/
theorem owner_run_sharp {o : Own} (ok : o.Ok) {src : Nat} {tops : List (Node × Node)} {seed : BitVec 128} (hpc : s.pc = SG_PC_bgs_build_owner) (how : o.ow < 512) (hp : o.pos < 2 ^ 40)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 (o.F + 144)) (h10 : s.getReg .x10 = BitVec.ofNat 64 o.r) (h11 : s.getReg .x11 = BitVec.ofNat 64 o.ow)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 src) (h13 : s.getReg .x13 = if o.act then BitVec.ofNat 64 o.lf else -1) (h14 : s.getReg .x14 = BitVec.ofNat 64 o.dst)
    (hpos : s.getMem 0x10e0#64 = BitVec.ofNat 64 o.pos) (huLog : s.getMem 0x1118#64 = BitVec.ofNat 64 (4 + posSh o.pos)) (hrow : s.getMem (BitVec.ofNat 64 (0xfffdc0 + 8 * o.r)) = rowW o.r)
    (hdig : ∀ d < (caps o.r).length, s.getMem (BitVec.ofNat 64 (0x1240 + 8 * d)) = BitVec.ofNat 64 (o.ds.getD d 0)) (hseed : SkSeedInMem s seed)
    (hs8 : src % 8 = 0) (hlo : 0xa0000 ≤ src) (hhi : src + 0x8000 ≤ 0xb0000) (hdis : o.dst + ownLen o.r ≤ src ∨ src + 0x8000 ≤ o.dst)
    (ht : o.r ≠ 14 → ∀ x < 2 ^ roundL o.r, Nd s (src + 64 * child o.r o.ow x) (tops.getD (child o.r o.ow x) 0).1 ∧
      Nd s (src + 64 * child o.r o.ow x + 32) (tops.getD (child o.r o.ow x) 0).2) :
    Run s (ftsOwnerM seed o.pos o.r tops o.lf o.ds o.ow) 12000 (ownB o.r) (Done o s) := by
  have h1 := ok.r; have hF8 := ok.F8; have hF0 := ok.F0; have hF1 := ok.F1; have hd8 := ok.d8; have hd0 := ok.d0; have hd1 := ok.d1
  have hc4 : (caps o.r).length ≤ 4 := by unfold caps; split_ifs <;> decide
  have hL := shape o.r ok.r
  have hL16 : 2 ^ roundL o.r ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) hL.1
  -- entry
  obtain ⟨t1, s1, p1, a2, a8, a9, a18, a19, a3, a4, sv1, o1, m1⟩ := eA_run hpc hF8 (by omega) h2 h14
  have key1 : ∀ a, a + 8 ≤ 0x1000000 → (a < 0x200000 ∨ 0xfffb20 ≤ a) → t1.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha h => mem_nat m1 (by omega) (by simp; omega)
  obtain ⟨t2, s2, p2, b20, b21, r2, f2⟩ := eB_run (r := o.r) (ow := o.ow) (pos := o.pos) p1 hF8 hF0 hF1 h1 (by omega) hp a2 (a8.trans h10) (a9.trans h11)
    ((key1 0x10e0 (by decide) (by decide)).trans hpos) ((key1 _ (by omega) (by omega)).trans hrow)
  have m2 : MemEqOutside [(o.F, o.F + 144)] s t2 := fun a ha => by
    have ha := ha _ (List.mem_singleton.mpr rfl)
    simp only at ha
    exact (f2.2 a (by simp; omega)).trans (m1 a (by simp; omega))
  have key2 : ∀ a, a + 8 ≤ 0x1000000 → (a < 0x200000 ∨ 0xfffb20 ≤ a) → t2.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha h => mem_nat m2 (by omega) (by simp; omega)
  have sv2 : Saved s o.F t2 := fun q hq => by
    have hq' : q.1 < 112 := by revert q; decide
    exact (mem_nat f2.2 (by omega) (by simp; omega)).trans (sv1 q hq)
  have mk : ∀ u, Fr [.x21] [] t2 u → u.getReg .x21 = BitVec.ofNat 64 (roundL o.r) → Ctx o u := fun u hu h21 => by
    have hm : ∀ a, u.getMem a = t2.getMem a := fun a => hu.2 a (by simp)
    refine ⟨?_, ?_, ?_, (hu.1 _ (by decide)).trans b20, h21, ?_, (hm _).trans r2, ?_, fun d hd => ?_, (hm _).trans ((key2 0x1118 (by decide) (by decide)).trans huLog)⟩
    · rw [hu.1 _ (by decide), f2.1 _ (by decide)]; exact a2
    · rw [hu.1 _ (by decide), f2.1 _ (by decide)]; exact a8.trans h10
    · rw [hu.1 _ (by decide), f2.1 _ (by decide)]; exact a19.trans h13
    · rw [hm]; exact (mem_nat f2.2 (by omega) (by simp)).trans o1
    · rw [hm]; exact (key2 _ (by omega) (by omega)).trans hrow
    · rw [hm]; exact (key2 _ (by omega) (by omega)).trans (hdig d hd)
  have leaves : Run t2 (ftsLeavesM seed o.pos o.r o.ow tops (o.ds.getD 2 0)) 2100 (leafB o.r) (LeavesAt o t2) := by
    by_cases hr : o.r = 14
    · rw [if_pos hr] at p2
      have f3 : Fr [.x21] [] t2 (iZ.res.toState t2) := frR rfl rfl _
      refine (Run.steps (blk iZ (by decide) p2 trivial) (by decide) (leavesB (s := iZ.res.toState t2) (seed := seed) ok hr tops rfl (mk _ f3 (by rw [hL.2.2.1 hr]; rfl)) ?_)).mono (by decide) le_rfl
        fun t lv h => ⟨h.pc, h.ctx, h.x22, h.x23, (f3.weaken (by decide) (by simp [FtsOwn.Sub])).trans h.fr, h.arr, h.guard⟩
      exact ⟨(f3.2 _ (by simp)).trans ((key2 0x10 (by decide) (by decide)).trans hseed.1), (f3.2 _ (by simp)).trans ((key2 0x18 (by decide) (by decide)).trans hseed.2)⟩
    · rw [if_neg hr] at p2
      refine leavesA ok hr seed p2 (mk _ (Fr.refl _ _ _) (b21 hr)) how ((f2.1 _ (by decide)).trans (a9.trans h11)) ((f2.1 _ (by decide)).trans (a18.trans h12)) hs8 hlo hhi fun x hx => ?_
      have hch : child o.r o.ow x < 512 := Nat.mod_lt _ (by decide)
      exact ⟨(ht hr x hx).1.frame m2 (by omega) (by simp; omega), (ht hr x hx).2.frame m2 (by omega) (by simp; omega)⟩
  -- leaves, climb, return
  obtain ⟨d, hd⟩ : ∃ d, roundL o.r = d + 1 := ⟨roundL o.r - 1, by omega⟩
  have hcost := cost_all o.r h1
  unfold ftsOwnerM
  refine (Run.steps s1 le_rfl (Run.steps s2 le_rfl (Run.bind leaves (K' := climbK o.r (roundL o.r) + 23) (B' := climbB o.r (roundL o.r)) fun t3 lv h3 => ?_))).mono (by omega) (ownB_ge o.r h1) fun _ _ h => h
  have hcl := climb_run ok d (lv.map Prod.fst) t3 (by omega) h3.pc h3.ctx (by rw [← hd]; exact h3.x22) (by rw [h3.x23]; congr 1; omega)
    (by rw [← hd]; intro j hj; simp only [getD_fst]; exact h3.arr j hj)
  rw [← hd] at hcl
  refine Run.bind hcl (K' := 23) (B' := 0) fun t4 x h4 => ?_
  obtain ⟨p, hp5, a5, n5⟩ := h4.left
  have hslot : ∀ d < roundL o.r, 0x2020 ≤ o.slot d ∧ o.slot d + 32 ≤ 0x2600 := fun d hd => by have := (ok.slot_le hd).2.2; refine ⟨?_, this⟩; unfold Own.slot slotA; omega
  have hs0 := hslot 0 (by omega)
  have sl : slotA 0 = 0x2000 := rfl
  -- the saved registers are still there
  have key4 : ∀ a, o.F ≤ a → a < o.F + 120 → t4.getMem (BitVec.ofNat 64 a) = t2.getMem (BitVec.ofNat 64 a) := fun a ha ha' => by
    refine (mem_nat h4.fr.2 (by omega) fun r hr => ?_).trans (mem_nat h3.fr.2 (by omega) fun r hr => ?_)
    · simp only [climbW, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · right; simp only; omega
      · right; simp only; omega
      · left; simp only; omega
      · right; split <;> simp only <;> omega
      · right; split <;> simp only <;> omega
    · simp only [leafW, List.mem_cons, List.not_mem_nil, or_false] at hr
      right; rcases hr with rfl | rfl | rfl | rfl <;> (try split) <;> simp only <;> omega
  have sv4 : Saved s o.F t4 := fun q hq => by
    have hq' : q.1 < 112 := by revert q; decide
    exact (key4 _ (by omega) (by omega)).trans (sv2 q hq)
  have d24 : o.dst + 32 ≤ o.dst + ownLen o.r := by unfold ownLen; split <;> omega
  obtain ⟨t5, s5, p5, c2, c3, c4, cs, n6, m6⟩ := end_run h4.pc hF8 (by omega) hF0 (by rw [h4.fr.1 _ (by decide)]; exact h3.ctx.x2) a5 h4.x29 hp5 hd8
    (by unfold ownLen at d24; split at hd1 <;> omega) n5 sv4
  have keep : ∀ a nd, a + 24 ≤ 2 ^ 63 → (a + 24 ≤ o.dst ∨ o.dst + 24 ≤ a) → Nd t4 a nd → Nd t5 a nd := fun a nd h1 h2 h => h.frame m6 (by omega) (by simp; omega)
  refine Run.steps s5 le_rfl (Run.ret ⟨p5, fun r hr => ?_, ?_, n6, fun h => ?_, fun ha h => ?_, fun ha d hd => ?_⟩)
  · have e3 : t5.getReg .x3 = s.getReg .x3 := by rw [c3, h4.fr.1 _ (by decide), h3.fr.1 _ (by decide), f2.1 _ (by decide), a3]
    have e4 : t5.getReg .x4 = s.getReg .x4 := by rw [c4, h4.fr.1 _ (by decide), h3.fr.1 _ (by decide), f2.1 _ (by decide), a4]
    have hsv : ∀ r, r ∈ savedL.map Prod.snd → t5.getReg r = s.getReg r := fun r h => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h; exact cs q hq
    cases r <;> first | exact e3 | exact e4 | exact c2.trans h2.symm | exact hsv _ (by decide) | exact absurd (by decide) hr | rfl
  · refine (memW m2 ?_).trans ((memW h3.fr.2 (subL o)).trans ((memW h4.fr.2 (subC o)).trans (memW m6 ?_)))
    · simp [FtsOwn.Sub, ownW]
    · simp only [FtsOwn.Sub, List.mem_singleton, forall_eq]; exact ⟨(o.dst, o.dst + ownLen o.r), by simp [ownW], le_rfl, by simp only; omega⟩
  · exact keep _ _ (by split at hd1 <;> omega) (by omega) (h4.right h)
  · refine keep _ _ (by omega) (by omega) ((h3.guard ha h).frame h4.fr.2 (by omega) fun r hr => ?_)
    simp only [climbW, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · right; simp
    · left; simp
    · left; simp only; omega
    · rw [if_pos ha]; left; simp only; omega
    · split
      · right; decide
      · left; simp only; omega
  · have := hslot d hd
    exact keep _ _ (by omega) (by omega) (h4.eds ha d hd)

end

theorem ownerSharp : OwnerSpec 12000 ownB := by
  intro s hpc seed gd r ow src dst tops act hr how hro hgd hseed hds hbuf htops hsp hhi ha0 ha1 ha2 ha3 ha4
  have hr2 : RODATA_LO = 0xfffb20 := rfl
  obtain ⟨hs8, hs0, -⟩ := hsp
  have hU : gd.pos.U ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) (by unfold HTPos.uLog HTPos.sh shallow; split_ifs <;> decide)
  have hU0 : 1 ≤ gd.pos.U := Nat.one_le_two_pow
  have hn : nOwners gd.pos.U r ≤ 512 ∧ (r = 0 → nOwners gd.pos.U r ≤ 64) := by unfold nOwners; split_ifs <;> omega
  have hw : r < 15 → ∀ d, (gd.ch.digits r).getD d 0 ≤ cap r d := fun hr d => by
    rw [Choice.digits, dif_pos hr]
    have hk : (gd.ch.wd ⟨r, hr⟩).val < (words r).length := by rw [words_length r hr]; exact (gd.ch.wd ⟨r, hr⟩).isLt
    obtain ⟨_, _, h⟩ := words_spec r hr (digitsOf r (gd.ch.wd ⟨r, hr⟩).val) (by rw [digitsOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem hk)
    by_cases hd : d < (digitsOf r (gd.ch.wd ⟨r, hr⟩).val).length
    · exact h d hd
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact Nat.zero_le _
  have hst : topStep r = FtsOwn.ownLen r := rfl
  have hstep : topStep r = if r = 0 then 32 else 64 := rfl
  have hd1 : topStep r * ow + topStep r ≤ 0x8000 ∧ topStep r * ow % 8 = 0 := by rw [hstep]; split_ifs <;> omega
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 144 := ⟨(s.getReg .x2).toNat - 144, by omega⟩
  have h2 : s.getReg .x2 = BitVec.ofNat 64 (F + 144) := by rw [← hF]; simp
  let o : FtsOwn.Own := ⟨r, ow, gd.pos.nat, F, dst + topStep r * ow, gd.ch.leaf r, act, gd.ch.digits r⟩
  have ok : o.Ok := {
    r := hr, F8 := by change F % 8 = 0; omega, F0 := by change _ ≤ F; omega, F1 := by change F + 144 ≤ _; omega
    d8 := by change (dst + _) % 8 = 0; omega, d0 := by change _ ≤ dst + _; omega, d1 := by change dst + _ + topStep r ≤ _; omega
    lf := by change gd.ch.leaf r < 2 ^ roundL r; rw [Choice.leaf, dif_pos hr]; exact (gd.ch.lf ⟨r, hr⟩).isLt, ds := hw hr }
  have hrun := owner_run_sharp (o := o) (src := src) (tops := tops) (seed := seed) ok hpc (lt_of_lt_of_le how hn.1) (lt_trans gd.pos.nat_lt (by decide)) h2 ha0 ha1 ha2 ha3 ha4
    hgd.pos (by have h := hgd.uLog; rw [show ADDR_UINIT + 8#64 = 0x1118#64 by decide] at h; rw [h, HTPos.uLog, posSh_nat]) (by have h := hro (84 + r) (by omega); rw [show RODATA_LO + 8 * (84 + r) = 0xfffdc0 + 8 * r by omega] at h; exact h)
    (fun d hd => by have h := hds d hd; rw [bv_ofNat_add] at h; exact h) hseed (by omega) (by omega) (by omega) (by change dst + _ + topStep r ≤ _ ∨ _ ≤ dst + _; omega) (by
      intro hr14 x hx
      change r ≠ 14 at hr14; change x < 2 ^ roundL r at hx
      obtain ⟨hl, ht⟩ := htops.resolve_left hr14
      have hc : child r ow x < tops.length := by
        rw [hl, nOwners, if_neg (by omega)]
        have h5 : child r ow x < 512 := Nat.mod_lt _ (by decide)
        split_ifs with h
        · obtain rfl : r = 0 := by omega
          rw [nOwners, if_pos rfl] at how
          have hx : x < 16 := hx
          have h6 : child 0 ow x ≤ ow * 16 + x := Nat.mod_le _ _
          omega
        · exact h5
      exact ⟨FtsOwn.nd_iff.mp (ht _ hc).1, FtsOwn.nd_iff.mp (ht _ hc).2⟩)
  refine SimRun.conseq hrun le_rfl ?_
  rintro t x c ⟨h, hcy, hbl⟩ _
  refine ⟨⟨h.pc, h.regs, h.mem.mono fun a ha => ?_⟩, FtsOwn.nd_iff.mpr h.left, fun h0 => ?_, fun ha => ⟨fun h14 => FtsOwn.nd_iff.mpr (h.guard ha h14), fun d hd => FtsOwn.nd_iff.mpr (h.eds ha d hd)⟩, hcy, hbl⟩
  · have hE : FtsOwn.ownW o = [(0x1000, 0x1060), (0x4500, 0x4540), (0x5c200, 0x5c600), (dst + topStep r * ow, dst + topStep r * (ow + 1)), stk s 144] ++
        if act then edgeRange r else [] := by
      have e1 : stk s 144 = (F, F + 144) := by rw [stk, hF, Nat.add_sub_cancel]
      have e2 : dst + topStep r * (ow + 1) = dst + topStep r * ow + FtsOwn.ownLen r := by rw [Nat.mul_succ, hst, Nat.add_assoc]
      have e3 : slotA (1 + ftsEdgeOff r + roundL r) = slotA (1 + ftsEdgeOff r + 0) + 32 * roundL r := by unfold slotA; omega
      rw [e1, e2, edgeRange, e3]; rfl
    rw [hE]; exact ha
  · have h := h.right h0
    rw [FtsOwn.nd_iff]
    have e : dst + 64 * ow + 32 = o.dst + 32 := by change _ = dst + topStep r * ow + 32; rw [hstep, if_neg h0]
    rw [e]; exact h

end ShrincsGolfCandidate.S2795.Machine.FtsSignP
