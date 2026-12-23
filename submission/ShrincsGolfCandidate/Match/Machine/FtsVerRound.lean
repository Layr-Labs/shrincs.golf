-- Modified 2026-12-22 (Yukon, P6b / V-CLEAN + V-ECALL-64 + V-RODEC: verifier rank/div56/shift/ecall-tail tightening (ours) and placed Rodec startup suffix decoder (idea: jackylee0424, submission 01563469))
-- Modified 2026-12-21 (Yukon, P3v: verifier peepholes, SmMerge sharing, and modular residue/carry-add helper sharing; ours)
-- Modified 2026-12-19 (Yukon, RL: verifier relink, 14 nop words dropped and every jump across them re-encoded; ours): verify 9,640 -> 9,584 B, VF_OWN -18
-- Modified 2026-12-19 (Yukon, #8: the merge routine's three 192-bit adds share one copy and the packed root's two hash frames become a 2-turn loop, leaving holes at 0x1fc4 and 0x21e0; idea: RKursatV, submission 0ba8e4cd): cost constants (merge +6 per round, packed root +7)
-- Modified 2026-12-18 (Yukon, Q4 = P4 = W2a on PR 1018: tighter proved verify cycle bounds (FTS level/whole, HT tail, chain cover), proof only, programs unchanged; Yukon W2a port, from Yukon link W2a, after ty-perbole PR 1006, Sikloon-btc PR 1002, PiHiker PR 993 and matejbester PR 974).
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
-- Modified 2026-12-16 by PiHiker. Cycle proof adapted from @hashsmasher420, PR #979, 4553fa5f66d0 (Apache-2.0).
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.FtsVerLevel

namespace ShrincsGolfCandidate.S2769.Machine.FtsVerP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

variable {gd : GoodDigest} {p : ParsedSig}

shrincs_block d1 := symRun {} (cut 9 6) 0x15f0#64 40
shrincs_block d2 := symRun {} (cut 15 10) 0x1608#64 40
shrincs_block d3 := symRun {} (cut 25 4) 0x1630#64 40
shrincs_block d4 := symRun {} (cut 29 17) 0x1640#64 40
shrincs_block d5a := symRun {} (cut 46 1) 0x1684#64 40
shrincs_block d5b := symRun {} (cut 47 1) 0x1688#64 40
shrincs_block d6 := symRun {} (cut 48 13) 0x168c#64 40
shrincs_block d8 := symRun {} (cut 63 1) 0x16c8#64 40
shrincs_block d9 := symRun {} (cut 64 1) 0x16cc#64 40
shrincs_block d10 := symRun {} (cut 150 2) 0x1824#64 40

structure Rh (e : Env gd p) (r : Nat) (t : Node × Node) (s : MachineState) : Prop where
  fr : Fr e s
  pc : s.pc = 0x15f0#64
  x9 : s.getReg .x9 = BitVec.ofNat 64 r
  fst : r ≠ 14 → NodeRegs s .x18 .x19 .x20 t.1
  snd : r ≠ 14 → NodeRegs s .x25 .x26 .x27 t.2

structure Ru (e : Env gd p) (r : Nat) (t : Node × Node) (s : MachineState) : Prop where
  fr : Fr e s
  x9 : s.getReg .x9 = BitVec.ofNat 64 r
  x21 : r ≠ 14 → s.getReg .x21 = BitVec.ofNat 64 (roundL r)
  x23 : s.getReg .x23 = BitVec.ofNat 64 (gd.ch.leaf r)
  rnd : s.getMem (e.sp + 104#64) = BitVec.ofNat 64 (Survive.roundCap gd.pos.U (gd.owner r) r)
  digs : FDigs s r (gd.ch.digitsAt gd.pos.U r)
  fst : r ≠ 14 → NodeRegs s .x18 .x19 .x20 t.1
  snd : r ≠ 14 → NodeRegs s .x25 .x26 .x27 t.2

theorem nodeKeep {s t : MachineState} {c : List Reg} (hr : RegsPreserved c s t) {a b d : Reg} {nd : Node} (h : NodeRegs s a b d nd)
    (hc : ∀ r ∈ [a, b, d], r ∉ c) : NodeRegs t a b d nd :=
  ⟨(hr _ (hc _ (by simp))).trans h.1, (hr _ (hc _ (by simp))).trans h.2.1, (hr _ (hc _ (by simp))).trans h.2.2⟩

theorem Fr.ro {e : Env gd p} {s : MachineState} (h : Fr e s) : Survive.RodataAt s := by
  apply Survive.VerifyTopP.ro_keep e.ro
  intro a ha
  obtain ⟨rng,hr,hl,hh⟩ := ha
  simp only [Survive.VerifyTopP.roR, List.mem_singleton] at hr
  subst rng
  have := e.hi
  apply h.mem
  intro t ht
  simp only [Env.rg, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> simp only [Survive.RO_FOLD_ODD] at * <;> omega

theorem Fr.levels {e : Env gd p} {s : MachineState} (h : Fr e s) {r : Nat} (hr : r < 14) :
    LoadKind.fromWord .bu (s.getMem (BitVec.ofNat 64 (RO_RND + 8 * r))) 4 = BitVec.ofNat 64 (roundL r) := by
  by_cases h1 : r = 1
  · subst r
    have mem := h.ro.section (List.mem_of_getElem? (l := Survive.dataSections) (i := 18) rfl)
    rw [show (BitVec.ofNat 64 (RO_RND + 8*1)) = BitVec.ofNat 64 (Survive.RO_META + 8*90) by rfl,
      mem 90 (by decide +kernel)]
    rfl
  · have hb := h.rndByte (r := r) (d := 4) (by omega) (by decide)
    simp only [Survive.roundCap, if_neg h1, Survive.roundField, show ¬ 4 < 4 by decide, if_false, if_true,
      CodeW.capsAt] at hb
    have eq : (CodeW.caps r).length = roundL r := (by decide : ∀ i < 14, (CodeW.caps i).length = roundL i) r hr
    rw [eq] at hb
    exact hb

theorem roundA {e : Env gd p} {r : Nat} {q : Node × Node} {s : MachineState} (h : Rh e r q s) (hr : r < 15) :
    ∃ t k c, k ≤ 54 ∧ c ≤ 54 ∧ Steps Survive.verifyImage s k c t ∧ Ru e r q t ∧ t.pc = 0x1630#64 ∧ t.getReg .x22 = BitVec.ofNat 64 (gd.owner r) := by
  have hlo := e.lo
  have ear : ∀ k, (BitVec.ofNat 64 r) <<< 3 + BitVec.ofNat 64 k = BitVec.ofNat 64 (k + 8 * r) := fun k => by
    rw [bv_shl_ofNat_eq _ 3 (by decide) (by omega), bv_ofNat_add]; congr 1; omega
  have st1 := blk 9 6 d1 rfl (by decide) s h.pc (by
    simp only [Result.obligs, d1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.fr.x2]; exact e.slotOk (k := 104) (by omega) (by omega))
  set u := d1.res.toState s with hu
  have ur : RegsPreserved [.x5, .x6, .x10] s u := resRegs rfl s
  have u5 : u.getReg .x5 = BitVec.ofNat 64 (RO_RND + 8 * r) := by
    simp only [hu, Result.toState_getReg, d1.res, RegFile.get, E.eval, BinOp.eval, h.x9, BitVec.reduceToNat, Nat.reduceMod]; exact ear RO_RND
  have u6 : u.getReg .x6 = BitVec.ofNat 64 (8 * r) := by
    simp only [hu, Result.toState_getReg, d1.res, RegFile.get, E.eval, BinOp.eval, h.x9, BitVec.reduceToNat, Nat.reduceMod]
    rw [bv_shl_ofNat_eq _ 3 (by decide) (by omega)]; congr 1; omega
  have s104 : (e.sp + 104#64).toNat = e.sp.toNat + 104 := e.slot (k := 104) (by omega)
  have uo : ∀ b : Word, (b.toNat < e.sp.toNat + 104 ∨ e.sp.toNat + 112 ≤ b.toNat) → u.getMem b = s.getMem b := fun b hb => by
    rw [hu, Result.toState_getMem]
    refine memEval_eq_of_ne _ _ _ fun kv hkv => ?_
    simp only [d1.res, List.mem_singleton] at hkv
    subst hkv
    simp only [Addr.eval, E.eval, h.fr.x2]
    intro hh
    have hh := congrArg BitVec.toNat hh
    omega
  have urnd : u.getMem (e.sp + 104#64) = BitVec.ofNat 64 (RO_RND + 8 * r) := by
    rw [← u5]
    simp only [hu, Result.toState_getMem, Result.toState_getReg, d1.res, memEval, Addr.eval, E.eval, RegFile.get, h.fr.x2, if_true]
  have hFu : Fr e u := by
    refine ⟨(ur _ (by decide)).trans h.fr.x2, (ur _ (by decide)).trans h.fr.x8, ?_, ?_, h.fr.gp.trans ur (fun _ h => h) (by decide)⟩
    · intro b hb
      have := hb (e.sp.toNat, e.sp.toNat + 144) (by simp [Env.rg])
      rw [uo b (by simp only at this; omega)]; exact h.fr.mem b hb
    · rw [uo _ (by omega)]; exact h.fr.ra
  have upc : u.pc = 0x1608#64 := rfl
  clear_value u
  have g : ∀ a, 0x1400 ≤ a → a < 0x1578 → u.getMem (BitVec.ofNat 64 a) = e.s0.getMem (BitVec.ofNat 64 a) := fun a h1 h2 => hFu.get a (by omega)
  have l1 : u.getMem (BitVec.ofNat 64 (8 * r) + 5120#64) = BitVec.ofNat 64 (gd.ch.leaf r) := by
    rw [← e.dg.leaves r hr, show (5120#64 : Word) = BitVec.ofNat 64 5120 from rfl, bv_ofNat_add, g _ (by omega) (by omega), bv_ofNat_add]; congr 2; omega
  have l2 : u.getMem (BitVec.ofNat 64 (8 * r) + 5248#64) = BitVec.ofNat 64 (gd.owner r) := by
    rw [← e.dg.owners r hr, show (5248#64 : Word) = BitVec.ofNat 64 5248 from rfl, bv_ofNat_add, g _ (by omega) (by omega), bv_ofNat_add]; congr 2; omega
  have l3 : u.getMem (BitVec.ofNat 64 (8 * r) + 5376#64) = BitVec.ofNat 64 ((gd.ch.wd ⟨r, hr⟩).val) := by
    rw [← e.dg.words ⟨r, hr⟩, show (5376#64 : Word) = BitVec.ofNat 64 5376 from rfl, bv_ofNat_add, g _ (by omega) (by omega), bv_ofNat_add]
    congr 2; simp only; omega
  have hob2 : d2.res.obligs u := by
    simp only [Result.obligs, d2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u5, u6]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (bv_ofNat_add (8 * r) 5376).symm ▸ valid8 (by omega) (by unfold MEMORY_BYTES; omega)
    · exact (bv_ofNat_add (8 * r) 5248).symm ▸ valid8 (by omega) (by unfold MEMORY_BYTES; omega)
    · exact (bv_ofNat_add (8 * r) 5120).symm ▸ valid8 (by omega) (by unfold MEMORY_BYTES; omega)
    · rw [bv_ofNat_toNat_of_lt (by unfold RO_RND; omega)]; unfold RO_RND; omega
    · rw [bv_ofNat_add]
      exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by unfold RO_RND; omega)]; unfold RO_RND MEMORY_BYTES; omega) (Nat.mod_one _)
  have st2 := blk 15 10 d2 rfl (by decide) u upc hob2
  set v := d2.res.toState u with hv
  have vr : RegsPreserved [.x1, .x5, .x11, .x12, .x21, .x22, .x23] u v := resRegs rfl u
  have vm : ∀ a, v.getMem a = u.getMem a := resMem rfl u
  have vpc : v.pc = Survive.VF_PC_rank_lookup := rfl
  have v1 : v.getReg .x1 = 0x1630#64 := by simp only [hv, Result.toState_getReg, d2.res, RegFile.get, E.eval]
  have v11 : v.getReg .x11 = BitVec.ofNat 64 ((gd.ch.wd ⟨r, hr⟩).val) := by
    simp only [hv, Result.toState_getReg, d2.res, RegFile.get, E.eval, BinOp.eval, u6, l3]
  have v12 : v.getReg .x12 = ADDR_BGS_DIGS := by simp only [hv, Result.toState_getReg, d2.res, RegFile.get, E.eval]
  have v22 : v.getReg .x22 = BitVec.ofNat 64 (gd.owner r) := by simp only [hv, Result.toState_getReg, d2.res, RegFile.get, E.eval, BinOp.eval, u6, l2]
  have v23 : v.getReg .x23 = BitVec.ofNat 64 (gd.ch.leaf r) := by simp only [hv, Result.toState_getReg, d2.res, RegFile.get, E.eval, BinOp.eval, u6, l1]
  have v21 : r ≠ 14 → v.getReg .x21 = BitVec.ofNat 64 (roundL r) := fun hr14 => by
    simp only [hv, Result.toState_getReg, d2.res, RegFile.get, E.eval, UnOp.eval, u5]
    exact hFu.levels (by omega)
  have hFv : Fr e v := hFu.step vr (memAll vm) (by decide)
  have vrnd := (vm _).trans urnd
  have v9 := ((vr .x9 (by decide)).trans (ur .x9 (by decide))).trans h.x9
  have vf : r ≠ 14 → NodeRegs v .x18 .x19 .x20 q.1 := fun h14 => nodeKeep vr (nodeKeep ur (h.fst h14) (by decide)) (by decide)
  have vs : r ≠ 14 → NodeRegs v .x25 .x26 .x27 q.2 := fun h14 => nodeKeep vr (nodeKeep ur (h.snd h14) (by decide)) (by decide)
  clear_value v
  have sp := hFv.x2
  have stk : StackOK v 0 := by
    rw [StackOK, sp]
    exact ⟨e.al, e.lo, by have := e.hi; unfold Survive.RO_FOLD_ODD at this; unfold MEMORY_BYTES; omega⟩
  have lg : v.getMem 0x1118#64 = BitVec.ofNat 64 gd.pos.uLog := (hFv.get 0x1118 (by omega)).trans e.dg.uLog
  obtain ⟨t, n, hn, st3, ⟨tpc, tr, tm⟩, td, saved⟩ :=
    Survive.rankLookup_digest v gd ⟨r, hr⟩ vpc hFv.ro v9 v22 lg v11 v12 stk
      (by rw [sp]; have := e.hi; omega) (fun _ => by rw [sp]; exact vrnd)
  rw [sp] at tm saved
  have hf : Fr e t := by
    refine ⟨(tr _ (by decide)).trans sp, (tr _ (by decide)).trans hFv.x8, ?_, ?_,
      hFv.gp.trans tr (fun _ h => h) (by decide)⟩
    · intro a ha
      have ha' := ha (e.sp.toNat,e.sp.toNat+144) (by simp [Env.rg])
      refine (tm a ?_).trans (hFv.mem a ha)
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact ha _ (by simp [Env.rg])
      · simp only at ha' ⊢; omega
    · refine (tm _ ?_).trans hFv.ra
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> simp only <;> omega
  have e1 : d1.res.steps = 6 ∧ d1.res.cycles = 6 ∧ d2.res.steps = 10 ∧ d2.res.cycles = 10 := ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨t, _, _, ?_, ?_, (st1.trans st2).trans st3, ⟨hf, (tr _ (by decide)).trans v9,
    fun h14 => (tr _ (by decide)).trans (v21 h14), (tr _ (by decide)).trans v23,
    saved, td, fun h14 => nodeKeep tr (vf h14) (by decide),
    fun h14 => nodeKeep tr (vs h14) (by decide)⟩, by rw [tpc, v1]; rfl, (tr _ (by decide)).trans v22⟩
  · omega
  · omega

def botM (gd : GoodDigest) (p : ParsedSig) (r : Nat) (t : Node × Node) : OracleComp HashSpec Node :=
  if r = 14 then ftsChainM gd.pos.nat 14 (gd.owner 14) 2 (gd.ch.leaf r) (CodeW.cap 14 2 - (gd.ch.digitsAt gd.pos.U r).getD 2 0) ((gd.ch.digitsAt gd.pos.U r).getD 2 0) p.guard
  else ftsVerifyMergeM gd.pos.U gd.pos.nat r (gd.owner r) (gd.ch.leaf r) t

theorem rounds_succ (r : Nat) (t : Node × Node) : ftsVerifyRoundsM gd p (r + 1) t = (botM gd p r t >>= fun nd =>
    ftsVerifyClimbM gd.pos.U gd.pos.nat r (gd.owner r) (p.non 4) (gd.ch.digitsAt gd.pos.U r) (fun d => p.chainLike (1 + ftsEdgeOff r + d)) (roundL r) (gd.ch.leaf r) nd >>=
      ftsVerifyRoundsM gd p r) := by
  rw [ftsVerifyRoundsM, botM]
  by_cases h : r = 14
  · simp only [if_pos h]
  · simp only [if_neg h]

def botN (r : Nat) (ds : List Nat) : Nat := if r = 14 then ds.getD 2 0 else 1

theorem roundC {e : Env gd p} {r : Nat} {nd : Node} {s : MachineState} (h : Lv e r s) (hpc : s.pc = 0x16cc#64)
    (h23 : s.getReg .x23 = BitVec.ofNat 64 (gd.ch.leaf r)) (hn : NodeRegs s .x18 .x19 .x20 nd) :
    ∃ t, Steps Survive.verifyImage s 1 1 t ∧ Hd e r (roundL r - 1) (gd.ch.leaf r) nd t := by
  have st := blk 64 1 d9 rfl (by decide) s hpc (by simp [Result.obligs, d9.res, Oblig.all])
  have tr : RegsPreserved [.x25] s (d9.res.toState s) := resRegs rfl s
  refine ⟨_, st, h.step tr (memAll (resMem rfl s)) (by decide), rfl, ?_, (tr _ (by decide)).trans h23, nodeKeep tr hn (by decide)⟩
  rw [Nat.sub_self]
  simp only [Result.toState_getReg, d9.res, RegFile.get, E.eval]

theorem roundB (MG : MergeSpec) {e : Env gd p} {r : Nat} {q : Node × Node} {s : MachineState} (h : Ru e r q s) (hr : r < 15) (hpc : s.pc = 0x1630#64)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 (gd.owner r)) :
    Sim s (botM gd p r q) (if r = 14 then 55 + 21 * botN r (gd.ch.digitsAt gd.pos.U r) else 329) (botN r (gd.ch.digitsAt gd.pos.U r) + 1) (fun t nd => Hd e r (roundL r - 1) (gd.ch.leaf r) nd t) := by
  have hlf : gd.ch.leaf r < 4096 := lt_of_lt_of_le (leaf_lt gd hr) ((Nat.pow_le_pow_right (by decide) (roundL_le r).2).trans (by decide))
  have st1 := blk 25 4 d3 rfl (by decide) s hpc (by simp [Result.obligs, d3.res, Oblig.all])
  set u := d3.res.toState s with hu
  have ur : RegsPreserved [.x5, .x7, .x24] s u := resRegs rfl s
  have um : ∀ a, u.getMem a = s.getMem a := resMem rfl s
  have u24 : u.getReg .x24 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 (gd.owner r)) := by
    simp only [hu, Result.toState_getReg, d3.res, RegFile.get, E.eval, BinOp.eval, h.fr.x8, h22, BitVec.reduceToNat, Nat.reduceMod]
    exact word1 _ _ (lt_trans (posNat_lt gd.pos) (by decide)) (lt_trans (owner_lt gd r) (by decide))
  have upc : u.pc = if r = 14 then 0x1640#64 else 0x168c#64 := by
    simp only [hu, Result.toState_pc, d3.res, E.eval, CmpOp.eval, h.x9]
    clear * - hr; revert r; decide
  have hFu : Fr e u := h.fr.step ur (memAll um) (by decide)
  have u9 := (ur .x9 (by decide)).trans h.x9
  have u23 := (ur .x23 (by decide)).trans h.x23
  have u21 := fun h14 => (ur .x21 (by decide)).trans (h.x21 h14)
  have uf := fun h14 => nodeKeep ur (h.fst h14) (by decide)
  have us := fun h14 => nodeKeep ur (h.snd h14) (by decide)
  have urnd := (um _).trans h.rnd
  have ud : FDigs u r (gd.ch.digitsAt gd.pos.U r) := fun d hd => (um _).trans (h.digs d hd)
  clear_value u
  by_cases h14 : r = 14
  · subst h14
    rw [if_pos rfl] at upc
    simp only [botM, botN, if_true]
    have hdg : (gd.ch.digitsAt gd.pos.U 14).getD 2 0 ≤ CodeW.cap 14 2 := digit_le gd (r := 14) (d := 2) (by decide) (by decide)
    have hc2 : CodeW.cap 14 2 = 17 := rfl
    have hm2 := ud 2 (by decide)
    set dg := (gd.ch.digitsAt gd.pos.U 14).getD 2 0 with hdgd
    have hg := e.sig.chains 0 (by decide)
    have g0 : u.getMem 8192#64 = nodeLo0 p.guard := (hFu.get 8192 (by omega)).trans hg.1
    have g1 : u.getMem 8200#64 = nodeLo1 p.guard := (hFu.get 8200 (by omega)).trans hg.2.1
    have g2 : u.getMem 8208#64 = BitVec.ofNat 64 (nodeHiBit p.guard) := (hFu.get 8208 (by omega)).trans hg.2.2
    have hm2' : u.getMem 4688#64 = BitVec.ofNat 64 dg := hm2
    have st2 := blk 29 17 d4 rfl (by decide) u upc (by simp [Result.obligs, d4.res, Oblig.all])
    set v := d4.res.toState u with hv
    have vr : RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x21] u v := resRegs rfl u
    have vm : ∀ a, v.getMem a = u.getMem a := resMem rfl u
    have vpc : v.pc = Survive.VF_PC_run_chain := rfl
    have v1 : v.getReg .x1 = 0x1684#64 := by simp only [hv, Result.toState_getReg, d4.res, RegFile.get, E.eval]
    have v21 : v.getReg .x21 = BitVec.ofNat 64 (roundL 14) := by simp only [hv, Result.toState_getReg, d4.res, RegFile.get, E.eval]; rfl
    have vn : NodeRegs v .x10 .x11 .x12 p.guard := by
      refine ⟨?_, ?_, ?_⟩ <;> simp only [hv, Result.toState_getReg, d4.res, RegFile.get, E.eval, g0, g1, g2]
    have v13 : v.getReg .x13 = packHdr0 0 KIND_BGS_GUARD 14 (gd.ch.leaf 14) 2 0 0 := by
      simp only [hv, Result.toState_getReg, d4.res, RegFile.get, E.eval, BinOp.eval, u23, BitVec.reduceToNat, Nat.reduceMod]; exact hdrLast _ hlf
    have v14 := (show v.getReg .x14 = u.getReg .x24 by simp only [hv, Result.toState_getReg, d4.res, RegFile.get, E.eval]).trans u24
    have v15 : v.getReg .x15 = BitVec.ofNat 64 (CodeW.cap 14 2 - dg) := by
      simp only [hv, Result.toState_getReg, d4.res, RegFile.get, E.eval, BinOp.eval, hm2']; exact bv_ofNat_sub (a := 17) (by omega) (by omega)
    have v16 : v.getReg .x16 = BitVec.ofNat 64 dg := by simp only [hv, Result.toState_getReg, d4.res, RegFile.get, E.eval, hm2']
    have v17 : v.getReg .x17 = if decide (14 = 14 ∧ 2 = 2) then 1#64 else 0#64 := by
      simp only [hv, Result.toState_getReg, d4.res, RegFile.get, E.eval]; rfl
    have hLv : Lv e 14 v := ⟨hFu.step vr (memAll vm) (by decide), (vr _ (by decide)).trans u9, (vr _ (by decide)).trans u24, v21, (vm _).trans urnd,
      fun d hd => (vm _).trans (ud d hd)⟩
    have v23 := (vr .x23 (by decide)).trans u23
    clear_value v
    refine Sim.mono (K := 4 + (17 + ((27 + 21 * dg) + (6 + (1 + 0))))) (B := dg + 0) ?_ (by omega) (by omega) (fun _ _ h => h)
    refine Sim.steps st1 4 (by decide) (by decide) (Sim.steps st2 17 (by decide) (by decide) ?_)
    rw [← bind_pure (ftsChainM _ _ _ _ _ _ _ _)]
    refine Sim.bind (chainCall v vpc gd.pos.nat 14 (gd.owner 14) 2 _ (CodeW.cap 14 2 - dg) dg p.guard (by omega) vn v13 v14 v15 v16 v17) ?_
    rintro w nd ⟨wpc, wn, wr, wm⟩
    rw [v1] at wpc
    have hLw := hLv.step wr wm (by decide)
    have w23 := (wr .x23 (by decide)).trans v23
    have st3a := blk 46 1 d5a rfl (by decide) w (wpc.trans rfl) (by simp [Result.obligs, d5a.res, Oblig.all])
    set w1 := d5a.res.toState w
    have w1r : RegsPreserved [.x3] w w1 := resRegs rfl w
    have st3m := blk 215 4 mv18Blk rfl (by decide) w1 rfl trivial
    set w2 := mv18Blk.res.toState w1
    have w2r : RegsPreserved [.x18, .x19, .x20] w1 w2 := resRegs rfl w1
    have w2pc : w2.pc = 0x1688#64 := by change w1.getReg .x3 &&& ~~~1#64 = _; rw [show w1.getReg .x3 = 0x1688#64 from rfl]; decide
    have st3b := blk 47 1 d5b rfl (by decide) w2 w2pc (by simp [Result.obligs, d5b.res, Oblig.all])
    have xr : RegsPreserved [.x3, .x18, .x19, .x20] w (d5b.res.toState w2) :=
      (w1r.trans (c := [.x3, .x18, .x19, .x20]) w2r (by decide) (by decide)).trans (resRegs rfl w2 : RegsPreserved [] w2 _) (by decide) (by decide)
    obtain ⟨y, st4, hy⟩ := roundC (hLw.step xr (memAll (resMem rfl w2)) (by decide)) rfl ((xr _ (by decide)).trans w23) (nd := nd)
      ⟨wn.1, wn.2.1, wn.2.2⟩
    exact Sim.steps ((st3a.trans st3m).trans st3b) 6 (by decide) (by decide) (Sim.steps st4 1 le_rfl le_rfl (Sim.pure hy))
  · rw [if_neg h14] at upc
    simp only [botM, botN, if_neg h14]
    have uf := uf h14
    have us := us h14
    have st2 := blk 48 13 d6 rfl (by decide) u upc (by simp [Result.obligs, d6.res, Oblig.all])
    set v := d6.res.toState u with hv
    have vr : RegsPreserved [.x1, .x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] u v := resRegs rfl u
    have vm : ∀ a, v.getMem a = u.getMem a := resMem rfl u
    have vpc : v.pc = 0x1f28#64 := rfl
    have v22 := (vr .x22 (by decide)).trans ((ur _ (by decide)).trans h22)
    have v10 : v.getReg .x10 = packHdr0 0 KIND_BGS_LEAF r (gd.ch.leaf r) 0 0 0 := by
      simp only [hv, Result.toState_getReg, d6.res, RegFile.get, E.eval, BinOp.eval, u9, u23, BitVec.reduceToNat, Nat.reduceMod]
      exact hdrLeaf r _ (by omega) hlf
    have v11 := (show v.getReg .x11 = u.getReg .x24 by simp only [hv, Result.toState_getReg, d6.res, RegFile.get, E.eval]).trans u24
    have vl : NodeRegs v .x12 .x13 .x14 q.1 := by
      refine ⟨?_, ?_, ?_⟩ <;> simp only [hv, Result.toState_getReg, d6.res, RegFile.get, E.eval, uf.1, uf.2.1, uf.2.2]
    have vr' : NodeRegs v .x15 .x16 .x17 q.2 := by
      refine ⟨?_, ?_, ?_⟩ <;> simp only [hv, Result.toState_getReg, d6.res, RegFile.get, E.eval, us.1, us.2.1, us.2.2]
    have hLv : Lv e r v := ⟨hFu.step vr (memAll vm) (by decide), (vr _ (by decide)).trans u9, (vr _ (by decide)).trans u24,
      (vr _ (by decide)).trans (u21 h14), (vm _).trans urnd, fun d hd => (vm _).trans (ud d hd)⟩
    have v23 := (vr .x23 (by decide)).trans u23
    clear_value v
    refine Sim.mono (K := 4 + (13 + (306 + (5 + (1 + 0))))) (B := 2 + 0) ?_ (by decide) le_rfl (fun _ _ h => h)
    refine Sim.steps st1 4 (by decide) (by decide) (Sim.steps st2 13 (by decide) (by decide) ?_)
    rw [← bind_pure (ftsVerifyMergeM _ _ _ _ _ _)]
    refine Sim.bind (MG e r q v (by omega) vpc hLv v23 v10 vl vr' v11 v22) ?_
    rintro y nd ⟨yl,leaf,ypc,yn⟩
    have st5a := blk 63 1 d8 rfl (by decide) y ypc (by simp [Result.obligs, d8.res, Oblig.all])
    set y1 := d8.res.toState y
    have y1r : RegsPreserved [.x3] y y1 := resRegs rfl y
    have st5m := blk 215 4 mv18Blk rfl (by decide) y1 rfl trivial
    set y2 := mv18Blk.res.toState y1
    have y2r : RegsPreserved [.x18, .x19, .x20] y1 y2 := resRegs rfl y1
    have y2pc : y2.pc = 0x16cc#64 := by change y1.getReg .x3 &&& ~~~1#64 = _; rw [show y1.getReg .x3 = 0x16cc#64 from rfl]; decide
    have zr : RegsPreserved [.x3, .x18, .x19, .x20] y y2 :=
      y1r.trans (c := [.x3, .x18, .x19, .x20]) y2r (by decide) (by decide)
    obtain ⟨t, st6, ht⟩ := roundC (yl.step zr (memAll fun _ => rfl) (by decide)) y2pc
      ((zr _ (by decide)).trans leaf) (nd := nd)
      (by refine ⟨yn.1, yn.2.1, yn.2.2⟩)
    exact Sim.steps (st5a.trans st5m) 5 (by decide) (by decide) (Sim.steps st6 1 le_rfl le_rfl (Sim.pure ht))

def rndK (r : Nat) : Nat :=
  if r = 0 then 1805 else if r = 1 then 1784 else if r < 14 then 1549 else 1229

private theorem list_sum3 (xs : List Nat) (h3 : xs.length = 3) :
    xs.getD 0 0 + xs.getD 1 0 + xs.getD 2 0 = xs.sum := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | xs'⟩⟩⟩ <;> simp at h3
  simp [List.getD]; omega

private theorem list_sum4 {xs : List Nat} (h4 : xs.length = 4) :
    xs.getD 0 0 + xs.getD 1 0 + xs.getD 2 0 + xs.getD 3 0 = xs.sum := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | xs'⟩⟩⟩⟩ <;> simp at h4
  simp [List.getD]; omega

theorem wk_bot_exact (gd : GoodDigest) (r : Nat) (hr : r < 15) :
    wk gd r (gd.ch.digitsAt gd.pos.U r) (roundL r) +
      (if r = 14 then (gd.ch.digitsAt gd.pos.U r).getD 2 0 else 0) ≤
    (if r = 0 then 34 else if r = 1 then 33 else if r < 14 then 31 else 38) ∧
    wk gd r (gd.ch.digitsAt gd.pos.U r) (roundL r) + botN r (gd.ch.digitsAt gd.pos.U r) ≤ 39 := by
  obtain ⟨hlen, hsum, _⟩ := (CodeW.wordsAt_ok gd.pos.U (gd.owner r) r hr).2 _ (digits_mem gd hr)
  by_cases h0 : r = 0
  · subst h0
    have hl : roundL 0 = 4 := rfl
    have hc : (CodeW.capsAt gd.pos.U (gd.owner 0) 0) = [4, 6, 8, 8] := rfl
    have h4 : (gd.ch.digitsAt gd.pos.U 0).length = 4 := by rw [hlen, hc]; rfl
    have hs4 := list_sum4 h4
    rw [hsum] at hs4
    have hcs : ([4, 6, 8, 8] : List Nat).getD 0 0 + ([4, 6, 8, 8] : List Nat).getD 1 0 +
        ([4, 6, 8, 8] : List Nat).getD 2 0 + ([4, 6, 8, 8] : List Nat).getD 3 0 = 26 := by decide
    simp only [wk, hl, botN, if_true, show (0 : Nat) ≠ 14 by decide, if_false,
      CodeW.capAt, hc, show CodeW.roundE 0 = 8 from rfl] at hs4 ⊢
    omega
  · by_cases h1 : r = 1
    · subst h1
      have hl : roundL 1 = 4 := rfl
      have h4 : (gd.ch.digitsAt gd.pos.U 1).length = 4 := by
        rw [hlen]; simp only [CodeW.capsAt, if_true]; split_ifs <;> rfl
      have hs4 := list_sum4 h4
      rw [hsum] at hs4
      have hcSum : CodeW.capAt gd.pos.U (gd.owner 1) 1 0 + CodeW.capAt gd.pos.U (gd.owner 1) 1 1 +
          CodeW.capAt gd.pos.U (gd.owner 1) 1 2 + CodeW.capAt gd.pos.U (gd.owner 1) 1 3 ≤ 24 := by
        simp only [CodeW.capAt, CodeW.capsAt, if_true]
        split_ifs <;> decide
      simp only [wk, hl, botN, show (1 : Nat) ≠ 0 by decide, if_true, show (1 : Nat) ≠ 14 by decide,
        if_false, show CodeW.roundE 1 = 9 from rfl] at hs4 ⊢
      omega
    · by_cases h14 : r < 14
      · have hl : roundL r = 3 := by simp [roundL, show ¬ r < 2 by omega, h14]
        have hc : CodeW.capsAt gd.pos.U (gd.owner r) r = [8, 8, 6] := by
          simp [CodeW.capsAt, h1, CodeW.caps, h0, h14]
        have h3 : (gd.ch.digitsAt gd.pos.U r).length = 3 := by rw [hlen, hc]; rfl
        have hs3 := list_sum3 _ h3
        rw [hsum] at hs3
        have he : CodeW.roundE r = 9 := by simp [CodeW.roundE, h0, h14, show r < 2 ↔ r = 0 ∨ r = 1 by omega]
        have hcs : ([8, 8, 6] : List Nat).getD 0 0 + ([8, 8, 6] : List Nat).getD 1 0 +
            ([8, 8, 6] : List Nat).getD 2 0 = 22 := by decide
        simp only [wk, hl, botN, h0, h1, h14, show r ≠ 14 by omega, if_true, if_false,
          CodeW.capAt, hc, he] at hs3 ⊢
        omega
      · obtain rfl : r = 14 := by omega
        have hl : roundL 14 = 2 := rfl
        have hc : CodeW.capsAt gd.pos.U (gd.owner 14) 14 = [9, 12, 17] := rfl
        have h3 : (gd.ch.digitsAt gd.pos.U 14).length = 3 := by rw [hlen, hc]; rfl
        have hs3 := list_sum3 _ h3
        rw [hsum] at hs3
        have hcs : ([9, 12, 17] : List Nat).getD 0 0 + ([9, 12, 17] : List Nat).getD 1 0 = 21 := by decide
        simp only [wk, hl, botN, if_true, show (14 : Nat) ≠ 0 by decide, show (14 : Nat) ≠ 1 by decide,
          show ¬ (14 : Nat) < 14 by decide, if_false, CodeW.capAt, hc, show CodeW.roundE 14 = 17 from rfl] at hs3 ⊢
        omega

def sumK : Nat → Nat | 0 => 0 | r + 1 => rndK r + sumK r
def sumB : Nat → Nat | 0 => 0 | r + 1 => 43 + sumB r

theorem round (MG : MergeSpec) {e : Env gd p} {r : Nat} {q : Node × Node} {s : MachineState} (h : Rh e r q s) (hr : r < 15) {K B : Nat}
    {Q : MachineState → Node × Node → Prop} (hrec : ∀ t q', TopQ e r q' t → Sim t (ftsVerifyRoundsM gd p r q') (2 + K) B Q) :
    Sim s (ftsVerifyRoundsM gd p (r + 1) q) (rndK r + K) (43 + B) Q := by
  obtain ⟨hL2, hL4⟩ := roundL_le r
  obtain ⟨hwb, hwbB⟩ := wk_bot_exact gd r hr
  have hlf := leaf_lt gd hr
  obtain ⟨t, k, c, hk, hc, st, hu, tpc, t22⟩ := roundA h hr
  rw [rounds_succ]
  obtain ⟨L, hL⟩ : ∃ L, roundL r = L + 1 := ⟨roundL r - 1, by omega⟩
  have hKbound : 54 + ((if r = 14 then 55 + 21 * botN r (gd.ch.digitsAt gd.pos.U r) else 329) +
      ((127 + 193 * L + 21 * wk gd r (gd.ch.digitsAt gd.pos.U r) (L + 1)) + (2 + K))) ≤ rndK r + K := by
    rw [← hL]
    unfold rndK roundL botN at *
    split_ifs at hwb hL ⊢ <;> omega
  have hBbound : botN r (gd.ch.digitsAt gd.pos.U r) + 1 + ((L + wk gd r (gd.ch.digitsAt gd.pos.U r) (L + 1)) + B) ≤ 43 + B := by
    rw [hL] at hwbB
    omega
  refine Sim.mono (K := 54 + ((if r = 14 then 55 + 21 * botN r (gd.ch.digitsAt gd.pos.U r) else 329) +
      ((127 + 193 * L + 21 * wk gd r (gd.ch.digitsAt gd.pos.U r) (L + 1)) + (2 + K))))
    (B := botN r (gd.ch.digitsAt gd.pos.U r) + 1 + ((L + wk gd r (gd.ch.digitsAt gd.pos.U r) (L + 1)) + B)) ?_ hKbound hBbound (fun _ _ h => h)
  refine Sim.steps st 54 hk hc (Sim.bind (roundB MG hu hr tpc t22) fun u nd hH => ?_)
  rw [hL] at hlf ⊢
  rw [hL, Nat.add_sub_cancel] at hH
  exact Sim.bind (climb hr L _ nd u (by omega) hlf hH) hrec

theorem rounds (MG : MergeSpec) {e : Env gd p} : ∀ (n : Nat) (q : Node × Node) (s : MachineState), n < 15 → Rh e n q s →
    Sim s (ftsVerifyRoundsM gd p (n + 1) q) (sumK (n + 1)) (sumB (n + 1)) (fun t q => Root e q t) := by
  intro n
  induction n with
  | zero =>
    intro q s _ h
    refine round MG h (by decide) (K := 0) (B := 0) fun t q' ht => ?_
    rw [ftsVerifyRoundsM]
    exact (Sim.pure (Q := fun t q => Root e q t) (by simpa only [TopQ, if_true] using ht)).mono (Nat.zero_le _) le_rfl (fun _ _ h => h)
  | succ r ih =>
    intro q s hr h
    refine round MG h hr (K := sumK (r + 1)) (B := sumB (r + 1)) fun t q' ht => ?_
    rw [TopQ, if_neg (Nat.succ_ne_zero r)] at ht
    have st := blk 150 2 d10 rfl (by decide) t ht.pc (by simp [Result.obligs, d10.res, Oblig.all])
    have ur : RegsPreserved [.x9] t (d10.res.toState t) := resRegs rfl t
    refine Sim.steps st 2 le_rfl le_rfl (ih q' _ (by omega) ⟨ht.fr.step ur (memAll (resMem rfl t)) (by decide), ?_, ?_, fun _ => nodeKeep ur ht.fst (by decide),
      fun _ => nodeKeep ur ht.snd (by decide)⟩)
    · simp only [Result.toState_pc, d10.res, E.eval, BinOp.eval, CmpOp.eval, ht.x9]
      have h14 : r < 14 := by omega
      clear * - h14; revert r; decide
    · simp only [Result.toState_getReg, d10.res, RegFile.get, E.eval, BinOp.eval, ht.x9]
      clear * - hr
      rw [show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl, bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
        bv_ofNat_toNat_of_lt (by omega)]; rfl

end ShrincsGolfCandidate.S2769.Machine.FtsVerP
