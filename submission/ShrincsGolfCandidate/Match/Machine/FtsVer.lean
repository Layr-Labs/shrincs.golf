-- Grouped 2026-12-19 by Kasimir. Keep the original proof sections together for the opening table archive.
import ShrincsGolfCandidate.Match.Machine.FtsVerLevel
import ShrincsGolfCandidate.Match.Machine.VerifyTopCore

section
-- Modified 2026-12-18 by Kasimir. Verify paired middle ranks with weights eight and nine.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
-- Modified 2026-12-16 by PiHiker. Cycle proof adapted from @hashsmasher420, PR #979, 4553fa5f66d0 (Apache-2.0).
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.

/-! # `bgs_verify`: the 15 rounds -/

namespace ShrincsGolfCandidate.S2769.Machine.FtsVerP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

variable {gd : PairedVerify.Item} {p : ParsedSig}

shrincs_block d1 := symRun {} (cut 9 6) 0x161c#64 40
shrincs_block d2 := symRun {} (cut 15 10) 0x1634#64 40
shrincs_block d3 := symRun {} (cut 25 4) 0x165c#64 40
shrincs_block d4 := symRun {} (cut 29 17) 0x166c#64 40
shrincs_block d5 := symRun {} (cut 46 4) 0x16b0#64 40
shrincs_block d6 := symRun {} (cut 50 13) 0x16c0#64 40
shrincs_block d8 := symRun {} (cut 65 3) 0x16fc#64 40
shrincs_block d9 := symRun {} (cut 68 1) 0x1708#64 40
shrincs_block d10 := symRun {} (cut 169 2) 0x189c#64 40

/-- Head of `bv_round_loop`: round `r`, top pair `t` of round `r + 1`. -/
structure Rh (e : Env gd p) (r : Nat) (t : Node × Node) (s : MachineState) : Prop where
  fr : Fr e s
  pc : s.pc = 0x161c#64
  x9 : s.getReg .x9 = BitVec.ofNat 64 r
  fst : r ≠ 14 → NodeRegs s .x18 .x19 .x20 t.1
  snd : r ≠ 14 → NodeRegs s .x25 .x26 .x27 t.2

/-- After the rank lookup. -/
structure Ru (e : Env gd p) (r : Nat) (t : Node × Node) (s : MachineState) : Prop where
  fr : Fr e s
  x9 : s.getReg .x9 = BitVec.ofNat 64 r
  x21 : r ≠ 14 → s.getReg .x21 = BitVec.ofNat 64 (roundL r)
  x23 : s.getReg .x23 = BitVec.ofNat 64 (gd.ch.leaf r)
  rnd : s.getMem (e.sp + 104#64) = BitVec.ofNat 64 (Survive.roundCap gd.pos.U (gd.owner r) r)
  digs : FDigs s r (PairedVerify.digits PairedVerify.books gd r)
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


theorem Fr.books {e : Env gd p} {s : MachineState} (h : Fr e s) : Machine.Mid.BookMem s := by
  refine ⟨h.ro,?_⟩
  intro i hi
  refine (h.mem _ ?_).trans (e.mid i hi)
  rw [Machine.Mid.bytes_len] at hi
  have below := e.below
  intro t ht
  simp only [Env.rg, List.mem_cons, List.not_mem_nil, or_false] at ht
  rw [bv_ofNat_toNat_of_lt (by unfold Machine.Mid.bookBase; omega)]
  rcases ht with rfl | rfl | rfl <;> simp only [Machine.Mid.bookBase] at * <;> omega

/-- The round length is loaded before the owner-specific cap pointer is installed. -/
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
    ∃ t k c, k ≤ 44 ∧ c ≤ 44 ∧ Steps Survive.verifyImage s k c t ∧ Ru e r q t ∧ t.pc = 0x165c#64 ∧ t.getReg .x22 = BitVec.ofNat 64 (gd.owner r) := by
  have hlo := e.lo
  have ear : ∀ k, (BitVec.ofNat 64 r) <<< 3 + BitVec.ofNat 64 k = BitVec.ofNat 64 (k + 8 * r) := fun k => by
    rw [bv_shl_ofNat_eq _ 3 (by decide) (by omega), bv_ofNat_add]; congr 1; omega
  -- address of the table row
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
  have upc : u.pc = 0x1634#64 := rfl
  clear_value u
  -- leaf, owner, word number
  have g : ∀ a, 0x1400 ≤ a → a < 0x1578 → u.getMem (BitVec.ofNat 64 a) = e.s0.getMem (BitVec.ofNat 64 a) := fun a h1 h2 => hFu.get a (by omega)
  have l1 : u.getMem (BitVec.ofNat 64 (8 * r) + 5120#64) = BitVec.ofNat 64 (gd.ch.leaf r) := by
    rw [← e.dg.leaves r hr, show (5120#64 : Word) = BitVec.ofNat 64 5120 from rfl, bv_ofNat_add, g _ (by omega) (by omega), bv_ofNat_add]; congr 2; omega
  have l2 : u.getMem (BitVec.ofNat 64 (8 * r) + 5248#64) = BitVec.ofNat 64 (gd.owner r) := by
    rw [← e.dg.owners r hr, show (5248#64 : Word) = BitVec.ofNat 64 5248 from rfl, bv_ofNat_add, g _ (by omega) (by omega), bv_ofNat_add]; congr 2; omega
  have l3 : u.getMem (BitVec.ofNat 64 (8 * r) + 5376#64) = BitVec.ofNat 64 (Machine.Mid.index gd r) := by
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
  have v1 : v.getReg .x1 = 0x165c#64 := by simp only [hv, Result.toState_getReg, d2.res, RegFile.get, E.eval]
  have v11 : v.getReg .x11 = BitVec.ofNat 64 (Machine.Mid.index gd r) := by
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
    Machine.Mid.Verify.rankLookup_digest Survive.codeAt_rank v gd ⟨r, hr⟩ vpc hFv.books v9 v22 lg v11 v12 stk
      (by rw [sp]; have := e.below; omega) (fun _ => by rw [sp]; exact vrnd)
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

/-- What `PairedVerify.rounds` does at the bottom of round `r`. -/
def botM (gd : PairedVerify.Item) (p : ParsedSig) (r : Nat) (t : Node × Node) : OracleComp HashSpec Node :=
  if r = 14 then ftsChainM gd.pos.nat 14 (gd.owner 14) 2 (gd.ch.leaf r) (CodeW.cap 14 2 - (PairedVerify.digits PairedVerify.books gd r).getD 2 0) ((PairedVerify.digits PairedVerify.books gd r).getD 2 0) p.guard
  else ftsVerifyMergeM gd.pos.U gd.pos.nat r (gd.owner r) (gd.ch.leaf r) t

theorem rounds_succ (r : Nat) (t : Node × Node) : PairedVerify.rounds PairedVerify.books gd p (r + 1) t = (botM gd p r t >>= fun nd =>
    ftsVerifyClimbM gd.pos.U gd.pos.nat r (gd.owner r) (p.non 4) (PairedVerify.digits PairedVerify.books gd r) (fun d => p.chainLike (1 + ftsEdgeOff r + d)) (roundL r) (gd.ch.leaf r) nd >>=
      PairedVerify.rounds PairedVerify.books gd p r) := by
  rw [PairedVerify.rounds, botM]
  by_cases h : r = 14
  · simp only [if_pos h]
  · simp only [if_neg h]

/-- Base calls at the bottom of round `r`, before a possible second merge query. -/
def botN (r : Nat) (ds : List Nat) : Nat := if r = 14 then ds.getD 2 0 else 1

/-- After the last register moves: to the head of the climb. -/
theorem roundC {e : Env gd p} {r : Nat} {nd : Node} {s : MachineState} (h : Lv e r s) (hpc : s.pc = 0x1708#64)
    (h23 : s.getReg .x23 = BitVec.ofNat 64 (gd.ch.leaf r)) (hn : NodeRegs s .x18 .x19 .x20 nd) :
    ∃ t, Steps Survive.verifyImage s 1 1 t ∧ Hd e r (roundL r - 1) (gd.ch.leaf r) nd t := by
  have st := blk 68 1 d9 rfl (by decide) s hpc (by simp [Result.obligs, d9.res, Oblig.all])
  have tr : RegsPreserved [.x25] s (d9.res.toState s) := resRegs rfl s
  refine ⟨_, st, h.step tr (memAll (resMem rfl s)) (by decide), rfl, ?_, (tr _ (by decide)).trans h23, nodeKeep tr hn (by decide)⟩
  rw [Nat.sub_self]
  simp only [Result.toState_getReg, d9.res, RegFile.get, E.eval]

theorem roundB (MG : MergeSpec) {e : Env gd p} {r : Nat} {q : Node × Node} {s : MachineState} (h : Ru e r q s) (hr : r < 15) (hpc : s.pc = 0x165c#64)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 (gd.owner r)) :
    Sim s (botM gd p r q) (if r = 14 then 52 + 21 * botN r (PairedVerify.digits PairedVerify.books gd r) else 293) (botN r (PairedVerify.digits PairedVerify.books gd r) + 1) (fun t nd => Hd e r (roundL r - 1) (gd.ch.leaf r) nd t) := by
  have hlf : gd.ch.leaf r < 4096 := lt_of_lt_of_le (leaf_lt gd hr) ((Nat.pow_le_pow_right (by decide) (roundL_le r).2).trans (by decide))
  have st1 := blk 25 4 d3 rfl (by decide) s hpc (by simp [Result.obligs, d3.res, Oblig.all])
  set u := d3.res.toState s with hu
  have ur : RegsPreserved [.x5, .x7, .x24] s u := resRegs rfl s
  have um : ∀ a, u.getMem a = s.getMem a := resMem rfl s
  have u24 : u.getReg .x24 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 (gd.owner r)) := by
    simp only [hu, Result.toState_getReg, d3.res, RegFile.get, E.eval, BinOp.eval, h.fr.x8, h22, BitVec.reduceToNat, Nat.reduceMod]
    exact word1 _ _ (lt_trans (posNat_lt gd.pos) (by decide)) (lt_trans (owner_lt gd r) (by decide))
  have upc : u.pc = if r = 14 then 0x166c#64 else 0x16c0#64 := by
    simp only [hu, Result.toState_pc, d3.res, E.eval, CmpOp.eval, h.x9]
    clear * - hr; revert r; decide
  have hFu : Fr e u := h.fr.step ur (memAll um) (by decide)
  have u9 := (ur .x9 (by decide)).trans h.x9
  have u23 := (ur .x23 (by decide)).trans h.x23
  have u21 := fun h14 => (ur .x21 (by decide)).trans (h.x21 h14)
  have uf := fun h14 => nodeKeep ur (h.fst h14) (by decide)
  have us := fun h14 => nodeKeep ur (h.snd h14) (by decide)
  have urnd := (um _).trans h.rnd
  have ud : FDigs u r (PairedVerify.digits PairedVerify.books gd r) := fun d hd => (um _).trans (h.digs d hd)
  clear_value u
  by_cases h14 : r = 14
  · subst h14
    rw [if_pos rfl] at upc
    simp only [botM, botN, if_true]
    have hdg : (PairedVerify.digits PairedVerify.books gd 14).getD 2 0 ≤ CodeW.cap 14 2 := digit_le gd (r := 14) (d := 2) (by decide) (by decide)
    have hc2 : CodeW.cap 14 2 = 17 := rfl
    have hm2 := ud 2 (by decide)
    set dg := (PairedVerify.digits PairedVerify.books gd 14).getD 2 0 with hdgd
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
    have v1 : v.getReg .x1 = 0x16b0#64 := by simp only [hv, Result.toState_getReg, d4.res, RegFile.get, E.eval]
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
    refine Sim.mono (K := 4 + (17 + ((26 + 21 * dg) + (4 + (1 + 0))))) (B := dg + 0) ?_ (by omega) (by omega) (fun _ _ h => h)
    refine Sim.steps st1 4 (by decide) (by decide) (Sim.steps st2 17 (by decide) (by decide) ?_)
    rw [← bind_pure (ftsChainM _ _ _ _ _ _ _ _)]
    refine Sim.bind (chainCall v vpc gd.pos.nat 14 (gd.owner 14) 2 _ (CodeW.cap 14 2 - dg) dg p.guard (by omega) vn v13 v14 v15 v16 v17) ?_
    rintro w nd ⟨wpc, wn, wr, wm⟩
    rw [v1] at wpc
    have hLw := hLv.step wr wm (by decide)
    have w23 := (wr .x23 (by decide)).trans v23
    have st3 := blk 46 4 d5 rfl (by decide) w (wpc.trans rfl) (by simp [Result.obligs, d5.res, Oblig.all])
    have xr : RegsPreserved [.x18, .x19, .x20] w (d5.res.toState w) := resRegs rfl w
    obtain ⟨y, st4, hy⟩ := roundC (hLw.step xr (memAll (resMem rfl w)) (by decide)) rfl ((xr _ (by decide)).trans w23) (nd := nd)
      (by refine ⟨?_, ?_, ?_⟩ <;> simp only [Result.toState_getReg, d5.res, RegFile.get, E.eval, wn.1, wn.2.1, wn.2.2])
    exact Sim.steps st3 4 (by decide) (by decide) (Sim.steps st4 1 le_rfl le_rfl (Sim.pure hy))
  · rw [if_neg h14] at upc
    simp only [botM, botN, if_neg h14]
    have uf := uf h14
    have us := us h14
    have st2 := blk 50 13 d6 rfl (by decide) u upc (by simp [Result.obligs, d6.res, Oblig.all])
    set v := d6.res.toState u with hv
    have vr : RegsPreserved [.x1, .x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] u v := resRegs rfl u
    have vm : ∀ a, v.getMem a = u.getMem a := resMem rfl u
    have vpc : v.pc = 0x2004#64 := rfl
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
    refine Sim.mono (K := 4 + (13 + (272 + (3 + (1 + 0))))) (B := 2 + 0) ?_ (by decide) le_rfl (fun _ _ h => h)
    refine Sim.steps st1 4 (by decide) (by decide) (Sim.steps st2 13 (by decide) (by decide) ?_)
    rw [← bind_pure (ftsVerifyMergeM _ _ _ _ _ _)]
    refine Sim.bind (MG e r q v (by omega) vpc hLv v23 v10 vl vr' v11 v22) ?_
    rintro y nd ⟨yl,leaf,ypc,yn⟩
    have st5 := blk 65 3 d8 rfl (by decide) y ypc (by simp [Result.obligs, d8.res, Oblig.all])
    have zr : RegsPreserved [.x18, .x19, .x20] y (d8.res.toState y) := resRegs rfl y
    obtain ⟨t, st6, ht⟩ := roundC (yl.step zr (memAll (resMem rfl y)) (by decide)) rfl
      ((zr _ (by decide)).trans leaf) (nd := nd)
      (by refine ⟨?_, ?_, ?_⟩ <;> simp only [Result.toState_getReg, d8.res, RegFile.get, E.eval, yn.1, yn.2.1, yn.2.2])
    exact Sim.steps st5 3 (by decide) (by decide) (Sim.steps st6 1 le_rfl le_rfl (Sim.pure ht))

/-- The two owner-dependent tables at round one each have four small caps. -/
theorem edge_cap (gd : PairedVerify.Item) (r : Nat) (hr : r < 15) (d : Nat) (hd : d < roundL r) :
    CodeW.capAt gd.pos.U (gd.owner r) r d ≤ 12 := by
  unfold CodeW.capAt CodeW.capsAt
  split
  · subst r
    split_ifs <;> revert d <;> decide
  · exact (by decide : ∀ i < 15, ∀ j < roundL i, CodeW.cap i j ≤ 12) r hr d hd

def rndK (r : Nat) : Nat :=
  if r = 0 then 1781 else if r = 1 then 1760 else if r < 14 then 1536 else 1260

private theorem list_sum3 (xs : List Nat) (h3 : xs.length = 3) :
    xs.getD 0 0 + xs.getD 1 0 + xs.getD 2 0 = xs.sum := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | xs'⟩⟩⟩ <;> simp at h3
  simp [List.getD]; omega

private theorem list_sum4 {xs : List Nat} (h4 : xs.length = 4) :
    xs.getD 0 0 + xs.getD 1 0 + xs.getD 2 0 + xs.getD 3 0 = xs.sum := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | xs'⟩⟩⟩⟩ <;> simp at h4
  simp [List.getD]; omega

theorem wk_bot_exact (gd : PairedVerify.Item) (r : Nat) (hr : r < 15) :
    wk gd r (PairedVerify.digits PairedVerify.books gd r) (roundL r) +
      (if r = 14 then (PairedVerify.digits PairedVerify.books gd r).getD 2 0 else 0) ≤
    (if r = 0 then 34 else if r = 1 then 33 else if r < 14 then 31 else 38) ∧
    wk gd r (PairedVerify.digits PairedVerify.books gd r) (roundL r) + botN r (PairedVerify.digits PairedVerify.books gd r) ≤ 39 := by
  obtain ⟨hlen, hsum, _⟩ := PairedVerify.digits_spec PairedVerify.books gd hr
  by_cases h0 : r = 0
  · subst h0
    have hl : roundL 0 = 4 := rfl
    have hc : (CodeW.capsAt gd.pos.U (gd.owner 0) 0) = [4, 6, 8, 8] := rfl
    have h4 : (PairedVerify.digits PairedVerify.books gd 0).length = 4 := by rw [hlen, hc]; rfl
    have hs4 := list_sum4 h4
    rw [hsum] at hs4
    have hcs : ([4, 6, 8, 8] : List Nat).getD 0 0 + ([4, 6, 8, 8] : List Nat).getD 1 0 +
        ([4, 6, 8, 8] : List Nat).getD 2 0 + ([4, 6, 8, 8] : List Nat).getD 3 0 = 26 := by decide
    simp only [wk, hl, botN, if_true, show (0 : Nat) ≠ 14 by decide, if_false,
      CodeW.capAt, hc, show PairedVerify.weight gd.c 0 = 8 from rfl] at hs4 ⊢
    omega
  · by_cases h1 : r = 1
    · subst h1
      have hl : roundL 1 = 4 := rfl
      have h4 : (PairedVerify.digits PairedVerify.books gd 1).length = 4 := by
        rw [hlen]; simp only [CodeW.capsAt, if_true]; split_ifs <;> rfl
      have hs4 := list_sum4 h4
      rw [hsum] at hs4
      have hcSum : CodeW.capAt gd.pos.U (gd.owner 1) 1 0 + CodeW.capAt gd.pos.U (gd.owner 1) 1 1 +
          CodeW.capAt gd.pos.U (gd.owner 1) 1 2 + CodeW.capAt gd.pos.U (gd.owner 1) 1 3 ≤ 24 := by
        simp only [CodeW.capAt, CodeW.capsAt, if_true]
        split_ifs <;> decide
      simp only [wk, hl, botN, show (1 : Nat) ≠ 0 by decide, if_true, show (1 : Nat) ≠ 14 by decide,
        if_false, show PairedVerify.weight gd.c 1 = 9 from rfl] at hs4 ⊢
      omega
    · by_cases h14 : r < 14
      · have hl : roundL r = 3 := by simp [roundL, show ¬ r < 2 by omega, h14]
        have hc : CodeW.capsAt gd.pos.U (gd.owner r) r = [8, 8, 6] := by
          simp [CodeW.capsAt, h1, CodeW.caps, h0, h14]
        have h3 : (PairedVerify.digits PairedVerify.books gd r).length = 3 := by rw [hlen, hc]; rfl
        have hs3 := list_sum3 _ h3
        rw [hsum] at hs3
        have he := Machine.Mid.eight_nine gd r ⟨by omega,h14⟩
        have hcs : ([8, 8, 6] : List Nat).getD 0 0 + ([8, 8, 6] : List Nat).getD 1 0 +
            ([8, 8, 6] : List Nat).getD 2 0 = 22 := by decide
        simp only [wk, hl, botN, h0, h1, h14, show r ≠ 14 by omega, if_true, if_false,
          CodeW.capAt, hc] at hs3 ⊢
        omega
      · obtain rfl : r = 14 := by omega
        have hl : roundL 14 = 2 := rfl
        have hc : CodeW.capsAt gd.pos.U (gd.owner 14) 14 = [9, 12, 17] := rfl
        have h3 : (PairedVerify.digits PairedVerify.books gd 14).length = 3 := by rw [hlen, hc]; rfl
        have hs3 := list_sum3 _ h3
        rw [hsum] at hs3
        have hcs : ([9, 12, 17] : List Nat).getD 0 0 + ([9, 12, 17] : List Nat).getD 1 0 = 21 := by decide
        simp only [wk, hl, botN, if_true, show (14 : Nat) ≠ 0 by decide, show (14 : Nat) ≠ 1 by decide,
          show ¬ (14 : Nat) < 14 by decide, if_false, CodeW.capAt, hc, show PairedVerify.weight gd.c 14 = 17 from rfl] at hs3 ⊢
        omega

def sumK : Nat → Nat | 0 => 0 | r + 1 => rndK r + sumK r
def sumB : Nat → Nat | 0 => 0 | r + 1 => 43 + sumB r

/-- One round without the rest. -/
theorem round (MG : MergeSpec) {e : Env gd p} {r : Nat} {q : Node × Node} {s : MachineState} (h : Rh e r q s) (hr : r < 15) {K B : Nat}
    {Q : MachineState → Node × Node → Prop} (hrec : ∀ t q', TopQ e r q' t → Sim t (PairedVerify.rounds PairedVerify.books gd p r q') (2 + K) B Q) :
    Sim s (PairedVerify.rounds PairedVerify.books gd p (r + 1) q) (rndK r + K) (43 + B) Q := by
  obtain ⟨hL2, hL4⟩ := roundL_le r
  obtain ⟨hwb, hwbB⟩ := wk_bot_exact gd r hr
  have hlf := leaf_lt gd hr
  obtain ⟨t, k, c, hk, hc, st, hu, tpc, t22⟩ := roundA h hr
  rw [rounds_succ]
  obtain ⟨L, hL⟩ : ∃ L, roundL r = L + 1 := ⟨roundL r - 1, by omega⟩
  have hKbound : 44 + ((if r = 14 then 52 + 21 * botN r (PairedVerify.digits PairedVerify.books gd r) else 293) +
      ((182 * (L + 1) + 21 * wk gd r (PairedVerify.digits PairedVerify.books gd r) (L + 1)) + (2 + K))) ≤ rndK r + K := by
    rw [← hL]
    unfold rndK roundL botN at *
    split_ifs at hwb ⊢ <;> omega
  have hBbound : botN r (PairedVerify.digits PairedVerify.books gd r) + 1 + ((L + wk gd r (PairedVerify.digits PairedVerify.books gd r) (L + 1)) + B) ≤ 43 + B := by
    rw [hL] at hwbB
    omega
  refine Sim.mono (K := 44 + ((if r = 14 then 52 + 21 * botN r (PairedVerify.digits PairedVerify.books gd r) else 293) +
      ((182 * (L + 1) + 21 * wk gd r (PairedVerify.digits PairedVerify.books gd r) (L + 1)) + (2 + K))))
    (B := botN r (PairedVerify.digits PairedVerify.books gd r) + 1 + ((L + wk gd r (PairedVerify.digits PairedVerify.books gd r) (L + 1)) + B)) ?_ hKbound hBbound (fun _ _ h => h)
  refine Sim.steps st 44 hk hc (Sim.bind (roundB MG hu hr tpc t22) fun u nd hH => ?_)
  rw [hL] at hlf ⊢
  rw [hL, Nat.add_sub_cancel] at hH
  exact Sim.bind (climb hr L _ nd u (by omega) hlf hH) hrec

/-- Rounds `n` down to 0. -/
theorem rounds (MG : MergeSpec) {e : Env gd p} : ∀ (n : Nat) (q : Node × Node) (s : MachineState), n < 15 → Rh e n q s →
    Sim s (PairedVerify.rounds PairedVerify.books gd p (n + 1) q) (sumK (n + 1)) (sumB (n + 1)) (fun t q => Root e q t) := by
  intro n
  induction n with
  | zero =>
    intro q s _ h
    refine round MG h (by decide) (K := 0) (B := 0) fun t q' ht => ?_
    rw [PairedVerify.rounds]
    exact (Sim.pure (Q := fun t q => Root e q t) (by simpa only [TopQ, if_true] using ht)).mono (Nat.zero_le _) le_rfl (fun _ _ h => h)
  | succ r ih =>
    intro q s hr h
    refine round MG h hr (K := sumK (r + 1)) (B := sumB (r + 1)) fun t q' ht => ?_
    rw [TopQ, if_neg (Nat.succ_ne_zero r)] at ht
    have st := blk 169 2 d10 rfl (by decide) t ht.pc (by simp [Result.obligs, d10.res, Oblig.all])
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
end

section
-- Modified 2026-12-18 by Kasimir. Paired verifier including the HT0 row and three-instruction startup.
-- Modified 2026-12-18 by Kasimir. Verify paired middle ranks with weights eight and nine.
-- Modified 2026-12-17 by ty-perbole. Relink verifier helpers, fold and startup after sharing path routes.
-- Modified by ty-perbole. Integrate Sikloon-btc PR 994 (9a7f6b94) path routes with the packed verifier startup.
-- Modified 2026-12-17 (Yukon, pad chain): the verifier code behind the path core moved down by 50 words; addresses and jump words follow.
-- Modified 2026-12-17 (Yukon, path links): the verifier code behind the path routes moved down by 164 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, digit calls): the verifier code behind the suffix groups moved down by 122 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, scan loop): the verifier code behind the long-division scan moved down by 210 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, limb loop): the verifier code behind the suffix limb copy moved down by 250 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, group loop): the verifier code behind the suffix groups moved down by 580 words; addresses and jump words follow.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
-- Modified 2026-12-16 by PiHiker. Cycle proof adapted from @hashsmasher420, PR #979, 4553fa5f66d0 (Apache-2.0).
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.

section E1FtsVerTree

/-! # `bgs_verify`: the tree over the round-0 owners, entry and return -/

namespace ShrincsGolfCandidate.S2769.Machine.FtsVerP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

variable {gd : PairedVerify.Item} {p : ParsedSig}

shrincs_block e1 := symRun {} (cut 171 8) 0x18a4#64 40
shrincs_block eRestore := symRun {} ((Survive.helperWords.drop 0).take 13) 0x29bc#64 40
shrincs_block eTest := symRun {} (cut 186 2) 0x18e0#64 40
shrincs_block fRestore := symRun {} ((Survive.helperWords.drop 13).take 13) 0x29f0#64 40
shrincs_block fTest := symRun {} (cut 222 3) 0x1970#64 40
shrincs_block e2 := symRun {} (cut 179 3) 0x18c4#64 40
shrincs_block e3 := symRun {} (cut 188 7) 0x18e8#64 40
shrincs_block e4 := symRun {} (cut 195 6) 0x1904#64 40
shrincs_block e5 := symRun {} (cut 201 8) 0x191c#64 40
shrincs_block e6 := symRun {} (cut 209 1) 0x193c#64 40
shrincs_block e7 := symRun {} (cut 210 5) 0x1940#64 40
shrincs_block f1 := symRun {} (cut 215 3) 0x1954#64 40
shrincs_block f2 := symRun {} (cut 225 7) 0x197c#64 40
shrincs_block f3 := symRun {} (cut 232 6) 0x1998#64 40
shrincs_block f4 := symRun {} (cut 238 3) 0x19b0#64 40
shrincs_block b1 := symRun {} (cut 0 2) 0x15f8#64 40
shrincs_block b2 := symRun {} (cut 2 7) 0x1600#64 40

/-- In the loop `bv_mk_loop` with `h` levels: node `cur` of height `k`. -/
structure Tr (e : Env gd p) (h k idx : Nat) (cur : Node) (s : MachineState) : Prop where
  fr : Fr e s
  x21 : s.getReg .x21 = BitVec.ofNat 64 h
  x22 : s.getReg .x22 = 0x30a0#64
  x25 : s.getReg .x25 = BitVec.ofNat 64 k
  x23 : s.getReg .x23 = BitVec.ofNat 64 idx
  nd : NodeRegs s .x18 .x19 .x20 cur
  bound : InMerkle cur

theorem Tr.step {e : Env gd p} {h k idx : Nat} {cur : Node} {s t : MachineState} (H : Tr e h k idx cur s) {c : List Reg} (hr : RegsPreserved c s t)
    (hm : MemEqOutside hashBufRange s t) (hc : ∀ r ∈ [Reg.x2, .x8, .x21, .x22, .x25, .x23, .x18, .x19, .x20], r ∉ c)
    (hg : ∀ r ∈ c, r ∈ Reg.x2 :: allClob := by decide) : Tr e h k idx cur t where
  fr := H.fr.step hr (hash_callRg hm) (fun r hr => hc r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto)) hg
  x21 := (hr _ (hc _ (by simp))).trans H.x21
  x22 := (hr _ (hc _ (by simp))).trans H.x22
  x25 := (hr _ (hc _ (by simp))).trans H.x25
  x23 := (hr _ (hc _ (by simp))).trans H.x23
  nd := nodeKeep hr H.nd (fun r hr => hc r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto))
  bound := H.bound

theorem shl5 {j : Nat} (hj : j < 36) (k : Nat) : BitVec.ofNat 64 j <<< 5 + BitVec.ofNat 64 k = BitVec.ofNat 64 (32 * j + k) := by
  rw [bv_shl_ofNat_eq _ 5 (by decide) (by omega), bv_ofNat_add]; congr 1; omega
theorem shl5' {j : Nat} (hj : j < 36) (k : Nat) : 0x30a0#64 + BitVec.ofNat 64 j <<< 5 + BitVec.ofNat 64 k = BitVec.ofNat 64 (32 * j + (0x30a0 + k)) := by
  rw [BitVec.add_comm 0x30a0#64, show (0x30a0#64 : Word) = BitVec.ofNat 64 0x30a0 from rfl, shl5 hj, bv_ofNat_add, Nat.add_assoc]

/-- The two fragments use the same modular reconstruction on the stored path. -/
theorem sibX {e : Env gd p} {s : MachineState} (h : Fr e s) {j : Nat} (hj : j < 36)
    {cur : Node} (hc : InMerkle cur) :
    let a := 0x30a0#64 + BitVec.ofNat 64 j <<< 5
    let r := Survive.residue (nodeLo0 cur) (nodeLo1 cur) (s.getMem (a + 16#64)) (s.getMem (a + 24#64))
    let lo := s.getMem a + r
    accessValid a 8 = true ∧ accessValid (a + 8#64) 8 = true ∧ accessValid (a + 16#64) 8 = true ∧
    accessValid (a + 24#64) 8 = true ∧ lo = nodeLo0 (sibAt gd.pos p j cur) ∧
    s.getMem (a + 8#64) + (if lo.ult r then 1#64 else 0#64) = nodeLo1 (sibAt gd.pos p j cur) ∧
    0#64 = BitVec.ofNat 64 (nodeHiBit (sibAt gd.pos p j cur)) := by
  have sl : Survive.SlotsInMem s gd.pos p := by
    apply Survive.VerifyTopP.slots_keep e.sl
    rintro a ⟨rg,hr,hl,hh⟩
    simp only [Survive.VerifyTopP.slR, List.mem_singleton] at hr
    subst rg
    apply h.mem
    have := e.lo
    intro w hw
    simp only [Env.rg, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> simp only at hl hh ⊢ <;> omega
  have join := Survive.SlotsInMem.join sl e.hd hj (cur := cur) (lt_of_lt_of_le hc (by decide))
  dsimp only at join ⊢
  have q0 := shl5' hj 0
  rw [BitVec.add_zero] at q0
  rw [shl5' hj 8, shl5' hj 16, shl5' hj 24, q0]
  refine ⟨valid8 (by omega) (by unfold MEMORY_BYTES; omega), valid8 (by omega) (by unfold MEMORY_BYTES; omega),
    valid8 (by omega) (by unfold MEMORY_BYTES; omega), valid8 (by omega) (by unfold MEMORY_BYTES; omega), ?_⟩
  have eq (k : Nat) : 32*j + (0x30a0 + k) = mnodeA j + k := by unfold mnodeA; omega
  rw [eq 8, eq 16, eq 24, show 32*j + 0x30a0 = mnodeA j by unfold mnodeA; omega]
  exact join

/-- Both children in order, at `bv_mk_merge`. -/
theorem treeA {e : Env gd p} {h k idx : Nat} {cur : Node} {s : MachineState} (H : Tr e h k idx cur s) (hpc : s.pc = 0x18c4#64) (hk : k < 36)
    (hi : idx < 4096) :
    ∃ t n c, n ≤ 37 ∧ c ≤ 37 ∧ Steps Survive.verifyImage s n c t ∧ Tr e h k idx cur t ∧ t.pc = 0x191c#64 ∧ NodeRegs t .x12 .x13 .x14 (order idx cur (sibAt gd.pos p k cur)).1 ∧
      NodeRegs t .x15 .x16 .x17 (order idx cur (sibAt gd.pos p k cur)).2 := by
  have start := blk 179 3 e2 rfl (by decide) s hpc trivial
  set y := e2.res.toState s with hy
  have yr : RegsPreserved [.x5] s y := resRegs rfl s
  have Y := H.step yr (memAll (resMem rfl s)) (by decide)
  have ptr : y.getReg .x5 = 0x30a0#64 + BitVec.ofNat 64 k <<< 5 := by
    simp only [hy, Result.toState_getReg, e2.res, RegFile.get, E.eval, BinOp.eval, H.x25, H.x22, BitVec.reduceToNat, Nat.reduceMod]
  have ypc : y.pc = 0x29bc#64 := rfl
  clear_value y
  obtain ⟨va, vb, vc, vd, m1, m2, m3⟩ := sibX Y.fr hk H.bound
  have ob : eRestore.res.obligs y := by
    simp only [Result.obligs, eRestore.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ptr, BitVec.add_zero, va, vb, vc, vd, and_true]
  have st := symRun_sound eRestore (CodeAt.sub Survive.codeAt_helpers 0 13 (by rw [Survive.helperWords_length]; decide)) y ypc ob
  set z := eRestore.res.toState y with hz
  have zr : RegsPreserved [.x6, .x7, .x28, .x29, .x30, .x31] y z := resRegs rfl y
  have Z := Y.step zr (memAll (resMem rfl y)) (by decide)
  have z6 : z.getReg .x6 = nodeLo0 (sibAt gd.pos p k cur) := by
    rw [← m1]
    simp only [hz, Result.toState_getReg, eRestore.res, RegFile.get, E.eval, BinOp.eval, ptr, Y.nd.1, Y.nd.2.1]
    rfl
  have z7 : z.getReg .x7 = nodeLo1 (sibAt gd.pos p k cur) := by
    rw [← m2]
    simp only [hz, Result.toState_getReg, eRestore.res, RegFile.get, E.eval, BinOp.eval, ptr, Y.nd.1, Y.nd.2.1]
    rfl
  have last := blk 186 2 eTest rfl (by decide) z rfl trivial
  have st1 := (start.trans st).trans last
  set u := eTest.res.toState z with hu
  have ur : RegsPreserved [.x28] z u := resRegs rfl z
  have hTu := Z.step ur (memAll (resMem rfl z)) (by decide)
  have u6 := (ur .x6 (by decide)).trans z6
  have u7 := (ur .x7 (by decide)).trans z7
  have upc : u.pc = if idx % 2 = 0 then 0x18e8#64 else 0x1904#64 := by
    simp only [hu, Result.toState_pc, eTest.res, E.eval, BinOp.eval, CmpOp.eval, Z.x23]
    rw [and1 idx (by omega)]
    rcases Nat.mod_two_eq_zero_or_one idx with h0 | h0 <;> rw [h0] <;> rfl
  clear_value u
  have n1 := hTu.nd.1
  have n2 := hTu.nd.2.1
  have n3 := hTu.nd.2.2
  by_cases h0 : idx % 2 = 0
  · rw [if_pos h0] at upc
    have st2 := blk 188 7 e3 rfl (by decide) u upc (by simp [Result.obligs, e3.res, Oblig.all])
    set w := e3.res.toState u with hw
    have wr : RegsPreserved [.x12, .x13, .x14, .x15, .x16, .x17] u w := resRegs rfl u
    refine ⟨w, _, _, by decide, by decide, st1.trans st2, hTu.step wr (memAll (resMem rfl u)) (by decide), rfl, ?_, ?_⟩ <;>
      simp only [order, if_pos h0, NodeRegs, hw, Result.toState_getReg, e3.res, RegFile.get, E.eval, u6, u7, ← m3, n1, n2, n3, and_true]
  · rw [if_neg h0] at upc
    have st2 := blk 195 6 e4 rfl (by decide) u upc (by simp [Result.obligs, e4.res, Oblig.all])
    set w := e4.res.toState u with hw
    have wr : RegsPreserved [.x12, .x13, .x14, .x15, .x16, .x17] u w := resRegs rfl u
    refine ⟨w, _, _, by decide, by decide, st1.trans st2, hTu.step wr (memAll (resMem rfl u)) (by decide), rfl, ?_, ?_⟩ <;>
      simp only [order, if_neg h0, NodeRegs, hw, Result.toState_getReg, e4.res, RegFile.get, E.eval, u6, u7, ← m3, n1, n2, n3, and_true]

/-- One hashed level. -/
theorem treeB {e : Env gd p} {h k idx : Nat} {cur : Node} {s : MachineState} (H : Tr e h k idx cur s) (hpc : s.pc = 0x18c4#64) (hk : k < h) (hh : h < 36 - 4)
    (hi : idx < 4096) :
    Sim s (do let ans ← hQuery (wireBgsMerkle gd.pos.nat k (idx / 2) (order idx cur (sibAt gd.pos p k cur)).1 (order idx cur (sibAt gd.pos p k cur)).2)
              pure (merkleNodeOf ans)) (37 + (8 + (20 + (1 + (16 + (5 + 0)))))) (1 + 0)
      (fun t nd => Tr e h (k + 1) (idx / 2) nd t ∧ t.pc = if k + 1 < h then 0x18c4#64 else 0x1954#64) := by
  obtain ⟨t, n, c, hn, hc, st0, hT, tpc, hl, hr⟩ := treeA H hpc (by omega) hi
  refine Sim.steps st0 37 hn hc ?_
  have st1 := blk 201 8 e5 rfl (by decide) t tpc (by simp [Result.obligs, e5.res, Oblig.all])
  refine Sim.steps st1 8 (by decide) (by decide) ?_
  set u := e5.res.toState t with hu
  have ur : RegsPreserved [.x1, .x5, .x10, .x11, .x23] t u := resRegs rfl t
  have u1 : u.getReg .x1 = 0x193c#64 := by simp only [hu, Result.toState_getReg, e5.res, RegFile.get, E.eval]
  have hsr : BitVec.ofNat 64 idx >>> 1 = BitVec.ofNat 64 (idx / 2) := shr1 idx (by omega)
  have u23 : u.getReg .x23 = BitVec.ofNat 64 (idx / 2) := by
    simp only [hu, Result.toState_getReg, e5.res, RegFile.get, E.eval, BinOp.eval, hT.x23, BitVec.reduceToNat, Nat.reduceMod, hsr]
  have u10 : u.getReg .x10 = packHdr0 0 KIND_BGS_MERKLE 0 (idx / 2) k 0 0 := by
    simp only [hu, Result.toState_getReg, e5.res, RegFile.get, E.eval, BinOp.eval, hT.x23, hT.x25, BitVec.reduceToNat, Nat.reduceMod, hsr]
    exact hdrMerkle _ _ (by omega) (by omega)
  have hw1 : bgsWord1 gd.pos.nat 0 0 = gd.pos.nat := by
    unfold bgsWord1; rw [Nat.mod_eq_of_lt (lt_trans (posNat_lt gd.pos) (by decide))]; simp
  have u11 : u.getReg .x11 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 0) := by
    rw [hw1]; exact (show u.getReg .x11 = t.getReg .x8 by simp only [hu, Result.toState_getReg, e5.res, RegFile.get, E.eval]).trans hT.fr.x8
  have hTu : Tr e h k (idx / 2) cur u := ⟨hT.fr.step ur (memAll (resMem rfl t)) (by decide), (ur _ (by decide)).trans hT.x21,
    (ur _ (by decide)).trans hT.x22, (ur _ (by decide)).trans hT.x25, u23, nodeKeep ur hT.nd (by decide), hT.bound⟩
  have ul := nodeKeep ur hl (by decide)
  have ur' := nodeKeep ur hr (by decide)
  have upc : u.pc = Survive.VF_PC_hash_merge_m := rfl
  clear_value u
  refine Sim.bind (mergeCall u upc KIND_BGS_MERKLE 0 _ (idx / 2) k 0 _ _ u10 u11 ul ur') ?_
  rintro v ans ⟨vpc, vm, vr, vme⟩
  rw [u1] at vpc
  have hTv := hTu.step vr vme (by decide)
  have st2 := blk 209 1 e6 rfl (by decide) v (vpc.trans rfl) (by simp [Result.obligs, e6.res, Oblig.all])
  refine Sim.steps st2 1 (by decide) (by decide) ?_
  set w := e6.res.toState v with hw
  have wr : RegsPreserved [.x1] v w := resRegs rfl v
  have wm : ∀ a, w.getMem a = v.getMem a := resMem rfl v
  have w1 : w.getReg .x1 = 0x1940#64 := by simp only [hw, Result.toState_getReg, e6.res, RegFile.get, E.eval]
  have wpc : w.pc = Survive.VF_PC_hout_nodem := rfl
  have hTw := hTv.step wr (memAll wm) (by decide)
  simp only [← wm] at vm
  clear_value w
  obtain ⟨x, st3, xpc, x1, x2, x3, xr, xm⟩ := houtNodeM_spec Survive.codeAt_VF_hout_nodem w wpc ans vm.1 vm.2.1 vm.2.2
  rw [w1] at xpc
  have hTx := hTw.step xr (memAll xm) (by decide)
  refine Sim.steps st3 16 (by decide) le_rfl ?_
  have st4 := blk 210 5 e7 rfl (by decide) x (xpc.trans rfl) (by simp [Result.obligs, e7.res, Oblig.all])
  refine Sim.steps st4 5 (by decide) (by decide) (Sim.pure ?_)
  have yr : RegsPreserved [.x18, .x19, .x20, .x25] x (e7.res.toState x) := resRegs rfl x
  have h25 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := bv_ofNat_add k 1
  refine ⟨⟨hTx.fr.step yr (memAll (resMem rfl x)) (by decide), (yr _ (by decide)).trans hTx.x21, (yr _ (by decide)).trans hTx.x22, ?_,
    (yr _ (by decide)).trans hTx.x23, ?_, inMerkle_merkleNodeOf ans⟩, ?_⟩
  · simp only [Result.toState_getReg, e7.res, RegFile.get, E.eval, BinOp.eval, hTx.x25, h25]
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [Result.toState_getReg, e7.res, RegFile.get, E.eval, x1, x2, x3]
  · simp only [Result.toState_pc, e7.res, E.eval, BinOp.eval, CmpOp.eval, hTx.x25, hTx.x21, h25, bv_ult_eq]
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    by_cases h1 : k + 1 < h
    · rw [if_pos h1, decide_eq_true h1]; rfl
    · rw [if_neg h1, decide_eq_false h1]; rfl

theorem climb_succ (ask : Nat → Nat → Node → Node → Query) (sib : Nat → Node → Node) (n k idx : Nat) (cur : Node) :
    climbM ask sib (n + 1) k idx cur = (do let ans ← hQuery (ask k (idx / 2) (order idx cur (sib k cur)).1 (order idx cur (sib k cur)).2); pure (merkleNodeOf ans)) >>=
      climbM ask sib n (k + 1) (idx / 2) := by
  simp only [climbM, bind_assoc, pure_bind]

/-- The loop: `n + 1` levels left. -/
theorem tree {e : Env gd p} {h : Nat} (hh : h < 36 - 4) : ∀ (n k idx : Nat) (cur : Node) (s : MachineState), k + (n + 1) = h → idx < 4096 →
    Tr e h k idx cur s → s.pc = 0x18c4#64 →
    Sim s (climbM (wireBgsMerkle gd.pos.nat) (sibAt gd.pos p) (n + 1) k idx cur) (87 * (n + 1)) (n + 1) (fun t nd =>
      Tr e h h (idx / 2 ^ (n + 1)) nd t ∧ t.pc = 0x1954#64)
  | 0, k, idx, cur, s, hk, hi, H, hpc => by
    rw [climb_succ]; simp only [climbM]
    refine Sim.mono (Sim.bind (treeB H hpc (by omega) hh hi) (K' := 0) (B' := 0) ?_) (by omega) (by omega) (fun _ _ h => h)
    rintro t nd ⟨hT, tpc⟩
    rw [if_neg (by omega)] at tpc
    refine Sim.pure ⟨?_, tpc⟩
    have : k + 1 = h := by omega
    rw [pow_one, ← this]; rw [← this] at hT; exact hT
  | n + 1, k, idx, cur, s, hk, hi, H, hpc => by
    rw [climb_succ]
    refine Sim.mono (Sim.bind (treeB H hpc (by omega) hh hi) (K' := 87 * (n + 1)) (B' := n + 1) ?_) (by omega) (by omega) (fun _ _ h => h)
    rintro t nd ⟨hT, tpc⟩
    rw [if_pos (by omega)] at tpc
    refine (tree hh n (k + 1) (idx / 2) nd t (by omega) (by omega) hT tpc).mono le_rfl le_rfl ?_
    intro u a hu
    rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at hu

/-- The pair below the root, and the return. -/
theorem tail {e : Env gd p} {h idx : Nat} {cur : Node} {s : MachineState} (H : Tr e h h idx cur s) (hpc : s.pc = 0x1954#64) (hh : h < 36)
    (hi : idx < 4096) :
    ∃ t n c, n ≤ 41 ∧ c ≤ 41 ∧ Steps Survive.verifyImage s n c t ∧ t.pc = e.ra &&& ~~~1#64 ∧ t.getReg .x2 = e.sp + 144#64 ∧
      RegsPreserved (.x2 :: allClob) e.s0 t ∧ MemEqOutside e.rg e.s0 t ∧ NodeRegs t .x10 .x11 .x12 (order idx cur (sibAt gd.pos p h cur)).1 ∧
      NodeRegs t .x13 .x14 .x15 (order idx cur (sibAt gd.pos p h cur)).2 := by
  have start := blk 215 3 f1 rfl (by decide) s hpc trivial
  set y := f1.res.toState s with hy
  have yr : RegsPreserved [.x7] s y := resRegs rfl s
  have Y := H.step yr (memAll (resMem rfl s)) (by decide)
  have ptr : y.getReg .x7 = 0x30a0#64 + BitVec.ofNat 64 h <<< 5 := by
    simp only [hy, Result.toState_getReg, f1.res, RegFile.get, E.eval, BinOp.eval, H.x21, H.x22, BitVec.reduceToNat, Nat.reduceMod]
  have ypc : y.pc = 0x29f0#64 := rfl
  clear_value y
  obtain ⟨va, vb, vc, vd, m1, m2, m3⟩ := sibX Y.fr hh H.bound
  have ob : fRestore.res.obligs y := by
    simp only [Result.obligs, fRestore.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ptr, BitVec.add_zero, va, vb, vc, vd, and_true]
  have st := symRun_sound fRestore (CodeAt.sub Survive.codeAt_helpers 13 13 (by rw [Survive.helperWords_length]; decide)) y ypc ob
  set z := fRestore.res.toState y with hz
  have zr : RegsPreserved [.x5, .x6, .x28, .x29, .x30, .x31] y z := resRegs rfl y
  have Z := Y.step zr (memAll (resMem rfl y)) (by decide)
  have z5 : z.getReg .x5 = nodeLo0 (sibAt gd.pos p h cur) := by
    rw [← m1]
    simp only [hz, Result.toState_getReg, fRestore.res, RegFile.get, E.eval, BinOp.eval, ptr, Y.nd.1, Y.nd.2.1]
    rfl
  have z6 : z.getReg .x6 = nodeLo1 (sibAt gd.pos p h cur) := by
    rw [← m2]
    simp only [hz, Result.toState_getReg, fRestore.res, RegFile.get, E.eval, BinOp.eval, ptr, Y.nd.1, Y.nd.2.1]
    rfl
  have last := blk 222 3 fTest rfl (by decide) z rfl trivial
  have st1 := (start.trans st).trans last
  set u := fTest.res.toState z with hu
  have ur : RegsPreserved [.x7, .x28] z u := resRegs rfl z
  have hTu := Z.step ur (memAll (resMem rfl z)) (by decide)
  have u5 := (ur .x5 (by decide)).trans z5
  have u6 := (ur .x6 (by decide)).trans z6
  have u7 : u.getReg .x7 = BitVec.ofNat 64 (nodeHiBit (sibAt gd.pos p h cur)) := m3
  have upc : u.pc = if idx % 2 = 0 then 0x197c#64 else 0x1998#64 := by
    simp only [hu, Result.toState_pc, fTest.res, E.eval, BinOp.eval, CmpOp.eval, Z.x23]
    rw [and1 idx (by omega)]
    rcases Nat.mod_two_eq_zero_or_one idx with h0 | h0 <;> rw [h0] <;> rfl
  clear_value u
  have n1 := hTu.nd.1
  have n2 := hTu.nd.2.1
  have n3 := hTu.nd.2.2
  have fin : ∀ v : MachineState, Fr e v → v.pc = 0x19b0#64 → Steps Survive.verifyImage v 3 3 (f4.res.toState v) ∧ (f4.res.toState v).pc = e.ra &&& ~~~1#64 ∧
      (f4.res.toState v).getReg .x2 = e.sp + 144#64 ∧ RegsPreserved [.x1, .x2] v (f4.res.toState v) ∧
      ∀ a, (f4.res.toState v).getMem a = v.getMem a := fun v hF hv => by
    have hra := hF.ra
    refine ⟨blk 238 3 f4 rfl (by decide) v hv ?_, ?_, ?_, resRegs rfl v, resMem rfl v⟩
    · simp only [Result.obligs, f4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hF.x2]
      exact e.slotOk (k := 0) (by omega) (by omega)
    · simp only [Result.toState_pc, f4.res, E.eval, BinOp.eval, hF.x2, hra]; rfl
    · simp only [Result.toState_getReg, f4.res, RegFile.get, E.eval, BinOp.eval, hF.x2]
  by_cases h0 : idx % 2 = 0
  · rw [if_pos h0] at upc
    have st2 := blk 225 7 f2 rfl (by decide) u upc (by simp [Result.obligs, f2.res, Oblig.all])
    set w := f2.res.toState u with hw
    have wr : RegsPreserved [.x10, .x11, .x12, .x13, .x14, .x15] u w := resRegs rfl u
    have hTw := hTu.step wr (memAll (resMem rfl u)) (by decide)
    have g1 : NodeRegs w .x10 .x11 .x12 cur := by
      refine ⟨?_, ?_, ?_⟩ <;> simp only [hw, Result.toState_getReg, f2.res, RegFile.get, E.eval, n1, n2, n3]
    have g2 : NodeRegs w .x13 .x14 .x15 (sibAt gd.pos p h cur) := by
      refine ⟨?_, ?_, ?_⟩ <;> simp only [hw, Result.toState_getReg, f2.res, RegFile.get, E.eval, u5, u6, u7]
    have wpc : w.pc = 0x19b0#64 := rfl
    clear_value w
    obtain ⟨s1, s2, s3, s4, s5⟩ := fin w hTw.fr wpc
    simp only [order, if_pos h0]
    exact ⟨_, _, _, by decide, by decide, (st1.trans st2).trans s1, s2, s3, hTw.fr.gp.trans s4 (fun _ h => h) (by decide),
      hTw.fr.mem.trans (memAll s5), nodeKeep s4 g1 (by decide), nodeKeep s4 g2 (by decide)⟩
  · rw [if_neg h0] at upc
    have st2 := blk 232 6 f3 rfl (by decide) u upc (by simp [Result.obligs, f3.res, Oblig.all])
    set w := f3.res.toState u with hw
    have wr : RegsPreserved [.x10, .x11, .x12, .x13, .x14, .x15] u w := resRegs rfl u
    have hTw := hTu.step wr (memAll (resMem rfl u)) (by decide)
    have g1 : NodeRegs w .x10 .x11 .x12 (sibAt gd.pos p h cur) := by
      refine ⟨?_, ?_, ?_⟩ <;> simp only [hw, Result.toState_getReg, f3.res, RegFile.get, E.eval, u5, u6, u7]
    have g2 : NodeRegs w .x13 .x14 .x15 cur := by
      refine ⟨?_, ?_, ?_⟩ <;> simp only [hw, Result.toState_getReg, f3.res, RegFile.get, E.eval, n1, n2, n3]
    have wpc : w.pc = 0x19b0#64 := rfl
    clear_value w
    obtain ⟨s1, s2, s3, s4, s5⟩ := fin w hTw.fr wpc
    simp only [order, if_neg h0]
    exact ⟨_, _, _, by decide, by decide, (st1.trans st2).trans s1, s2, s3, hTw.fr.gp.trans s4 (fun _ h => h) (by decide),
      hTw.fr.mem.trans (memAll s5), nodeKeep s4 g1 (by decide), nodeKeep s4 g2 (by decide)⟩

/-- Entry: save `ra`, load the position, start with round 14. -/
theorem entry {e : Env gd p} {s : MachineState} (hs : e.s0 = s) (hpc : s.pc = Survive.VF_PC_bgs_verify) (hsp : s.getReg .x2 + 18446744073709551472#64 = e.sp)
    (hra : s.getReg .x1 = e.ra) : ∃ t, Steps Survive.verifyImage s 9 9 t ∧ Rh e 14 0 t := by
  have hlo := e.lo
  have hhi := e.hi
  have e0 : e.sp + BitVec.ofNat 64 0 = e.sp := BitVec.add_zero _
  have st1 := blk 0 2 b1 rfl (by decide) s hpc (by
    simp only [Result.obligs, b1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp]
    have := e.slotOk (k := 0) (by omega) (by omega)
    rwa [e0] at this)
  set u := b1.res.toState s with hu
  have ur : RegsPreserved [.x2] s u := resRegs rfl s
  have u2 : u.getReg .x2 = e.sp := by simp only [hu, Result.toState_getReg, b1.res, RegFile.get, E.eval, BinOp.eval, hsp]
  have uo : ∀ b, b ≠ e.sp → u.getMem b = s.getMem b := fun b hb => by
    rw [hu, Result.toState_getMem]
    refine memEval_eq_of_ne _ _ _ fun kv hkv => ?_
    simp only [b1.res, List.mem_singleton] at hkv
    subst hkv
    simp only [Addr.eval, E.eval, hsp]; exact hb
  have ura : u.getMem e.sp = e.ra := by
    simp only [hu, Result.toState_getMem, b1.res, memEval, Addr.eval, E.eval, hsp, if_true, hra]
  have upc : u.pc = 0x1600#64 := rfl
  clear_value u
  have um : MemEqOutside e.rg e.s0 u := fun b hb => by
    rw [hs]
    refine uo b ?_
    rintro rfl
    have := hb (e.sp.toNat, e.sp.toNat + 144) (by simp [Env.rg])
    simp only at this; omega
  have upos : u.getMem 4320#64 = BitVec.ofNat 64 gd.pos.nat := by
    rw [uo _ (fun h => by have := congrArg BitVec.toNat h; rw [← this] at hlo; revert hlo; decide), ← hs]; exact e.dg.pos
  have st2 := blk 2 7 b2 rfl (by decide) u upc (by simp [Result.obligs, b2.res, Oblig.all])
  have vr : RegsPreserved [.x5, .x8, .x9, .x18, .x19, .x20] u (b2.res.toState u) := resRegs rfl u
  have vm : ∀ a, (b2.res.toState u).getMem a = u.getMem a := resMem rfl u
  refine ⟨_, Steps.of_eq (st1.trans st2) rfl rfl, ⟨(vr _ (by decide)).trans u2, ?_, um.trans (memAll vm), (vm _).trans ura, ?_⟩, rfl, ?_,
    fun h => absurd rfl h, fun h => absurd rfl h⟩
  · simp only [Result.toState_getReg, b2.res, RegFile.get, E.eval, upos]
  · rw [hs]; exact ur.trans vr (by decide) (by decide)
  · simp only [Result.toState_getReg, b2.res, RegFile.get, E.eval]

/-- From the top of round 0 to the tree loop. -/
theorem mid {e : Env gd p} {s : MachineState} {cur : Node} (h0 : Lv e 0 s) (hpc : s.pc = 0x189c#64) (hn : NodeRegs s .x18 .x19 .x20 cur) (hc : InMerkle cur) :
    ∃ t, Steps Survive.verifyImage s 10 10 t ∧ Tr e (gd.pos.uLog - 1) 0 (gd.owner 0) cur t ∧ t.pc = 0x18c4#64 := by
  have st0 := blk 169 2 d10 rfl (by decide) s hpc (by simp [Result.obligs, d10.res, Oblig.all])
  have r0 : RegsPreserved [.x9] s (d10.res.toState s) := resRegs rfl s
  have h := h0.toFr.step r0 (memAll (resMem rfl s)) (by decide)
  have hpc' : (d10.res.toState s).pc = 0x18a4#64 := by
    simp only [Result.toState_pc, d10.res, E.eval, BinOp.eval, CmpOp.eval, h0.x9]; decide
  replace hn := nodeKeep r0 hn (by decide)
  generalize d10.res.toState s = s' at *
  have h1 : s'.getMem 4368#64 = BitVec.ofNat 64 (gd.owner 0) := (h.get 4368 (by omega)).trans e.dg.own0
  have h2 : s'.getMem 4376#64 = BitVec.ofNat 64 gd.pos.uLog := (h.get 4376 (by omega)).trans e.dg.uLog
  have hu6 : 4 ≤ gd.pos.uLog ∧ gd.pos.uLog ≤ 6 := by unfold HTPos.uLog HTPos.sh shallow; split_ifs <;> decide
  have st := blk 171 8 e1 rfl (by decide) s' hpc' (by simp [Result.obligs, e1.res, Oblig.all])
  have tr : RegsPreserved [.x5, .x21, .x22, .x23, .x25] s' (e1.res.toState s') := resRegs rfl s'
  refine ⟨_, Steps.of_eq (st0.trans st) rfl rfl, ⟨h.step tr (memAll (resMem rfl s')) (by decide), ?_, ?_, ?_, ?_, nodeKeep tr hn (by decide), hc⟩, rfl⟩
  · simp only [Result.toState_getReg, e1.res, RegFile.get, E.eval, BinOp.eval, h2]
    rw [show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl, bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
      bv_ofNat_toNat_of_lt (by omega)]
  · simp only [Result.toState_getReg, e1.res, RegFile.get, E.eval]
  · simp only [Result.toState_getReg, e1.res, RegFile.get, E.eval]
  · simp only [Result.toState_getReg, e1.res, RegFile.get, E.eval, h1]

/-- The whole routine. -/
theorem whole (MG : MergeSpec) {e : Env gd p} {s : MachineState} (hs : e.s0 = s) (hpc : s.pc = Survive.VF_PC_bgs_verify) (hsp : s.getReg .x2 + 18446744073709551472#64 = e.sp)
    (hra : s.getReg .x1 = e.ra) :
    Sim s (PairedVerify.verifyM PairedVerify.books gd p) 23875 655 (fun t r => t.pc = e.ra &&& ~~~1#64 ∧ t.getReg .x2 = e.sp + 144#64 ∧
      RegsPreserved (.x2 :: allClob) e.s0 t ∧ MemEqOutside e.rg e.s0 t ∧ NodeRegs t .x10 .x11 .x12 r.1 ∧ NodeRegs t .x13 .x14 .x15 r.2) := by
  have hu6 : 4 ≤ gd.pos.uLog ∧ gd.pos.uLog ≤ 6 := by unfold HTPos.uLog HTPos.sh shallow; split_ifs <;> decide
  have how := owner_lt gd 0
  obtain ⟨n, hn⟩ : ∃ n, gd.pos.uLog - 1 = n + 1 := ⟨gd.pos.uLog - 2, by omega⟩
  have hK : sumK (14 + 1) = 23233 ∧ sumB (14 + 1) = 645 := by decide
  obtain ⟨t, st, ht⟩ := entry (e := e) hs hpc hsp hra
  have hE : PairedVerify.verifyM PairedVerify.books gd p = (PairedVerify.rounds PairedVerify.books gd p ROUNDS 0 >>= fun t =>
      (do let ans ← hQuery (wireRootN gd.pos.nat (gd.owner 0) 0 t.1 t.2); pure (merkleNodeOf ans)) >>= fun r =>
      climbM (wireBgsMerkle gd.pos.nat) (sibAt gd.pos p) (gd.pos.uLog - 1) 0 (gd.owner 0) r >>= fun nd =>
      pure (order (gd.owner 0 / 2 ^ (gd.pos.uLog - 1)) nd (sibAt gd.pos p (gd.pos.uLog - 1) nd))) := by
    simp only [PairedVerify.verifyM, bind_assoc, pure_bind]
  rw [hE]
  refine Sim.mono (K := 9 + (sumK (14 + 1) + ((10 + (4 + (1 + (20 + (20 + (5 + 0)))))) + (10 + (87 * (n + 1) + (41 + 0)))))) (B := sumB (14 + 1) + (1 + 0 + (n + 1 + 0))) ?_
    (by omega) (by omega) (fun _ _ h => h)
  refine Sim.steps st 9 le_rfl le_rfl (Sim.bind (rounds MG 14 0 t (by decide) ht) ?_)
  rintro u q hR
  refine Sim.bind (rootN hR) ?_
  rintro u' r ⟨hF, un, hc, upc⟩
  obtain ⟨v, st2, hT, vpc⟩ := mid hF upc un hc
  refine Sim.steps st2 10 le_rfl le_rfl ?_
  rw [hn] at hT ⊢
  refine Sim.bind (tree (by omega) n 0 (gd.owner 0) r v (by omega) (by omega) hT vpc) ?_
  rintro w nd ⟨hW, wpc⟩
  obtain ⟨x, n', c, h1, h2, st3, h3, h4, h5, h6, h7, h8⟩ := tail hW wpc (by omega) (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
  exact Sim.steps st3 41 h1 h2 (Sim.pure ⟨h3, h4, h5, h6, h7, h8⟩)

end ShrincsGolfCandidate.S2769.Machine.FtsVerP

end E1FtsVerTree

section E1FtsVer

/-! # The installed `bgs_verify` and verifier bounds -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

theorem bgsVerify_of (MG : FtsVerP.MergeSpec) : Survive.VerifyTopP.BgsVerifySpec := by
  intro s hpc gd p hro pool hsig hgd hsl hp hsp hhi
  have hdig := hp.2.2.2.2.2.2.1
  have hnon : p.non 4 < 128 := by
    rw [ParsedSig.non, dif_pos (by decide)]
    exact lt_trans (hp.2.1 4) (by decide)
  obtain ⟨h8, hlo, -⟩ := hsp
  have hsub : s.getReg .x2 + 18446744073709551472#64 = BitVec.ofNat 64 ((s.getReg .x2).toNat - 144) := S2795.Machine.VfCommonHelpers.bv_add_neg_imm (k := 144) (by omega)
  have hn : (BitVec.ofNat 64 ((s.getReg .x2).toNat - 144)).toNat = (s.getReg .x2).toNat - 144 := bv_ofNat_toNat_of_lt (by omega)
  let e : FtsVerP.Env gd p := ⟨s, BitVec.ofNat 64 ((s.getReg .x2).toNat - 144), s.getReg .x1, hro, hsig, hgd, hsl, hdig, hnon, by rw [hn]; omega, by rw [hn]; omega,
    by rw [hn]; apply le_trans _ (by decide : Mid.bookBase ≤ Survive.RO_FOLD_ODD); omega,
    by rw [hn]; omega, (Mid.Pack.data_slices pool).1⟩
  refine SimRun.conseq (FtsVerP.whole MG (e := e) rfl hpc hsub rfl) (by decide) ?_
  rintro t r c ⟨⟨h1, h2, h3, h4, h5, h6⟩, hc⟩ _
  refine ⟨⟨h1, fun x hx => ?_, h4.mono fun a ha rng hr => ?_⟩, h5, h6, hc.1⟩
  · by_cases hx2 : x = .x2
    · subst hx2; rw [h2]; exact S2795.Machine.VfCommonHelpers.bv_sub_add_cancel_nat (k := 144) (by omega)
    · exact h3 x (by simp only [List.mem_cons, not_or]; exact ⟨hx2, hx⟩)
  · have hs := ha (stk s 144) (by simp)
    simp only [FtsVerP.Env.rg, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ha _ (by simp)
    · exact ha _ (by simp)
    · simp only [stk] at hs
      simp only [e, hn]; omega

/-- The outstanding merge and hypertree contracts suffice for all verifier obligations. -/
theorem verify_of_merge_ht (MG : FtsVerP.MergeSpec) (HT : Survive.VerifyTopP.HtSpec) (PS : Survive.VerifyTopP.PairedPathSpec)
    {image : Program → Image} (hv : image .verify = Survive.verifyImage) :
    Survive.PairedVerifierOk image ∧
    (Top.sub69 layout69 image).VerificationCycles 550600 ∧
    ∀ (h : Hash) (input : Input Red.Sizes69 .verify),
      (evalWithAnswerFn h ((Top.sub69 layout69 image).run .verify input)).compressions ≤ 2258 := by
  have BG := bgsVerify_of MG
  exact ⟨Survive.progOkP_of BG HT PS hv, Survive.verify_cycles_of BG HT PS hv,
    Survive.verify_compressions_of BG HT PS hv⟩

end ShrincsGolfCandidate.S2769.Machine

end E1FtsVer
end
