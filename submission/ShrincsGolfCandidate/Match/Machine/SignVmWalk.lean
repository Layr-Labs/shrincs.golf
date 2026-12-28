import ShrincsGolfCandidate.Match.Machine.SignVmTree
import ShrincsGolfCandidate.Match.Machine.SignTop
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine.SignVmWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (Node nodeLo0 nodeLo1 nodeHiBit)
open ShrincsGolfCandidate.S2769.Machine.SignVmSafe
open ShrincsGolfCandidate.S2769.Machine.Survive
open Sr Sr.Packed Sr.UO Sr.UO.Guard.Grid
open Sr.Packed.Setup (pair radix changed regs decrement split32)
open Ntt.Pass (w)
open Starts (Parts)
private abbrev W := BitVec.ofNat 64
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
section GridVm
variable {im : Image} {pc : Word} {u d z a n i : Nat} {s t : MachineState}
theorem grid_start_run_safe (hc : CodeAt im pc startCode) (hp : s.pc = pc)
    (hu : 4 ≤ u) (hv : u ≤ 6) (lg : s.getMem 0x1118#64 = W u) :
    ∃ t, SafeSteps im s 14 14 t ∧ t.pc = pc + 56 ∧ t.getReg .x3 = W (fAddr u) ∧
      t.getReg .x4 = W (u + 4) ∧ t.getReg .x5 = 1 ∧ t.getReg .x9 = W (stateAddr 1) ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  have hsf := symRun_safe_reloc startB (by decide) hc s hp (by
    simp only [obligsSafe, startB.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval]; try decide)
  obtain ⟨t, hst, hpost⟩ := start_run hc hp hu hv lg
  exact ⟨_, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
theorem grid_load_safe (hc : CodeAt im pc loadCode) (hp : s.pc = pc)
    (al : a % 8 = 0) (hvm : VM_HI ≤ a) (hi : a + 64 ≤ MEMORY_BYTES) (reg : s.getReg .x3 = W a)
    (dst : s.getReg .x9 = W (stateAddr (2 ^ d))) (inc : s.getReg .x5 = 1)
    (count : s.getReg .x4 = W (n + 1)) (hd : d + n = u + 3) (hn : n + 1 < 2 ^ 64)
    (h : DataAt (records u d (n + 1)) a s) :
    ∃ t, SafeSteps im s 17 17 t ∧ t.pc = pc + 68 ∧ RegsPreserved changed s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ CursorAt t u d 0 ∧ DataAt (records u (d + 1) n) (a + 64) s := by
  have hsf := symRun_safe_reloc loadB (by decide) hc s hp (by
    unfold MEMORY_BYTES at hi
    unfold VM_HI at hvm
    simp only [obligsSafe, loadB.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, reg, W,
      safeAccessValid, safeWordBool, accessValid, rangeValid, MEMORY_BYTES, VM_LO, VM_HI,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega)
  obtain ⟨t, hst, hpost⟩ := load hc hp al hi reg dst inc count hd hn h
  exact ⟨_, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
theorem grid_turn_safe (hc : CodeAt im pc turnCode) (hp : s.pc = pc)
    (hz : z < 2 ^ d) (hi : 2 ^ (d + 1) ≤ 1024) (r : CursorAt s u d z) :
    ∃ t, SafeSteps im s 13 13 t ∧ t.pc = (if z + 1 = 2 ^ d then pc + 52 else pc) ∧
      RegsPreserved changed s t ∧ CursorAt t u d (z + 1) ∧ Row t u d z ∧
      Setup.Frame s t (2 ^ d + z) (2 ^ d + z + 1) := by
  have hpow := pow_succ 2 d
  have hsf := symRun_safe_reloc Setup.loop (by decide) hc s hp (by
    simp only [obligsSafe, Setup.loop.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, r.dst, W,
      stateAddr, safeAccessValid, safeWordBool, accessValid, rangeValid, MEMORY_BYTES, VM_LO, VM_HI,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega)
  obtain ⟨t, hst, hpost⟩ := turn hc hp hz hi r
  exact ⟨_, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
theorem grid_inner_safe {s : MachineState} {z : Nat} (hc : CodeAt im pc turnCode) (hp : s.pc = pc)
    (hz : z < 2 ^ d) (hi : 2 ^ (d + 1) ≤ 1024) (r : CursorAt s u d z) :
    ∃ t, SafeSteps im s (13 * (2 ^ d - z)) (13 * (2 ^ d - z)) t ∧ t.pc = pc + 52 ∧
      RegsPreserved changed s t ∧ t.getReg .x9 = W (stateAddr (2 ^ (d + 1))) ∧
      (∀ j, z ≤ j → j < 2 ^ d → Row t u d j) ∧ Setup.Frame s t (2 ^ d + z) (2 ^ (d + 1)) := by
  obtain ⟨v, run, pv, gv, rr, row, fv⟩ := grid_turn_safe hc hp hz hi r
  have dbl := pow_succ 2 d
  by_cases e : z + 1 = 2 ^ d
  · rw [if_pos e] at pv
    have eq : 2 ^ (d + 1) = 2 ^ d + z + 1 := by omega
    rw [show 2 ^ d - z = 1 by omega, eq]
    exact ⟨v, run, pv, gv, rr.dst, fun j x y => by rw [show j = z by omega]; exact row, fv⟩
  rw [if_neg e] at pv
  obtain ⟨t, rt, pt, gt, dt, rows, ft⟩ := grid_inner_safe hc pv (by omega : z + 1 < 2 ^ d) hi rr
  rw [show 13 * (2 ^ d - z) = 13 + 13 * (2 ^ d - (z + 1)) by omega]
  refine ⟨t, run.trans rt, pt, fun x h => (gt x h).trans (gv x h), dt, ?_,
    Setup.Frame.chain fv ft (by omega) (by omega)⟩
  intro j x y
  by_cases eq : j = z
  · subst j
    exact row.keep (fun q _ h => ft q (by simp; exact Or.inl h)) (by omega)
  exact rows j (by omega) y
termination_by 2 ^ d - z
decreasing_by omega
theorem grid_advance_safe (hc : CodeAt im (pc + 120) nextCode) (hp : s.pc = pc + 120)
    (reg : s.getReg .x3 = W a) (r : s.getReg .x4 = W (n + 1)) (h : n + 1 < 2 ^ 64) :
    ∃ t, SafeSteps im s 3 3 t ∧ t.pc = (if n = 0 then pc + 132 else pc) ∧
      t.getReg .x3 = W (a + 64) ∧ t.getReg .x4 = W n ∧
      RegsPreserved [.x3, .x4] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  have hsf := symRun_safe_reloc nextB (by decide) hc s hp trivial
  obtain ⟨t, hst, hpost⟩ := advance hc hp reg r h
  exact ⟨_, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
theorem grid_levels_safe (hc : CodeAt im pc levelsCode) (hu : 4 ≤ u) (hv : u ≤ 6)
    (hd : d + n = u + 4) (hp : s.pc = (if n = 0 then pc + 132 else pc))
    (al : a % 8 = 0) (hvm : VM_HI ≤ a) (hi : a + 64 * n ≤ MEMORY_BYTES)
    (reg : s.getReg .x3 = W a) (count : s.getReg .x4 = W n)
    (dst : s.getReg .x9 = W (stateAddr (2 ^ d))) (inc : s.getReg .x5 = 1)
    (h : DataAt (records u d n) a s) :
    let cost := 20 * n + 13 * (2 ^ (u + 4) - 2 ^ d)
    ∃ t, SafeSteps im s cost cost t ∧ t.pc = pc + 132 ∧ RegsPreserved regs s t ∧
      (∀ j, d ≤ j → j < u + 4 → ∀ k < 2 ^ j, Row t u j k) ∧ Setup.Frame s t (2 ^ d) (2 ^ (u + 4)) := by
  induction n generalizing s a d with
  | zero =>
    simp only [Nat.add_zero] at hd
    subst d
    simp only [ite_true, Nat.sub_self, Nat.mul_zero, Nat.add_zero] at hp ⊢
    exact ⟨s, SafeSteps.refl _, hp, fun _ _ => rfl, fun _ l h => by omega, fun _ _ => rfl⟩
  | succ n ih =>
    rw [if_neg (by omega)] at hp
    have top : MEMORY_BYTES = 2 ^ 24 := rfl
    have bound := (width hu hv).1
    have next : 2 ^ (d + 1) ≤ 2 ^ (u + 4) := Nat.pow_le_pow_right (by decide) (by omega)
    have dbl := pow_succ 2 d
    have ld : CodeAt im pc loadCode := by
      simpa only [BitVec.add_zero] using
        (show CodeAt im (pc + 0#64) loadCode from CodeAt.sub hc 0 17 (by decide))
    obtain ⟨v, rv, pv, gv, mv, init, data⟩ := grid_load_safe ld hp al hvm (by omega) reg dst inc count
      (by omega) (by omega) h
    obtain ⟨w, rw', pw, gw, dw, rows, fw⟩ := grid_inner_safe
      (show CodeAt im (pc + 68) turnCode from CodeAt.sub hc 17 13 (by decide)) pv
      (by exact Nat.two_pow_pos _) (next.trans bound) init
    rw [Nat.sub_zero] at rw'
    rw [BitVec.add_assoc, show (68 : Word) + 52 = 120 by rfl] at pw
    have same (r : Reg) (hr : r ∉ changed) := (gw _ hr).trans (gv _ hr)
    obtain ⟨y, ry, py, ay, ny, gy, my⟩ := grid_advance_safe (pc := pc) (CodeAt.sub hc 30 3 (by decide)) pw
      ((same .x3 (by decide)).trans reg) ((same .x4 (by decide)).trans count) (by omega)
    have keep : Setup.Frame s y (2 ^ d) (2 ^ (d + 1)) := fun p hp => by rw [my, fw p hp, mv]
    have rest : DataAt (records u (d + 1) n) (a + 64) y := by
      intro j hj
      rw [records_length] at hj
      rw [keep _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [stateAddr]; unfold VM_HI at hvm; omega)]
      exact data j (by rw [records_length]; exact hj)
    obtain ⟨t, rt, pt, gt, out, ft⟩ := ih (by omega : d + 1 + n = u + 4) py (by omega) (by omega)
      (by omega) ay ny ((gy _ (by decide)).trans dw)
      ((gy _ (by decide)).trans ((same _ (by decide)).trans inc)) rest
    dsimp only
    rw [show 20 * (n + 1) + 13 * (2 ^ (u + 4) - 2 ^ d) =
      17 + 13 * 2 ^ d + 3 + (20 * n + 13 * (2 ^ (u + 4) - 2 ^ (d + 1))) by omega]
    refine ⟨t, ((rv.trans rw').trans ry).trans rt, pt, ?_, ?_, Setup.Frame.chain keep ft (by omega) next⟩
    · intro r hr
      have nr := hr
      simp only [regs, List.mem_cons, not_or] at nr
      exact (gt r hr).trans ((gy _ (by simp [nr.1, nr.2.1])).trans
        (same _ (fun h => hr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))))
    · intro j jl jh k hk
      by_cases eq : j = d
      · subst j
        refine (rows k (by omega) hk).keep ?_ (by omega)
        intro q _ hi
        rw [ft q (by simp [stateAddr]; unfold stateAddr at hi; omega), my]
      exact out j (by omega) jh k hk
theorem grid_run_safe (hc : CodeAt im pc code) (hp : s.pc = pc) (hu : 4 ≤ u) (hv : u ≤ 6)
    (lg : s.getMem 0x1118 = W u) (tab : DataAt (fTable u) (fAddr u) s) :
    ∃ t, SafeSteps im s (charge u) (charge u) t ∧ t.pc = pc + 208 ∧ Built s t u := by
  obtain ⟨bound, _, al, _, hi⟩ := width hu hv
  have hvm : VM_HI ≤ fAddr u := by
    interval_cases u <;> decide
  have start : CodeAt im pc startCode := by
    simpa only [BitVec.add_zero] using
      (show CodeAt im (pc + 0#64) startCode from CodeAt.sub hc 0 14 (by decide))
  obtain ⟨v, rv, pv, reg, count, inc, dst, sp, mv⟩ := grid_start_run_safe start hp hu hv lg
  rw [table_eq] at tab
  have data : DataAt (records u 0 (u + 4)) (fAddr u) v := fun j hj => (mv _).trans (tab j hj)
  obtain ⟨w, rw', pw, gw, rows, fw⟩ := grid_levels_safe
    (show CodeAt im (pc + 56) levelsCode from CodeAt.sub hc 14 33 (by decide)) hu hv
    (Nat.zero_add _) (by rw [if_neg (by omega)]; exact pv) al hvm hi reg count dst inc data
  rw [BitVec.add_assoc, show (56 : Word) + 132 = 188 by rfl] at pw
  have bs : CodeAt im (pc + 188) boundsCode := CodeAt.sub hc 47 2 (by decide)
  have by' := symRun_safe_reloc boundsB (by decide) bs w pw trivial
  have py : (boundsB.res.st.toState w (boundsB.res.pc.eval w + (pc + 188 - 0x1000#64))).pc = pc + 196 :=
    bv_reloc_off pc 188 _ 196 (by simp [boundsB.res, E.eval])
  obtain ⟨t, rt, pt, _, gt, zero, ft⟩ := Survive.Release.clear_run_safe
    (show CodeAt im (pc + 196) Sr.Packed.clearCode from CodeAt.sub hc 49 3 (by decide))
    49152 (by decide) 0x9e0000 0xa40000 (by decide) (by decide) rfl (Or.inl (by decide))
    _ py rfl rfl
  refine ⟨t, ((rv.trans rw').trans by').trans rt, ?_, ?_, zero,
    (gt _ (by decide)).trans ((gw _ (by decide)).trans sp), ?_⟩
  · rw [pt, BitVec.add_assoc]; rfl
  · intro j hj k hk
    have le : 2 ^ (j + 1) ≤ 2 ^ (u + 4) := Nat.pow_le_pow_right (by decide) hj
    rw [pow_succ] at le
    refine (rows j (by omega) hj k hk).keep ?_ (by omega)
    intro q _ high
    exact ft q (by simp; unfold stateAddr at high; omega)
  · intro q hq
    simp [writes] at hq
    exact (ft q (by simp; omega)).trans ((fw q (by simp [stateAddr]; omega)).trans (mv _))
end GridVm
section SetupRetryVm
open Loop.Row Loop.Row.Final
theorem setup_run_safe {p : Parts} {gd : PairedVerify.Item} {sk : SecretKey} {msg : Message}
    {top : Scheme.Top} {x : BitVec 256} {fuel i j : Nat} {c : PrefixCache}
    {w2 w1 w0 : Selected} {a2 a1 a0 : Active} {s : MachineState} {im : Image}
    (fit : p.Fits) (hc : CodeAt im 0x6174 setup) (pc : s.pc = 0x6174)
    (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 s) :
    ∃ t, SafeSteps im s 24 24 t ∧ t.pc = 0x6744 ∧ t.getReg .x2 = s.getReg .x2 ∧
      MemEqOutside [(UB, UB + 128)] s t ∧ Packet t gd w0 := by
  obtain ⟨front, tail⟩ := Fold91.split_code hc
  have h1 := symRun_safe_sound argsBlock front s pc (by
    simp only [obligsSafe, argsBlock.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval]; try decide)
  have h2 := symRun_safe_sound initBlock tail (argsBlock.res.toState s) rfl (by
    simp only [obligsSafe, initBlock.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval]; try decide)
  have hsf := h1.trans h2
  have ro := (p.data_at fit input.saved.inp.1).2.1
  have pos : s.getMem 0x10e0 = w gd.pos.nat := input.digest.pos
  have leaf : s.getMem 0x10e8 = w (gd.pos.leafAt 0) := input.digest.leaf 0 (by decide)
  have bound : gd.pos.leafAt 0 < 512 := gd.pos.lf0.isLt
  have hdr : (s.getMem 0x10e8 <<< 12) + w 4 = w (4 + gd.pos.leafAt 0 * 2 ^ 12) := by
    rw [leaf, w, w, w, bv_shl_ofNat_eq _ _ (by decide) (by omega), bv_ofNat_add, Nat.add_comm]
  have tree : s.getMem 0x10e0 >>> 9 = w (htTree 0 gd.pos.nat) := by
    rw [pos, w, bv_shr_ofNat_eq _ _ (Loop.Short.pos_lt gd.pos)]; rfl
  let v := argsBlock.res.toState s
  let u := initBlock.res.toState v
  have m : MemEqOutside [(UB, UB + 128)] s u := by
    intro z h
    have low : z.toNat < UB ∨ UB + 128 ≤ z.toNat := h _ List.mem_cons_self
    rw [show u = initBlock.res.toState v by rfl, Result.toState, SymState.toState_getMem, memEval_eq_of_ne]
    · rfl
    intro kv he
    simp only [initBlock.res, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intro eq <;> subst z <;>
      simp only [Addr.eval] at low <;> revert low <;> decide
  obtain ⟨_, tab, _, clip⟩ := p.table_at fit input.saved.inp.1
  have keep (a : Word) (ha : WDp.Dual.metaBase ≤ a.toNat) :
      u.getMem a = s.getMem a := m a (by simp [UB, WDp.Dual.metaBase] at ha ⊢; omega)
  refine ⟨u, hsf, rfl, rfl, m, ⟨hdr, tree, rfl, rfl, input.carry, rfl, rfl, ?_, ?_,
    (keep _ (by decide)).trans clip.1, (keep _ (by decide)).trans clip.2⟩, rfl, rfl⟩
  · apply Link.ro_frame ro m
    simp [UB, RO_FOLD_ODD]
  · intro k hk
    have cap := hk
    rw [WDp.Dual.lengths.2.1] at cap
    rw [keep _ (by rw [bv_ofNat_toNat_of_lt (by unfold WDp.Dual.metaBase; omega)]; omega)]
    exact tab k hk
theorem retry_run_safe {p : Parts} {gd : PairedVerify.Item} {sk : SecretKey} {msg : Message}
    {top : Scheme.Top} {x : BitVec 256} {fuel i j : Nat} {c : PrefixCache}
    {w2 w1 w0 : Selected} {a2 a1 a0 : Active} {s : MachineState} {im : Image}
    (fit : p.Fits) (hc : CodeAt im 0x673c retryCode)
    (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 s) (pc : s.pc = 0x673c) :
    ∃ t, SafeSteps im s 2 2 t ∧ t.pc = Loop.Resume.exitPC 0x45cc 0 ∧ t.getReg .x2 = 0xfa0000 ∧
      Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t :=
  ⟨_, symRun_safe_sound retryBlock hc s pc trivial, rfl, rfl,
    input.keep fit (fun _ _ => rfl) (Loop.Winner.digest_keep input.digest (fun _ _ _ => rfl))⟩
end SetupRetryVm
section RereadVm
open Loop.Row Loop.Row.Final
def rereadPreCode : List (BitVec 32) := [
  0x00001537#32, 0x0e853283#32, 0x00c29293#32, 0x00428293#32, 0x00553023#32,
  0x0e053283#32, 0x0092d293#32, 0x00553423#32, 0x00060337#32, 0x04033283#32,
  0x00553823#32, 0x04833283#32, 0x00553c23#32, 0x06033283#32, 0x02553023#32,
  0x06833283#32, 0x02553423#32, 0x02053823#32, 0x02053c23#32, 0x00000293#32,
  0x04000593#32, 0x04050613#32]
def rereadCodeVm : List (BitVec 32) := rereadPreCode ++ [0x00000073#32, 0xc80fb06f#32]
theorem rereadCodeVm_length : rereadCodeVm.length = 24 := rfl
shrincs_block rereadPreBlk := symRun {} rereadPreCode 0x6694#64 22
private theorem sh12 : (12#64 : Word).toNat % 64 = 12 := rfl
private theorem sh9 : (9#64 : Word).toNat % 64 = 9 := rfl
private theorem ffit_merkle {h : Nat} {tr : Tr} {v : VT} (hh : 2 ≤ h) (hf : FFit (h + 1) tr v) :
    InMerkle v.val := by
  cases tr with
  | tip _ => cases v <;> exact False.elim hf
  | join _ _ _ _ =>
    cases v with
    | low _ _ _ => exact False.elim hf
    | up val _ _ _ =>
      simp only [FFit, show ¬ h ≤ 1 by omega, ↓reduceIte] at hf
      exact hf.1
private theorem vtAt_node {s : MachineState} {heap : Word} {v : VT} {i : Nat}
    (h : VTAt s heap v i) : NodeAt s (heap + BitVec.ofNat 64 (32 * i)) v.val := by
  cases v with
  | low _ _ _ => exact h.1
  | up _ _ _ _ => exact h.1
private theorem pairF_roots {s : MachineState} {gd : PairedVerify.Item} {q : VT × VT}
    (hpair : PairFAt s 0x60000 gd.pos.uLog q) :
    InMerkle q.1.val ∧ InMerkle q.2.val ∧
    NodeAt s 0x60040#64 q.1.val ∧ NodeAt s 0x60060#64 q.2.val := by
  have hu := FtsSignP.uLog_mem gd.pos
  have hfit := hpair.fit
  have hmk : InMerkle q.1.val ∧ InMerkle q.2.val := by
    cases eq : ftsShape gd.pos.uLog with
    | tip _ => rw [eq] at hfit; exact False.elim hfit
    | join _ _ a b =>
      rw [eq] at hfit
      exact ⟨ffit_merkle (h := gd.pos.uLog + 1) (by omega) hfit.1,
             ffit_merkle (h := gd.pos.uLog + 1) (by omega) hfit.2⟩
  have h1 := vtAt_node hpair.left
  have h2 := vtAt_node hpair.right
  rw [show (0x60000 : Word) + BitVec.ofNat 64 (32 * 2) = 0x60040#64 from by decide] at h1
  rw [show (0x60000 : Word) + BitVec.ofNat 64 (32 * 3) = 0x60060#64 from by decide] at h2
  exact ⟨hmk.1, hmk.2, h1, h2⟩
private theorem reread_pre_eval (s : MachineState) :
    let u := rereadPreBlk.res.toState s
    u.pc = 0x66ec#64 ∧ u.getReg .x5 = 0#64 ∧ u.getReg .x10 = 0x1000#64 ∧
    u.getReg .x11 = 64#64 ∧ u.getReg .x12 = 0x1040#64 ∧
    u.getMem 0x1000#64 = (s.getMem 0x10e8#64 <<< 12) + 4#64 ∧
    u.getMem 0x1008#64 = s.getMem 0x10e0#64 >>> 9 ∧
    u.getMem 0x1010#64 = s.getMem 0x60040#64 ∧
    u.getMem 0x1018#64 = s.getMem 0x60048#64 ∧
    u.getMem 0x1020#64 = s.getMem 0x60060#64 ∧
    u.getMem 0x1028#64 = s.getMem 0x60068#64 ∧
    u.getMem 0x1030#64 = 0#64 ∧ u.getMem 0x1038#64 = 0#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Result.toState_pc, rereadPreBlk.res, E.eval]
  · simp only [Result.toState_getReg, rereadPreBlk.res, RegFile.get, E.eval]
  · simp only [Result.toState_getReg, rereadPreBlk.res, RegFile.get, E.eval]
  · simp only [Result.toState_getReg, rereadPreBlk.res, RegFile.get, E.eval]
  · simp only [Result.toState_getReg, rereadPreBlk.res, RegFile.get, E.eval]
  all_goals
    simp only [Result.toState_getMem, rereadPreBlk.res, memEval, Addr.eval, E.eval, BinOp.eval, sh12, sh9]
    repeat (first | rw [if_true] | rw [if_neg (by decide)])
private theorem add_8_eq :
    (0x60040#64 : Word) + 8#64 = 0x60048#64 ∧
    (0x60060#64 : Word) + 8#64 = 0x60068#64 ∧
    (0x10e0#64 : Word) + 8#64 = 0x10e8#64 ∧
    (0x6694 : Word) + BitVec.ofNat 64 (4 * 22) = 0x66ec#64 ∧
    (0x6694 : Word) + BitVec.ofNat 64 (4 * 23) = 0x66f0#64 ∧
    (0x66ec#64 : Word) + 4#64 = 0x66f0#64 := by decide
private theorem hbuf_addrs :
    (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 0) = 0x1000#64 ∧
    (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 1) = 0x1008#64 ∧
    (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 2) = 0x1010#64 ∧
    (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 3) = 0x1018#64 ∧
    (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 4) = 0x1020#64 ∧
    (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 5) = 0x1028#64 ∧
    (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 6) = 0x1030#64 ∧
    (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 7) = 0x1038#64 := by decide
theorem reread_run_vm {hostIm guestIm : Image} {retPC enterPC : Word}
    (E : VmEngine hostIm guestIm retPC enterPC) (hc : CodeAt guestIm 0x6694 rereadCodeVm)
    {s : MachineState} {gd : PairedVerify.Item} {q : VT × VT} {g : Node} {es : List Node} {ds : List Nat}
    (hpc : s.pc = 0x6694) (hdig : Mid.DigMem s gd) (hpair : PairFAt s 0x60000 gd.pos.uLog q) :
    VmRun E s (askFts gd (some (openFts (PairedVerify.old gd) q g es, ds))) 1000 fun t y c =>
      c.cycles ≤ 1000 ∧ t.pc = 0x1b70#64 ∧ y = some (openFts (PairedVerify.old gd) q g es, ds) ∧
      MemEqOutside [(0x1000, 0x1060), (0x4900, 0x49b8)] s t := by
  open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme in
  obtain ⟨hmk1, hmk2, hq1, hq2⟩ := pairF_roots hpair
  have hpos : s.getMem 0x10e0#64 = w gd.pos.nat := hdig.pos
  have hlf : s.getMem 0x10e8#64 = w (gd.pos.leafAt 0) := by
    have h := hdig.leaf 0 (by decide)
    rw [show (ADDR_POS : Word) + BitVec.ofNat 64 (8 + 8 * 0) = 0x10e8#64 from add_8_eq.2.2.1] at h
    exact h
  have hlf_lt : gd.pos.leafAt 0 < 512 := gd.pos.lf0.isLt
  have hq1_1 : s.getMem 0x60048#64 = nodeLo1 q.1.val := by
    have h := hq1.2.1; rw [add_8_eq.1] at h; exact h
  have hq2_1 : s.getMem 0x60068#64 = nodeLo1 q.2.val := by
    have h := hq2.2.1; rw [add_8_eq.2.1] at h; exact h
  have hhdr : (s.getMem 0x10e8#64 <<< 12) + 4#64 =
      BitVec.ofNat 64 (TAG_H_WOTS + (0 % 16) * 2 ^ 8 + (gd.pos.leafAt 0 % 4096) * 2 ^ 12 +
        (0 % 2 ^ 24) * 2 ^ 24 + nodeHiBit q.1.val * 2 ^ 48 + nodeHiBit q.2.val * 2 ^ 49) := by
    have hsum : TAG_H_WOTS + (0 % 16) * 2 ^ 8 + (gd.pos.leafAt 0 % 4096) * 2 ^ 12 +
        (0 % 2 ^ 24) * 2 ^ 24 + nodeHiBit q.1.val * 2 ^ 48 + nodeHiBit q.2.val * 2 ^ 49 =
        4 + gd.pos.leafAt 0 * 2 ^ 12 := by
      rw [merkle_hiBit_zero hmk1, merkle_hiBit_zero hmk2,
        Nat.mod_eq_of_lt (by omega : gd.pos.leafAt 0 < 4096)]
      unfold TAG_H_WOTS; omega
    rw [hsum, hlf, w, bv_shl_ofNat_eq _ _ (by decide) (by omega),
      show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add, Nat.add_comm]
  have htr : s.getMem 0x10e0#64 >>> 9 = BitVec.ofNat 64 (htTree 0 gd.pos.nat) := by
    rw [hpos, w, bv_shr_ofNat_eq _ _ (Loop.Short.pos_lt gd.pos)]; rfl
  have hsub_pre : CodeAt guestIm 0x6694#64 rereadPreCode := by
    simpa [rereadCodeVm] using (Fold91.split_code hc).1
  have hpre : SafeSteps guestIm s 22 22 (rereadPreBlk.res.toState s) :=
    symRun_safe_sound rereadPreBlk hsub_pre s hpc (by
      simp only [obligsSafe, rereadPreBlk.res, obligAllSafe, obligHoldsSafe, Addr.eval, ShrincsGolfCandidate.M167_2832.Machine.Rv.E.eval]; try decide)
  set u := rereadPreBlk.res.toState s with hu_def
  obtain ⟨hupc, hu5, hu10, hu11, hu12, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7⟩ := reread_pre_eval s
  rw [← hu_def] at hupc hu5 hu10 hu11 hu12 hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm7
  have hm_pre : MemEqOutside [(0x1000, 0x1040)] s u := by
    refine SymState.memEqOutside _ _ fun kv hkv a ha => ?_
    have out := ha _ List.mem_cons_self
    simp only [rereadPreBlk.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rintro rfl <;> simp [Addr.eval] at out
  have hwords : ∀ j < 8, u.getMem (0x1000#64 + BitVec.ofNat 64 (8 * j)) =
      (if j = 0 then BitVec.ofNat 64 (TAG_H_WOTS + (0 % 16) * 2 ^ 8 +
          (gd.pos.leafAt 0 % 4096) * 2 ^ 12 + (0 % 2 ^ 24) * 2 ^ 24 +
          nodeHiBit q.1.val * 2 ^ 48 + nodeHiBit q.2.val * 2 ^ 49)
       else if j = 1 then BitVec.ofNat 64 (htTree 0 gd.pos.nat)
       else if j = 2 then nodeLo0 q.1.val
       else if j = 3 then nodeLo1 q.1.val
       else if j = 4 then nodeLo0 q.2.val
       else if j = 5 then nodeLo1 q.2.val
       else 0) := by
    intro j hj; interval_cases j
    · rw [hbuf_addrs.1, hm0, hhdr]; rfl
    · rw [hbuf_addrs.2.1, hm1, htr]; rfl
    · rw [hbuf_addrs.2.2.1, hm2, hq1.1]; rfl
    · rw [hbuf_addrs.2.2.2.1, hm3, hq1_1]; rfl
    · rw [hbuf_addrs.2.2.2.2.1, hm4, hq2.1]; rfl
    · rw [hbuf_addrs.2.2.2.2.2.1, hm5, hq2_1]; rfl
    · rw [hbuf_addrs.2.2.2.2.2.2.1, hm6]; rfl
    · rw [hbuf_addrs.2.2.2.2.2.2.2, hm7]; rfl
  have hfetch : fetch guestIm u = some (.base .ECALL) :=
    (CodeAt.fetch_at hc 22 0x00000073#32 rfl u (hupc.trans add_8_eq.2.2.2.1.symm)).trans decode_ecall
  have hvalid : hashArgumentsValid u = true :=
    hashArgumentsValid_of u 0x1000#64 0x1040#64 1 hu10 hu11 hu12 le_rfl
      (by decide) (by decide) (by decide) (by decide)
  have hsafe : SafeHash u := by unfold SafeHash; rw [hu10, hu11, hu12]; constructor <;> left <;> decide
  have hq : hashInput u = wireHWots 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) 0 q.1.val q.2.val := by
    unfold wireHWots
    exact hashInput_eq_mkQuery u 0x1000#64 1 le_rfl _ hu10 hu11 (by decide) (by decide) hwords
  have hqb : (wireHWots 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) 0 q.1.val q.2.val).blocks = 1 := by
    unfold wireHWots; exact ShrincsGolfCandidate.S2795.Wire.mkQuery_blocks 1 (by decide) _
  have hhash := VmRun.of_hash (E := E) hfetch hu5 hvalid hsafe hq
  have htop : (openFts (PairedVerify.old gd) q g es).top = (q.1.val, q.2.val) := rfl
  rw [askFts, htop]
  have hbind := hhash.bind (m₂ := 30)
    (P₂ := fun _ _ _ t y c₂ =>
      t.pc = 0x1b70#64 ∧ y = some (openFts (PairedVerify.old gd) q g es, ds) ∧
      c₂.cycles ≤ 30 ∧ MemEqOutside [(0x1040, 0x1060)] u t)
    (fun v ans _ hv _ => by
      obtain ⟨rfl, _⟩ := hv
      have hvpc : (writeHash u ans).pc = 0x66f0#64 := by
        rw [writeHash_pc, hupc, add_8_eq.2.2.2.2.2]
      have hfj : fetch guestIm (writeHash u ans) = some (.base (.JAL .x0 0x1fb480#21)) :=
        (CodeAt.fetch_at hc 23 0xc80fb06f#32 rfl (writeHash u ans)
          (hvpc.trans add_8_eq.2.2.2.2.1.symm)).trans rfl
      have hj : SafeSteps guestIm (writeHash u ans) 1 1
          ((writeHash u ans).setPC ((writeHash u ans).pc + signExtend21 0x1fb480#21)) :=
        SafeSteps.of_j hfj
      have hpc1 : (writeHash u ans).pc + signExtend21 0x1fb480#21 = 0x1b70#64 := by
        rw [hvpc]; decide
      rw [hpc1] at hj
      refine (VmRun.of_steps_val (E := E) (some (openFts (PairedVerify.old gd) q g es, ds)) hj).conseq le_rfl ?_
      rintro t y c₂ ⟨rfl, rfl, _, hc2, _, _⟩ _
      refine ⟨rfl, rfl, hc2, fun a ha => ?_⟩
      have out := ha _ List.mem_cons_self
      apply writeHash_getMem_ne <;> rw [hu12] <;> rintro rfl <;> revert out <;> decide)
  refine (VmRun.steps_then hpre hbind).conseq (by decide) ?_
  rintro t y c ⟨c₀, c', _, hc0c, _, _, ⟨_, ans, c₁, c₂, ⟨_, _, hc1c, _, _⟩, _, ⟨htpc, hy, hc2c, hm_hi⟩, _, rfl⟩, _, rfl⟩ _
  refine ⟨by simp only [ExecCost.add, hqb, ORACLE_QUERY_RISCV_CYCLES] at hc1c ⊢; omega,
    htpc, hy, fun a ha => ?_⟩
  have hlo : a.toNat < 0x1000 ∨ 0x1060 ≤ a.toNat := ha (0x1000, 0x1060) List.mem_cons_self
  have h1 : t.getMem a = u.getMem a := hm_hi a (by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; omega)
  have h2 : u.getMem a = s.getMem a := hm_pre a (by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; omega)
  exact h1.trans h2
end RereadVm
end ShrincsGolfCandidate.S2769.Machine.SignVmWalk
