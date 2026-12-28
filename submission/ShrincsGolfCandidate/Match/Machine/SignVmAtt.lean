import ShrincsGolfCandidate.Match.Machine.HtSignStep
import ShrincsGolfCandidate.Match.Machine.SignVmMid
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine.SignVmAtt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795 (Node skSeedOf TAG_H_WOTS)
open ShrincsGolfCandidate.S2795.Wire (wireHWots)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.SignVmSafe
open ShrincsGolfCandidate.S2769.Machine.Survive
open ShrincsGolfCandidate.S2769.Machine.Survive.Loop
open Ntt.Pass (w)
open Starts (Parts Matrix)
open Fold91 (split_code)
open TreeT (leafSrc leafDst)
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
theorem safe_jump {im : Image} {pc : Word} {ins : BitVec 32} (hc : CodeAt im pc [ins])
    (d : BitVec 21) (dec : decodeInstruction ins = some (.base (.JAL .x0 d)))
    {s : MachineState} (hp : s.pc = pc) :
    SafeSteps im s 1 1 (s.setPC (pc + signExtend21 d)) := by
  have hf : fetch im s = some (.base (.JAL .x0 d)) :=
    (CodeAt.fetch_at hc 0 ins rfl s (hp.trans (BitVec.add_zero pc).symm)).trans dec
  simpa only [hp] using SafeSteps.of_j hf
theorem residue_run_safe {im : Image} {pc : Word} (hc : CodeAt im pc Sr.residueCode)
    (s : MachineState) (hp : s.pc = pc) (v : Node) (m : Nat) (hm : 0 < m) (hu : m ≤ 2^20)
    (hv : InMerkle v ∨ m = 1)
    (lo : s.getReg .x13 = S2795.nodeLo0 v) (hi : s.getReg .x14 = S2795.nodeLo1 v)
    (hd : (s.getReg .x6).toNat = m) (hk : (s.getReg .x7).toNat = 2^64 % m) :
    ∃ t, SafeSteps im s 5 17 t ∧ t.pc = pc + 20 ∧ (t.getReg .x14).toNat = v.toNat % m ∧
      RegsPreserved [.x13,.x14] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hsf := symRun_safe_reloc Sr.residueBlock (by decide) hc s hp trivial
  obtain ⟨t, hst, hpost⟩ := Sr.residue_run hc s hp v m hm hu hv lo hi hd hk
  exact ⟨_, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
section FieldsSafe
variable {p : Parts} {guestIm : Image} {pc : Word} {s : MachineState}
  {sk : SecretKey} {msg : Message} {top : Scheme.Top} {x ans : BitVec 256}
  {fuel i j : Nat} {cache : PrefixCache}
theorem fields_run_safe (h : p.Fits) (base : pc = 0x45cc#64)
    (hu : CodeAt guestIm 0x61d4 Mid.Unpack.code) (hc : Fields.At guestIm pc)
    (hp : s.pc = pc + 412) (live : Live p s sk msg top x fuel i j cache)
    {gd : PairedVerify.Item} {c : Nat} (out : HoutAt s ans) (dec : PairedVerify.read ans = some (gd, c))
    (x12 : s.getReg .x12 = w gd.pos.lf3.val) (x13 : s.getReg .x13 = w gd.pos.lf2.val) :
    ∃ k cyc u, k ≤ 292 ∧ cyc ≤ 355 ∧ SafeSteps guestIm s k cyc u ∧ u.pc = pc + 748 ∧
      Live p u sk msg top x fuel i j cache ∧ Mid.DigMem u gd := by
  have fetchAt : fetch guestIm s = some (.base (.JAL .x1 8)) :=
    (CodeAt.fetch_at hc.enter 0 0x008000ef#32 rfl s (hp.trans (BitVec.add_zero _).symm)).trans rfl
  have jump := SafeSteps.of_jal_ra fetchAt
  rw [hp, BitVec.add_assoc, BitVec.add_assoc] at jump
  let v := (s.setReg .x1 (pc + 416)).setPC (pc + 420)
  change SafeSteps guestIm s 1 1 v at jump
  have rv : RegsPreserved [.x1] s v := by
    intro r hr
    rw [show v = _ from rfl, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by simpa [eq_comm] using hr)]
  have rel : pc + 420 = 0x4770#64 := by rw [base]; rfl
  have rank := hc.ranks
  rw [rel] at rank
  obtain ⟨hr, hl⟩ := Mid.Pack.sign_link hu rank
  rw [← rel] at hr hl
  obtain ⟨ha, rfl⟩ := Fields.item_read dec
  obtain ⟨t, k, cyc, hk, cc, body, ⟨ret, regs, mem⟩, data⟩ := SignVmMid.decodeHmsgFields_run_safe
    (p := pc + 420) hc.body hc.extra hr v rfl ans ha out hl
    ((rv _ (by decide)).trans x12) ((rv _ (by decide)).trans x13)
  have last : t.pc = pc + 412 + 4 := by
    change t.pc = (pc + 416) &&& ~~~1#64 at ret
    rw [← show pc + 412 + 4 = pc + 416 from BitVec.add_assoc pc 412 4] at ret
    have al := hc.enter.2.1
    rw [ret, bv_and_not_one_of_even (by rw [BitVec.toNat_add, show (4 : Word).toNat = 4 from rfl]; omega)]
  have endStep := SafeSteps.of_j (show fetch guestIm t = some (.base (.JAL .x0 332)) from
    (CodeAt.fetch_at hc.enter 1 0x14c0006f#32 rfl t last).trans rfl)
  rw [last, BitVec.add_assoc, BitVec.add_assoc] at endStep
  have same (q : Word) (hq : q.toNat < 0x10e0 ∨ 0x1578 ≤ q.toNat) :
      t.getMem q = s.getMem q := mem q (by simp [CodeW.Dig.M.digestRange, ShrincsGolfCandidate.S2769.Machine.digestRange]; omega)
  have lt : Live p t sk msg top x fuel i j cache := by
    refine live.keep h (rv.trans regs (by decide) (by decide)) (fun q hq => same q (by omega))
      ⟨fun l hl => (same _ ?_).trans (live.suffixAt.1 l hl), (same _ (by decide)).trans live.suffixAt.2⟩
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  refine ⟨_, _, _, by omega, by omega, (jump.trans body).trans endStep, rfl, ?_, ?_⟩
  · exact lt.keep h (fun _ _ => rfl) (fun _ _ => rfl) lt.suffixAt
  · exact ⟨data.pos, data.leaf, data.own0, data.uLog, data.leaves, data.owners, data.words⟩
end FieldsSafe
section ShortSafe
open Retry
variable {im : Image} {p : Parts} {pc : Word} {s t : MachineState}
  {sk : SecretKey} {msg : Message} {top : Scheme.Top} {x : BitVec 256}
  {fuel i j : Nat} {cache : PrefixCache}
theorem short_test_safe (hc : CodeAt im pc Short.test) (hp : s.pc = pc) :
    ∃ t, SafeSteps im s 1 1 t ∧ t.pc = (if s.getReg .x30 = 0#64 then pc + 28 else pc + 4) ∧
      RegsPreserved [] s t ∧ ∀ q, t.getMem q = s.getMem q := by
  have hsf := symRun_safe_reloc Short.testBlock rfl hc s hp trivial
  obtain ⟨t, hst, hpost⟩ := Short.test_run hc hp
  exact ⟨_, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
theorem short_read_safe (hc : CodeAt im (pc + 4) Short.read) (hp : s.pc = pc + 4)
    {start n : Nat} (base : start = 0x18100 ∨ start = 0x18200) (hn : n < 26)
    (len : s.getReg .x30 = w (n + 1)) (ptr : s.getReg .x31 = w start) :
    ∃ t, SafeSteps im s 5 5 t ∧
      t.pc = (if cell s (start + 8 * n) = s.getReg .x29 then pc + 24 else pc) ∧
      t.getReg .x30 = w n ∧ Short.Preserved s t := by
  have dec : s.getReg .x30 + 18446744073709551615#64 = w n := by
    rw [len, w, w, ← bv_ofNat_add, BitVec.add_assoc]; exact BitVec.add_zero _
  have addr : ((s.getReg .x30 + 18446744073709551615#64) <<< 3) + s.getReg .x31 = w (start + 8 * n) := by
    rw [dec, ptr, w, w, bv_shl_ofNat_eq _ _ (by decide) (by omega), bv_ofNat_add, w]; congr 1; omega
  have hsf := symRun_safe_reloc Short.readBlock rfl hc s hp (by
    simp only [obligsSafe, Short.readBlock.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]
    erw [addr]; exact safeAccessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega) (Or.inl (by unfold VM_LO; omega)))
  obtain ⟨t, hst, hpost⟩ := Short.read_run hc hp base hn len ptr
  exact ⟨_, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
theorem short_scan_safe (hc : CodeAt im pc Short.scanCode) (hp : s.pc = pc)
    {start n : Nat} (base : start = 0x18100 ∨ start = 0x18200) (hn : n ≤ 26)
    (len : s.getReg .x30 = w n) (ptr : s.getReg .x31 = w start) :
    ∃ t k, k ≤ 6 * n + 1 ∧ SafeSteps im s k k t ∧ Short.Preserved s t ∧
      t.pc = (if (scan s (fun i => start + 8 * i) (s.getReg .x29) n).isSome then pc + 24 else pc + 28) := by
  obtain ⟨testAt, readAt⟩ := split_code hc
  induction n generalizing s with
  | zero =>
    obtain ⟨v, st, pos, reg, mem⟩ := short_test_safe testAt hp
    rw [len, if_pos rfl] at pos
    exact ⟨_, 1, le_rfl, st, ⟨reg.mono (by decide), mem⟩, pos⟩
  | succ n ih =>
    obtain ⟨v, st, pos, reg, mem⟩ := short_test_safe testAt hp
    rw [len, if_neg (by rw [← BitVec.toNat_inj, w, bv_ofNat_toNat_of_lt (by omega),
      show (0#64).toNat = 0 from rfl]; omega)] at pos
    obtain ⟨u, vu, pu, rem, ku⟩ := short_read_safe readAt pos base hn
      ((reg _ (by decide)).trans len) ((reg _ (by decide)).trans ptr)
    have su : Short.Preserved s u := ⟨reg.trans ku.1 (by decide) (by decide), fun q => (ku.2 q).trans (mem q)⟩
    rw [show cell v (start + 8 * n) = cell s (start + 8 * n) from mem _, reg _ (by decide)] at pu
    rw [scan]
    split
    next eq => rw [if_pos eq] at pu; exact ⟨_, _, by omega, st.trans vu, su, pu⟩
    next ne =>
      rw [if_neg ne] at pu
      obtain ⟨z, k, hk, uz, kz, pz⟩ := ih pu (by omega) rem ((su.1 _ (by decide)).trans ptr)
      refine ⟨_, _, by omega, (st.trans vu).trans uz,
        ⟨su.1.trans kz.1 (by decide) (by decide), fun q => (kz.2 q).trans (su.2 q)⟩, ?_⟩
      have same (n) : scan u (fun i => start + 8 * i) (s.getReg .x29) n =
          scan s (fun i => start + 8 * i) (s.getReg .x29) n := by
        induction n with | zero => rfl | succ n ih => simp only [scan, cell, su.2, ih]; rfl
      rw [su.1 _ (by decide), same] at pz; exact pz
theorem short_scan_from_safe (hc : CodeAt im pc Short.scanCode) (hp : t.pc = pc)
    (same : ∀ q, t.getMem q = s.getMem q) {start addr key : Nat}
    (base : start = 0x18100 ∨ start = 0x18200) (hn : (cell s addr).toNat ≤ 26)
    (x29 : t.getReg .x29 = w key) (len : t.getReg .x30 = cell s addr) (ptr : t.getReg .x31 = w start) :
    ∃ u k, k ≤ 157 ∧ SafeSteps im t k k u ∧ Short.Preserved t u ∧
      u.pc = (if lowerHit s addr start key then pc + 24 else pc + 28) := by
  obtain ⟨u, k, hk, step, fr, pos⟩ := short_scan_safe hc hp base hn
    (by rw [len, w, BitVec.ofNat_toNat, BitVec.setWidth_eq]) ptr
  have eq (n) : scan t (fun i => start + 8 * i) (w key) n =
      scan s (fun i => start + 8 * i) (w key) n := by
    induction n with | zero => rfl | succ n ih => simp only [scan, cell, same, ih]; rfl
  rw [x29, eq] at pos; exact ⟨u, k, by omega, step, fr, pos⟩
theorem short_one_safe (hc : Short.At im pc) (hp : s.pc = pc + 748)
    (a : Live p s sk msg top x fuel i j cache) {gd : PairedVerify.Item} (d : Mid.DigMem s gd) :
    ∃ t k, k ≤ 161 ∧ SafeSteps im s k k t ∧ RegsPreserved Loop.clob s t ∧
      (∀ q, t.getMem q = s.getMem q) ∧ t.getReg .x28 = w gd.pos.nat ∧
      t.pc = (if lowerHit s 0x18058 0x18100 (htTree 0 gd.pos.nat) then pc + 788 else pc + 792) := by
  have step := symRun_safe_reloc Short.firstBlock rfl hc.head s hp (by
    simp only [obligsSafe, Short.firstBlock.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, a.base, a.short]; try decide)
  have size : j ≤ 26 := a.bans.count
  have len := a.bans.b1.1
  have hn : (cell s 0x18058).toNat ≤ 26 := by
    rw [a.bans.b1.2.1, bv_ofNat_toNat_of_lt (by omega)]; omega
  let v := Short.firstBlock.res.st.toState s (Short.firstBlock.res.pc.eval s + (pc + 748 - 0x1000#64))
  change SafeSteps im s 4 4 v at step
  have pos : v.pc = pc + 764 := bv_reloc_off pc 748 4112 764 rfl
  have p28 : v.getReg .x28 = w gd.pos.nat := by
    change s.getMem (s.getReg .x22 + 224#64) = _; rw [a.base]; exact d.pos
  have key : v.getReg .x29 = w (htTree 0 gd.pos.nat) := by
    change v.getReg .x28 >>> 9 = _; rw [p28, w, bv_shr_ofNat_eq _ _ (Short.pos_lt gd.pos)]; rfl
  have cnt : v.getReg .x30 = cell s 0x18058 := by
    change s.getMem (s.getReg .x25 + 18446744073709551448#64) = _; rw [a.short]; rfl
  obtain ⟨t, k, hk, st, fr, last⟩ := short_scan_from_safe hc.one pos (s := s) (fun _ => rfl)
    (Or.inl rfl) hn key cnt a.short
  have rv : RegsPreserved Loop.clob s v := SymState.regsPreserved rfl s _
  rw [BitVec.add_assoc, BitVec.add_assoc] at last
  exact ⟨_, _, by omega, step.trans st, rv.trans fr.1 (fun _ z => z) (by decide), fr.2,
    (fr.1 _ (by decide)).trans p28, last⟩
theorem short_zero_safe (hc : Short.At im pc) (hp : t.pc = pc + 792)
    (a : Live p s sk msg top x fuel i j cache) {key : Nat} (x28 : t.getReg .x28 = w key)
    (reg : RegsPreserved Loop.clob s t) (same : ∀ q, t.getMem q = s.getMem q) :
    ∃ u k, k ≤ 160 ∧ SafeSteps im t k k u ∧ RegsPreserved Loop.clob s u ∧
      (∀ q, u.getMem q = s.getMem q) ∧
      u.pc = (if lowerHit s 0x18060 0x18200 key then pc + 828 else pc + 832) := by
  have short := (reg .x25 (by decide)).trans a.short
  have step := symRun_safe_reloc Short.secondBlock rfl hc.more t hp (by
    simp only [obligsSafe, Short.secondBlock.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, short]; try decide)
  have size : j ≤ 26 := a.bans.count
  have len := a.bans.b0.1
  have hn : (cell s 0x18060).toNat ≤ 26 := by
    rw [a.bans.b0.2.1, bv_ofNat_toNat_of_lt (by omega)]; omega
  let v := Short.secondBlock.res.st.toState t (Short.secondBlock.res.pc.eval t + (pc + 792 - 0x1000#64))
  change SafeSteps im t 3 3 v at step
  have pos : v.pc = pc + 804 := bv_reloc_off pc 792 4108 804 rfl
  have cnt : v.getReg .x30 = cell s 0x18060 := by
    change t.getMem (t.getReg .x25 + 18446744073709551456#64) = _; rw [short, same]; rfl
  have ptr : v.getReg .x31 = w 0x18200 := by
    change t.getReg .x25 + 256#64 = _; rw [short]; rfl
  obtain ⟨u, k, hk, st, fr, last⟩ := short_scan_from_safe hc.zero pos (s := s) same
    (Or.inr rfl) hn (show v.getReg .x29 = w key from x28) cnt ptr
  have rv : RegsPreserved Loop.clob t v := SymState.regsPreserved rfl t _
  rw [BitVec.add_assoc, BitVec.add_assoc] at last
  exact ⟨_, _, by omega, step.trans st,
    reg.trans (rv.trans fr.1 (c := Loop.clob) (fun _ z => z) (by decide)) (fun _ z => z) (fun _ z => z),
    fun q => (fr.2 q).trans (same q), last⟩
theorem short_route_safe (hc : Short.At im pc) (hp : s.pc = pc + 748)
    (a : Live p s sk msg top x fuel i j cache) {gd : PairedVerify.Item} (d : Mid.DigMem s gd) :
    ∃ t k, k ≤ 322 ∧ SafeSteps im s k k t ∧ RegsPreserved Loop.clob s t ∧
      (∀ q, t.getMem q = s.getMem q) ∧ t.pc = (if cache.failed gd.pos then pc + 836 else pc + 860) := by
  obtain ⟨v, k, hk, step, rv, mv, key, pos⟩ := short_one_safe hc hp a d
  rw [← a.bans.failed]
  split at pos
  next b =>
    rw [b, Bool.true_or, if_pos rfl]
    have jump := safe_jump hc.hit1 48 rfl pos
    exact ⟨_, _, by omega, step.trans jump, rv, mv, BitVec.add_assoc pc 788 48⟩
  next b =>
    rw [Bool.eq_false_iff.mpr b, Bool.false_or]
    obtain ⟨u, n, hn, tail, ru, mu, last⟩ := short_zero_safe hc pos a key rv mv
    split at last
    next f =>
      rw [if_pos f]
      exact ⟨_, _, by omega, (step.trans tail).trans (safe_jump hc.hit0 8 rfl last), ru, mu, BitVec.add_assoc pc 828 8⟩
    next f =>
      rw [if_neg f]
      exact ⟨_, _, by omega, (step.trans tail).trans (safe_jump hc.fresh 28 rfl last), ru, mu, BitVec.add_assoc pc 832 28⟩
theorem short_reject_safe (hc : Short.At im pc) (hp : s.pc = pc + 836) (cap : j ≤ REJ_CAP)
    (x21 : s.getReg .x21 = w j) :
    ∃ t, SafeSteps im s 3 3 t ∧ t.pc = (if j + 1 > REJ_CAP then pc + 848 else pc) ∧
      t.getReg .x21 = w (j + 1) ∧ RegsPreserved [.x6, .x21] s t ∧ ∀ q, t.getMem q = s.getMem q := by
  have hsf := symRun_safe_reloc Short.rejectBlock rfl hc.stale s hp trivial
  obtain ⟨t, hst, hpost⟩ := Short.reject_run hc hp cap x21
  exact ⟨_, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
theorem short_stale_safe (hc : Short.At im pc) (hp : s.pc = pc + 836) (cap : j ≤ REJ_CAP)
    (a : Live p s sk msg top x fuel i j cache) :
    ∃ t k, k ≤ 5 ∧ SafeSteps im s k k t ∧
      if j + 1 > REJ_CAP then Loop.Done im t none
      else t.pc = pc ∧ Live p t sk msg top x fuel i (j + 1) cache := by
  obtain ⟨v, run, pos, cnt, reg, mem⟩ := short_reject_safe hc hp cap a.rejected
  split at pos
  next b =>
    obtain ⟨u, vu, exit, service, status⟩ := Release.failure_safe hc.fail pos
    refine ⟨_, _, le_rfl, run.trans vu, ?_⟩
    rw [if_pos b]; exact ⟨exit, service, status, fun _ e => nomatch e⟩
  next b =>
    refine ⟨_, _, by decide, run, ?_⟩
    rw [if_neg b]
    have old := same_bans mem a.bans
    have bans : PrefixAt v (j + 1) cache := by
      refine ⟨by omega, old.b3, old.b2, ⟨old.b1.1.trans (by omega), old.b1.2⟩,
        ⟨old.b0.1.trans (by omega), old.b0.2⟩, fun l hl => ?_⟩
      exact ⟨(old.win l hl).1.trans (by omega), (old.win l hl).2⟩
    refine ⟨pos, ⟨⟨fun i hi => (mem _).trans (a.inp.1 i hi), fun i hi => (mem _).trans (a.inp.2.1 i hi),
      fun i hi => (mem _).trans (a.inp.2.2.1 i hi), a.inp.2.2.2.of_mem_eq mem⟩,
      Release.pair (s := s) (a := 0x20000) (b := 0x20000) (by decide) (fun _ _ => mem _) a.heap,
      a.saves.keep fun q _ _ => mem q, bans, fun lf hl => (mem _).trans (a.carries lf hl),
      ⟨fun i hi => (mem _).trans (a.suffixAt.1 i hi), (mem _).trans a.suffixAt.2⟩, ?_,
      (reg _ (by decide)).trans a.stack, (reg _ (by decide)).trans a.remaining, cnt,
      (reg _ (by decide)).trans a.base, (reg _ (by decide)).trans a.upper,
      (reg _ (by decide)).trans a.lower, (reg _ (by decide)).trans a.short,
      (reg _ (by decide)).trans a.table⟩⟩
    unfold StrideRun.Holds
    rw [reg .x8 (by decide), reg .x9 (by decide), reg .x18 (by decide), reg .x19 (by decide)]
    exact a.salt
end ShortSafe
section ResumeSafe
open Retry
variable {im : Image} {p : Parts} {pc : Word} {s t : MachineState}
  {sk : SecretKey} {msg : Message} {top : Scheme.Top} {x : BitVec 256}
  {fuel i j : Nat} {cache : PrefixCache} {gd : PairedVerify.Item} {pos : HTPos}
theorem resume_save_safe (hc : Resume.At im pc) (hp : s.pc = pc + 860)
    (a : Live p s sk msg top x fuel i j cache) (d : Mid.DigMem s gd) :
    ∃ t, SafeSteps im s 10 10 t ∧ t.pc = pc + 1180 ∧ Resume.Spill t x fuel i j gd.pos ∧
      MemEqOutside [(0x1a000, 0x1a038)] s t ∧ t.getReg .x2 = s.getReg .x2 := by
  let v := Resume.saveBlock.res.st.toState s (Resume.saveBlock.res.pc.eval s + (pc + 860 - 0x1000#64))
  have run : SafeSteps im s 9 9 v := symRun_safe_reloc Resume.saveBlock rfl hc.saveAt s hp (by
    simp only [obligsSafe, Resume.saveBlock.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, a.base]; try decide)
  have hsf := run.trans (safe_jump hc.skipAt 284 rfl (bv_reloc_off pc 860 4132 896 rfl))
  obtain ⟨t, hst, hpost⟩ := Resume.save_run hc hp a d
  exact ⟨_, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
theorem resume_begin_safe (fit : p.Fits) (hc : Resume.At im pc) (hp : s.pc = pc + 860)
    (a : Live p s sk msg top x fuel i j cache) (d : Mid.DigMem s gd) :
    ∃ t, SafeSteps im s 10 10 t ∧ t.pc = pc + 1180 ∧ Resume.Saved p t sk msg top x fuel i j gd.pos ∧
      PrefixAt t j cache ∧ Mid.DigMem t gd ∧ t.getReg .x2 = 0xfa0000 := by
  obtain ⟨t, run, last, sp, fr, stack⟩ := resume_save_safe hc hp a d
  have keep (q : Word) (hq : q.toNat < 0x1a000 ∨ 0x1a038 ≤ q.toNat) := fr q (by simpa)
  refine ⟨_, run, last, ⟨sp, Release.inputs fit a.inp (fun q hq => keep q (by omega)),
    Release.pair (a := 0x20000) (b := 0x20000) (s := s) (by decide) ?_ a.heap,
    a.saves.keep (fun q lo _ => keep q (by omega)), fun l hl => (keep _ ?_).trans (a.carries l hl)⟩,
    a.bans.keep ?_, Winner.digest_keep d (fun q _ hi => keep q (by omega)), stack.trans a.stack⟩
  · intro k hk; change k < 4096 at hk; apply keep; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  · rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  · intro k hk; apply keep; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
theorem resume_bit_safe (hc : Resume.At im pc) (hp : s.pc = pc + 1032) {k a : Nat} (hk : k < 2 ^ 18)
    (ha : a = 0x10000 ∨ a = 0x10040) (key : s.getReg .x28 = w k) (addr : s.getReg .x29 = w a) :
    ∃ t, SafeSteps im s 8 8 t ∧ t.pc = pc + 1064 ∧
      cell t (a + 8 * (k / 64)) = cell s (a + 8 * (k / 64)) ||| (1#64 <<< (k % 64)) ∧
      ∀ q : Word, q ≠ w (a + 8 * (k / 64)) → t.getMem q = s.getMem q := by
  have eq : ((s.getReg .x28 >>> 6) <<< 3) + s.getReg .x29 = w (a + 8 * (k / 64)) := by
    rw [key, addr]; exact Gate.bitA k a (by omega)
  have hsf := symRun_safe_reloc Resume.setBlock rfl hc.setAt s hp (by
    simp only [obligsSafe, Resume.setBlock.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]
    erw [eq]; exact safeAccessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega) (Or.inl (by unfold VM_LO; omega)))
  obtain ⟨t, hst, hpost⟩ := Resume.bit_run hc hp hk ha key addr
  exact ⟨_, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
theorem resume_push_safe (hc : Resume.At im pc) (hp : s.pc = pc + 1004) {n a b : Nat} (hn : n < 26)
    (ha : a = 0x18100 ∨ a = 0x18200) (hb : b = 0x18058 ∨ b = 0x18060)
    (addr : s.getReg .x29 = w a) (len : s.getReg .x30 = w b) (cnt : cell s b = w n) :
    ∃ t, SafeSteps im s 7 7 t ∧ t.pc = pc + 1064 ∧ cell t b = w (n + 1) ∧
      cell t (a + 8 * n) = s.getReg .x28 ∧
      ∀ q : Word, q ≠ w (a + 8 * n) → q ≠ w b → t.getMem q = s.getMem q := by
  have get : s.getMem (s.getReg .x30) = w n := by rw [len]; exact cnt
  have eq : (s.getMem (s.getReg .x30) <<< 3) + s.getReg .x29 = w (a + 8 * n) := by
    rw [get, addr, w, w, bv_shl_ofNat_eq _ _ (by decide) (by omega), bv_ofNat_add, w]; congr 1; omega
  let v := Resume.pushBlock.res.st.toState s (Resume.pushBlock.res.pc.eval s + (pc + 1004 - 0x1000#64))
  have run : SafeSteps im s 6 6 v := symRun_safe_reloc Resume.pushBlock rfl hc.pushAt s hp (by
    simp only [obligsSafe, Resume.pushBlock.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]
    erw [eq, len]
    constructor <;> exact safeAccessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega) (Or.inl (by unfold VM_LO; omega)))
  have hsf := run.trans (safe_jump hc.joinPushAt 36 rfl (bv_reloc_off pc 1004 4120 1028 rfl))
  obtain ⟨t, hst, hpost⟩ := Resume.push_run hc hp hn ha hb addr len cnt
  exact ⟨_, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
theorem resume_mark_safe (hc : Resume.At im pc) {l : Nat} (hl : l < 4) (hp : s.pc = Resume.exitPC pc l)
    (h : Resume.Pending s j cache) (key : cell s 0x1a030 = w pos.nat) :
    ∃ t, SafeSteps im s 14 14 t ∧ t.pc = pc + 1064 ∧ Resume.Change s t ∧
      PrefixAt t (j + 1) (cache.mark pos l) := by
  have bound := Short.pos_lt pos
  have b0 : pos.lf0.val < 512 := pos.lf0.isLt
  have b1 : pos.lf1.val < 992 := pos.lf1.isLt
  have b2 : pos.lf2.val < 512 := pos.lf2.isLt
  have b3 : pos.lf3.val < 412 := pos.lf3.isLt
  have q2 : pos.nat / 2^19 = 512 * pos.lf3.val + pos.lf2.val := by unfold HTPos.nat; omega
  have q3 : pos.nat / 2^28 = pos.lf3.val := by unfold HTPos.nat; omega
  have hcap : j + 1 ≤ 26 := h.prefixAt.count
  obtain ⟨t_orig, hst_orig, hpost_orig⟩ := Resume.mark_run hc hl hp h key
  suffices hsf : ∃ t, SafeSteps im s 14 14 t by
    obtain ⟨t, ht⟩ := hsf
    exact ⟨_, Steps.det ht.toSteps hst_orig ▸ ht, hpost_orig⟩
  interval_cases l
  · let v := Resume.key0Block.res.st.toState s (Resume.key0Block.res.pc.eval s + (pc + 900 - 0x1000#64))
    have step : SafeSteps im s 6 6 v := symRun_safe_reloc Resume.key0Block rfl hc.key0At s hp (by
      simp only [obligsSafe, Resume.key0Block.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval]; try decide)
    have jump := safe_jump hc.go0At 80 rfl (s := v) (bv_reloc_off pc 900 4120 924 rfl)
    have h0 := h.zero
    obtain ⟨t, run, _⟩ := resume_push_safe (n := cache.bad0.length) (a := 0x18200) (b := 0x18060)
      hc (s := v.setPC (pc + 924 + signExtend21 80)) (BitVec.add_assoc pc 924 80) (by omega)
      (by decide) (by decide) rfl rfl h.prefixAt.b0.2.1
    exact ⟨t, (step.trans jump).trans run⟩
  · let v := Resume.key1Block.res.st.toState s (Resume.key1Block.res.pc.eval s + (pc + 928 - 0x1000#64))
    have step : SafeSteps im s 6 6 v := symRun_safe_reloc Resume.key1Block rfl hc.key1At s hp (by
      simp only [obligsSafe, Resume.key1Block.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval]; try decide)
    have jump := safe_jump hc.go1At 52 rfl (s := v) (bv_reloc_off pc 928 4120 952 rfl)
    have h1 := h.one
    obtain ⟨t, run, _⟩ := resume_push_safe (n := cache.bad1.length) (a := 0x18100) (b := 0x18058)
      hc (s := v.setPC (pc + 952 + signExtend21 52)) (BitVec.add_assoc pc 952 52) (by omega)
      (by decide) (by decide) rfl rfl h.prefixAt.b1.2.1
    exact ⟨t, (step.trans jump).trans run⟩
  · let v := Resume.key2Block.res.st.toState s (Resume.key2Block.res.pc.eval s + (pc + 956 - 0x1000#64))
    have step : SafeSteps im s 5 5 v := symRun_safe_reloc Resume.key2Block rfl hc.key2At s hp (by
      simp only [obligsSafe, Resume.key2Block.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval]; try decide)
    have jump := safe_jump hc.go2At 56 rfl (s := v) (bv_reloc_off pc 956 4116 976 rfl)
    have eq : cell s 0x1a030 >>> 19 = w (512 * pos.lf3.val + pos.lf2.val) := by
      rw [key, w, bv_shr_ofNat_eq _ _ bound, q2]
    obtain ⟨t, run, _⟩ := resume_bit_safe hc (s := v.setPC (pc + 976 + signExtend21 56))
      (BitVec.add_assoc pc 976 56) (k := 512 * pos.lf3.val + pos.lf2.val) (a := 0x10040)
      (by omega) (Or.inr rfl) eq rfl
    exact ⟨t, (step.trans jump).trans run⟩
  · let v := Resume.key3Block.res.st.toState s (Resume.key3Block.res.pc.eval s + (pc + 980 - 0x1000#64))
    have step : SafeSteps im s 5 5 v := symRun_safe_reloc Resume.key3Block rfl hc.key3At s hp (by
      simp only [obligsSafe, Resume.key3Block.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval]; try decide)
    have jump := safe_jump hc.go3At 32 rfl (s := v) (bv_reloc_off pc 980 4116 1000 rfl)
    have eq : cell s 0x1a030 >>> 28 = w pos.lf3.val := by
      rw [key, w, bv_shr_ofNat_eq _ _ bound, q3]
    obtain ⟨t, run, _⟩ := resume_bit_safe hc (s := v.setPC (pc + 1000 + signExtend21 32))
      (BitVec.add_assoc pc 1000 32) (k := pos.lf3.val) (a := 0x10000)
      (by omega) (Or.inl rfl) eq rfl
    exact ⟨t, (step.trans jump).trans run⟩
theorem resume_reject_safe (hc : Resume.At im pc) (hp : s.pc = pc + 1156) (cap : j ≤ REJ_CAP)
    (x21 : s.getReg .x21 = w j) :
    ∃ t, SafeSteps im s 3 3 t ∧ t.pc = (if j + 1 > REJ_CAP then pc + 1168 else pc) ∧
      t.getReg .x21 = w (j + 1) ∧ RegsPreserved [.x6, .x21] s t ∧ ∀ q, t.getMem q = s.getMem q := by
  have hsf := symRun_safe_reloc Resume.rejectBlock rfl hc.rejectAt s hp trivial
  obtain ⟨t, hst, hpost⟩ := Resume.reject_run hc hp cap x21
  exact ⟨_, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
theorem resume_restore_safe (fit : p.Fits) (hc : Resume.At im pc) (hp : s.pc = pc + 1064)
    (cap : j ≤ REJ_CAP) (a : Resume.Saved p s sk msg top x fuel i j pos)
    (h : PrefixAt s (j + 1) cache) :
    ∃ t k, k ≤ 28 ∧ SafeSteps im s k k t ∧
      if j + 1 > REJ_CAP then Loop.Done im t none
      else t.pc = pc ∧ Live p t sk msg top x fuel i (j + 1) cache := by
  let v := Resume.restoreBlock.res.st.toState s (Resume.restoreBlock.res.pc.eval s + (pc + 1064 - 0x1000#64))
  have run : SafeSteps im s 23 23 v := symRun_safe_reloc Resume.restoreBlock rfl hc.restoreAt s hp (by
    simp only [obligsSafe, Resume.restoreBlock.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval]; try decide)
  have last : v.pc = pc + 1156 := bv_reloc_off pc 1064 4188 1156 rfl
  have fr : MemEqOutside [(0x1018, 0x1040)] s v := by
    exact SymState.memEqOutside _ _ fun kv hkv q hq => by
      have out := hq _ (List.mem_singleton.2 rfl)
      simp only [Resume.restoreBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl <;> rintro rfl <;> simp [Addr.eval] at out
  have suf : StrideRun.Suffix v msg := by
    refine ⟨?_, rfl⟩
    intro l hl; interval_cases l
    · exact a.inp.2.2.1 0 (by decide)
    · exact a.inp.2.2.1 1 (by decide)
    · exact a.inp.2.2.1 2 (by decide)
    · exact a.inp.2.2.1 3 (by decide)
  obtain ⟨t, re, pos', cnt, reg, mem⟩ := resume_reject_safe hc last cap a.spill.rejected
  split at pos'
  next b =>
    obtain ⟨u, vu, exit, service, status⟩ := Release.failure_safe hc.endFailAt pos'
    refine ⟨_, _, le_rfl, (run.trans re).trans vu, ?_⟩
    rw [if_pos b]; exact ⟨exit, service, status, fun _ e => nomatch e⟩
  next b =>
    refine ⟨_, _, by decide, run.trans re, ?_⟩
    rw [if_neg b]
    have keep (q : Word) (hq : q.toNat < 0x1018 ∨ 0x1040 ≤ q.toNat) :=
      (mem q).trans (fr q (by simpa))
    have stable := a.keep fit (t := t) fun q hq => keep q (by omega)
    have bans := h.keep (t := t) (fun d hd => keep _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
    refine ⟨pos', ⟨stable.inp, stable.heap, stable.saves, bans, stable.carries,
      ⟨fun l hl => (mem _).trans (suf.1 l hl), (mem _).trans suf.2⟩, ?_,
      (reg _ (by decide)).trans rfl, (reg _ (by decide)).trans a.spill.remaining, cnt,
      (reg _ (by decide)).trans rfl, (reg _ (by decide)).trans rfl, (reg _ (by decide)).trans rfl,
      (reg _ (by decide)).trans rfl, (reg _ (by decide)).trans rfl⟩⟩
    unfold StrideRun.Holds
    rw [reg .x8 (by decide), reg .x9 (by decide), reg .x18 (by decide), reg .x19 (by decide)]
    exact ⟨a.spill.salt, a.spill.step⟩
theorem resume_failure_safe (fit : p.Fits) (hc : Resume.At im pc) {l : Nat}
    (hl : l < 4) (hp : s.pc = Resume.exitPC pc l) (cap : j ≤ REJ_CAP)
    (a : Resume.Saved p s sk msg top x fuel i j pos) (h : Resume.Pending s j cache) :
    ∃ t k, k ≤ 42 ∧ SafeSteps im s k k t ∧
      if j + 1 > REJ_CAP then Loop.Done im t none
      else t.pc = pc ∧ Live p t sk msg top x fuel i (j + 1) (cache.mark pos l) := by
  obtain ⟨u, r, pu, fr, bans⟩ := resume_mark_safe hc hl hp h a.spill.key
  obtain ⟨t, k, hk, re, out⟩ := resume_restore_safe fit hc pu cap (a.keep fit (fun q hq => fr q (by omega))) bans
  exact ⟨_, _, by omega, r.trans re, out⟩
end ResumeSafe
section WinnerVm
open Retry Winner Fold91
variable {im hostIm guestIm : Image} {retPC enterPC pc : Word} {s t : MachineState}
  {gd : PairedVerify.Item} {cache : PrefixCache} {j : Nat} {l : Fin 3} {n tree lf : Nat} {co : List Nat}
theorem winner_head_safe (hc : CodeAt im pc (Winner.head l)) (hp : s.pc = pc) (dg : Mid.DigMem s gd) :
    ∃ t, SafeSteps im s 9 9 t ∧ t.pc = pc + 36 ∧ t.getReg .x2 = s.getReg .x2 ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x18 = w (htTree l gd.pos.nat) ∧
      t.getReg .x19 = w (gd.pos.leafAt l) ∧ t.getReg .x30 = cell s (0x18040 + 8 * l) ∧
      t.getReg .x31 = w (recordAt l 0) ∧ t.getReg .x7 = w 0x21000 := by
  obtain ⟨t, hst, hpost⟩ := Winner.head_run hc hp dg
  suffices ∃ u, SafeSteps im s 9 9 u by
    obtain ⟨u, hu⟩ := this; exact ⟨_, Steps.det hu.toSteps hst ▸ hu, hpost⟩
  fin_cases l
  · exact ⟨_, symRun_safe_reloc Winner.h0 rfl hc s hp (by simp only [obligsSafe, Winner.h0.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval]; try decide)⟩
  · exact ⟨_, symRun_safe_reloc Winner.h1 rfl hc s hp (by simp only [obligsSafe, Winner.h1.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval]; try decide)⟩
  · exact ⟨_, symRun_safe_reloc Winner.h2 rfl hc s hp (by simp only [obligsSafe, Winner.h2.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval]; try decide)⟩
theorem winner_read_safe (hc : CodeAt im (pc + 4) Winner.read) (hp : s.pc = pc + 4)
    (hn : n < 26) (len : s.getReg .x30 = w (n + 1)) (ptr : s.getReg .x31 = w (recordAt l 0))
    (stride : s.getReg .x7 = w 0x21000) :
    ∃ t, SafeSteps im s 5 8 t ∧
      t.pc = (if cell s (recordAt l n) = s.getReg .x18 then pc + 24 else pc) ∧
      t.getReg .x30 = w n ∧ t.getReg .x20 = w (recordAt l n) ∧ Winner.Keep s t := by
  have dec : s.getReg .x30 + 18446744073709551615#64 = w n := by
    rw [len, w, w, ← bv_ofNat_add, BitVec.add_assoc]; exact BitVec.add_zero _
  have addr : (s.getReg .x30 + 18446744073709551615#64) * s.getReg .x7 + s.getReg .x31 = w (recordAt l n) := by
    rw [dec, stride, ptr, w, w, w, w, bv_ofNat_mul, bv_ofNat_add]; congr 1; unfold recordAt base SFit.retry; omega
  have hsf := symRun_safe_reloc Winner.rd rfl hc s hp (by
    simp only [obligsSafe, Winner.rd.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]
    erw [addr]; unfold recordAt base SFit.retry
    exact safeAccessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega) (Or.inl (by unfold VM_LO; omega)))
  obtain ⟨t, hst, hpost⟩ := Winner.read_run hc hp hn len ptr stride
  exact ⟨_, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
theorem winner_scan_safe (hc : CodeAt im pc Winner.probe) (hp : t.pc = pc)
    (same : ∀ a, t.getMem a = s.getMem a) (hn : n ≤ 26)
    (key : t.getReg .x18 = w tree) (len : t.getReg .x30 = w n)
    (ptr : t.getReg .x31 = w (recordAt l 0)) (stride : t.getReg .x7 = w 0x21000) :
    ∃ u k c, k ≤ 6 * n + 1 ∧ c ≤ 9 * n + 1 ∧ SafeSteps im t k c u ∧ Winner.Keep t u ∧
      Winner.ExitAt pc l u (scan s (recordAt l) (w tree) n) := by
  obtain ⟨testAt, readAt⟩ := split_code hc
  induction n generalizing t with
  | zero =>
    obtain ⟨v, st, pos, reg, mem⟩ := short_test_safe testAt hp
    rw [len, if_pos rfl] at pos
    exact ⟨_, 1, 1, le_rfl, le_rfl, st, ⟨reg.mono (by decide), mem⟩, pos⟩
  | succ n ih =>
    obtain ⟨v, st, pos, reg, mem⟩ := short_test_safe testAt hp
    rw [len, if_neg (by rw [← BitVec.toNat_inj, w, bv_ofNat_toNat_of_lt (by omega),
      show (0#64).toNat = 0 from rfl]; omega)] at pos
    obtain ⟨u, vu, pu, rem, addr, ku⟩ := winner_read_safe readAt pos hn ((reg _ (by decide)).trans len)
      ((reg _ (by decide)).trans ptr) ((reg _ (by decide)).trans stride)
    have tu : Winner.Keep t u := ⟨reg.trans ku.1 (by decide) (by decide), fun q => (ku.2 q).trans (mem q)⟩
    rw [show cell v (recordAt l n) = cell s (recordAt l n) from (mem _).trans (same _), reg _ (by decide), key] at pu
    rw [scan]
    split
    next eq => rw [if_pos eq] at pu; exact ⟨_, _, _, by omega, by omega, st.trans vu, tu, pu, addr⟩
    next ne =>
      rw [if_neg ne] at pu
      obtain ⟨z, k, c, hk, cc, uz, kz, pz⟩ := ih pu (fun q => (tu.2 q).trans (same q)) (by omega)
        ((tu.1 _ (by decide)).trans key) rem ((tu.1 _ (by decide)).trans ptr)
        ((tu.1 _ (by decide)).trans stride)
      exact ⟨_, _, _, by omega, by omega, (st.trans vu).trans uz,
        ⟨tu.1.trans kz.1 (by decide) (by decide), fun q => (kz.2 q).trans (tu.2 q)⟩, pz⟩
theorem winner_lookup_safe (hc : CodeAt im pc (Winner.code l)) (hp : s.pc = pc)
    (dg : Mid.DigMem s gd) (a : PrefixAt s j cache) :
    ∃ t k c, k ≤ 166 ∧ c ≤ 244 ∧ SafeSteps im s k c t ∧
      t.getReg .x2 = s.getReg .x2 ∧ (∀ q, t.getMem q = s.getMem q) ∧
      t.getReg .x18 = w (htTree l gd.pos.nat) ∧ t.getReg .x19 = w (gd.pos.leafAt l) ∧
      Winner.Result pc s t l (htTree l gd.pos.nat) (cache.wins.lookup (l.val, htTree l gd.pos.nat)) := by
  obtain ⟨h, r⟩ := split_code hc
  obtain ⟨v, sv, pv, sp, m, key, lf, len, ptr, stride⟩ := winner_head_safe h hp dg
  have cap : j ≤ 26 := a.count
  have wl := a.win l l.isLt
  have hn : (cell s (0x18040 + 8 * l)).toNat ≤ 26 := by
    rw [wl.2.1, bv_ofNat_toNat_of_lt (by omega)]; omega
  obtain ⟨t, k, c, hk, cc, vt, keep, out⟩ := winner_scan_safe r pv m hn key
    (by rw [len, w, BitVec.ofNat_toNat, BitVec.setWidth_eq]) ptr stride
  refine ⟨_, _, _, by omega, by omega, sv.trans vt, (keep.1 _ (by decide)).trans sp,
    fun q => (keep.2 q).trans (m q), (keep.1 _ (by decide)).trans key, (keep.1 _ (by decide)).trans lf, ?_⟩
  have ht := lt_of_le_of_lt (Nat.div_le_self gd.pos.nat (2 ^ (htBitOffset l + htHeight l))) (Short.pos_lt gd.pos)
  have f := a.lookup (tree := htTree l gd.pos.nat) l.isLt ht
  cases hidx : scan s (recordAt l) (w (htTree l gd.pos.nat)) (cell s (0x18040 + 8 * l)).toNat with
  | none =>
    rw [hidx] at f out
    cases e : cache.wins.lookup (l.val, htTree l gd.pos.nat) <;> rw [e] at f
    · exact out.trans (BitVec.add_assoc pc 36 28)
    · contradiction
  | some i =>
    rw [hidx] at f out
    cases e : cache.wins.lookup (l.val, htTree l gd.pos.nat) <;> rw [e] at f
    · contradiction
    · exact ⟨out.1.trans (BitVec.add_assoc pc 36 24), i, lt_of_lt_of_le (Winner.index_lt _ _ _ _ _ hidx) hn, out.2, f⟩
theorem winner_params_safe (hc : CodeAt im 0x5020 Winner.helpers) (hp : s.pc = Winner.helperPC l)
    (leaf : s.getReg .x19 = w lf) :
    ∃ t k, k ≤ 18 ∧ SafeSteps im s k (k + 6) t ∧ t.pc = 0x50ac ∧ t.getReg .x1 = s.getReg .x1 ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x18 = s.getReg .x18 ∧
      t.getReg .x19 = s.getReg .x19 ∧ t.getReg .x20 = s.getReg .x20 ∧
      (∀ a, t.getMem a = s.getMem a) ∧ Winner.Params l lf t := by
  obtain ⟨t, k, hk, hst, hpost⟩ := Winner.params_loop hc hp leaf
  have last : CodeAt im 0x5088 Winner.initSuffix := CodeAt.sub hc 26 9 (by decide)
  fin_cases l
  · have pre := symRun_safe_reloc Winner.p0 rfl (CodeAt.sub hc 18 8 (by decide)) s hp trivial
    let v := Winner.p0.res.st.toState s (Winner.p0.res.pc.eval s + (0x5068#64 - 0x1000#64))
    have post := symRun_safe_reloc Winner.initEnd rfl last v rfl trivial
    have hsf := pre.trans post
    refine ⟨_, 17, by decide, hsf, ?_⟩
    have dst : s.getReg .x19 * 72#64 + 0xd4000#64 = w (leafDst lf) := by
      change s.getReg .x19 * w 72 + w 0xd4000 = _; rw [leaf, w, w, w, w, bv_ofNat_mul, bv_ofNat_add]; congr 1; unfold leafDst; omega
    have src : s.getReg .x19 * w (24 * htL 0) + w 0x50000 = w (leafSrc (layer 0) lf) := by
      rw [leaf, w, w, w, w, bv_ofNat_mul, bv_ofNat_add]; congr 1; unfold leafSrc CosetNTT.chains layer; dsimp; ring
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, dst, src, rfl,
      congrArg (fun x : Word => (w 0 <<< 12) ||| (x <<< 16)) leaf, rfl⟩
  · have pre := symRun_safe_reloc Winner.p1 rfl (CodeAt.sub hc 9 9 (by decide)) s hp trivial
    let v := Winner.p1.res.st.toState s (Winner.p1.res.pc.eval s + (0x5044#64 - 0x1000#64))
    have post := symRun_safe_reloc Winner.initEnd rfl last v rfl trivial
    have hsf := pre.trans post
    refine ⟨_, 18, by decide, hsf, ?_⟩
    have dst : s.getReg .x19 * 72#64 + 0xd4000#64 = w (leafDst lf) := by
      change s.getReg .x19 * w 72 + w 0xd4000 = _; rw [leaf, w, w, w, w, bv_ofNat_mul, bv_ofNat_add]; congr 1; unfold leafDst; omega
    have src : s.getReg .x19 * w (24 * htL 1) + w 0x50000 = w (leafSrc (layer 1) lf) := by
      rw [leaf, w, w, w, w, bv_ofNat_mul, bv_ofNat_add]; congr 1; unfold leafSrc CosetNTT.chains layer; dsimp; ring
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, dst, src, rfl,
      congrArg (fun x : Word => (w 1 <<< 12) ||| (x <<< 16)) leaf, rfl⟩
  · have pre := symRun_safe_reloc Winner.p2 rfl (CodeAt.sub hc 0 9 (by decide)) s hp trivial
    let v := Winner.p2.res.st.toState s (Winner.p2.res.pc.eval s + (0x5020#64 - 0x1000#64))
    have post := symRun_safe_reloc Winner.initEnd rfl last v rfl trivial
    have hsf := pre.trans post
    refine ⟨_, 18, by decide, hsf, ?_⟩
    have dst : s.getReg .x19 * 72#64 + 0xd4000#64 = w (leafDst lf) := by
      change s.getReg .x19 * w 72 + w 0xd4000 = _; rw [leaf, w, w, w, w, bv_ofNat_mul, bv_ofNat_add]; congr 1; unfold leafDst; omega
    have src : s.getReg .x19 * w (24 * htL 2) + w 0x50000 = w (leafSrc (layer 2) lf) := by
      rw [leaf, w, w, w, w, bv_ofNat_mul, bv_ofNat_add]; congr 1; unfold leafSrc CosetNTT.chains layer; dsimp; ring
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, dst, src, rfl,
      congrArg (fun x : Word => (w 2 <<< 12) ||| (x <<< 16)) leaf, rfl⟩
theorem winner_init_safe (hc : CodeAt im pc Winner.init) (hp : s.pc = pc)
    (tr : s.getReg .x18 = w tree) (a : Winner.Params l lf s)
    (hl : lf < htN l) (start : Winner.Input l lf co s)
    (ro : DataAt (paddedFoldTable (row91 (layer l))) (tabBase (layer l)) s) :
    ∃ t, SafeSteps im s 25 25 t ∧ t.pc = pc + 100 ∧ t.getReg .x1 = s.getReg .x1 ∧ t.getReg .x2 = s.getReg .x2 ∧
      t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x19 = s.getReg .x19 ∧
      t.getReg .x20 = s.getReg .x20 ∧ MemEqOutside chRng s t ∧
      t.getReg .x8 = Link.savedEntry (layer l) ∧
      GenAt (layer l) tree lf (leafSrc (layer l) lf) (leafDst lf)
        (startOf l co lf) 0 (fun _ _ => 0) t ∧ Trace.Cursor (layer l) (Trace.first (layer l) lf) t := by
  have hsf := symRun_safe_reloc Winner.buf rfl hc s hp (by
    simp only [obligsSafe, Winner.buf.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval]; try decide)
  obtain ⟨t, hst, hpost⟩ := Winner.init_loop hc hp tr a hl start ro
  exact ⟨_, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
theorem winner_shared_safe {fresh : Bool} (shared : CodeAt im 0x5020 Winner.helpers)
    (place : pc = Winner.callPC l fresh) (hc : CodeAt im pc [Winner.initCall l fresh])
    (hp : s.pc = pc) (tr : s.getReg .x18 = w tree) (leaf : s.getReg .x19 = w lf)
    (hl : lf < htN l) (start : Winner.Input l lf co s)
    (ro : DataAt (paddedFoldTable (row91 (layer l))) (tabBase (layer l)) s) :
    ∃ t k, k ≤ 45 ∧ SafeSteps im s k (k + 6) t ∧ t.pc = pc + 4 ∧ t.getReg .x2 = s.getReg .x2 ∧
      t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x19 = s.getReg .x19 ∧
      t.getReg .x20 = s.getReg .x20 ∧ MemEqOutside chRng s t ∧
      t.getReg .x8 = Link.savedEntry (layer l) ∧
      GenAt (layer l) tree lf (leafSrc (layer l) lf) (leafDst lf)
        (startOf l co lf) 0 (fun _ _ => 0) t ∧ Trace.Cursor (layer l) (Trace.first (layer l) lf) t := by
  have dec : decodeInstruction (Winner.initCall l fresh) = some (.base (.JAL .x1 (Winner.initOff l fresh))) := by
    cases fresh <;> fin_cases l <;> rfl
  have target : pc + signExtend21 (Winner.initOff l fresh) = Winner.helperPC l := by
    rw [place]; cases fresh <;> fin_cases l <;> rfl
  have jump := SafeSteps.of_jal_ra ((CodeAt.fetch_at hc 0 (Winner.initCall l fresh) rfl s
    (hp.trans (BitVec.add_zero _).symm)).trans dec)
  rw [hp, target] at jump
  let a := (s.setReg .x1 (pc + 4)).setPC (Winner.helperPC l)
  change SafeSteps im s 1 1 a at jump
  obtain ⟨v, k, hk, sv, pv, ra, sp, tv, iv, kv, m, args⟩ := winner_params_safe shared (s := a) (l := l) rfl
    (show a.getReg .x19 = w lf from leaf)
  have data : Winner.Input l lf co v := fun i hi => by simp only [NodeAt, m]; exact start i hi
  have ini : CodeAt im 0x50ac Winner.init := CodeAt.sub shared 35 25 (by decide)
  have ret : CodeAt im 0x5110 [0x00008067#32] := CodeAt.sub shared 60 1 (by decide)
  obtain ⟨u, vu, pu, ru, su, tu, iu, ku, fr, entry, g, cur⟩ :=
    winner_init_safe ini pv (tv.trans (show a.getReg .x18 = w tree from tr)) args hl data
      (table_keep_high ro (fun q _ => m q))
  have back : u.getReg .x1 &&& ~~~1#64 = pc + 4 := by
    rw [ru, ra]; change (pc + 4) &&& ~~~1#64 = pc + 4; rw [place]; cases fresh <;> fin_cases l <;> rfl
  have ut := SafeSteps.of_ret ret 0 rfl u pu
  rw [back] at ut
  refine ⟨_, 1 + k + 25 + 1, by omega, (((jump.trans sv).trans vu).trans ut).of_eq rfl (by omega), rfl,
    su.trans sp, tu.trans tv, iu.trans iv, ku.trans kv, fun q hq => (fr q hq).trans (m q),
    entry, Trace.Compact.leave_gen _ g, ?_⟩
  have low : Trace.isTop (layer l) = false := decide_eq_false (by unfold layer; simp; omega)
  simp only [Trace.Cursor, low, Bool.false_eq_true, if_false] at cur ⊢
  exact cur
theorem savedEntry_ok (l : Fin 3) :
    0 < (Link.savedEntry (layer l)).toNat ∧ (Link.savedEntry (layer l)).toNat < 0x8000 ∧
    (Link.savedEntry (layer l)).toNat % 4 = 0 := by fin_cases l <;> decide
theorem foldEntry_ok (l : Fin 3) :
    0 < (Link.foldEntry (layer l)).toNat ∧ (Link.foldEntry (layer l)).toNat < 0x8000 ∧
    (Link.foldEntry (layer l)).toNat % 4 = 0 := by fin_cases l <;> decide
theorem genAt_transfer {g h : MachineState} {l : Fin 3}
    (hregs : ∀ r : Reg, r ≠ .x0 → r ≠ .x1 → h.getReg r = g.getReg r)
    (hmem : ∀ a : Word, SafeWord a → h.getMem a = g.getMem a)
    (hl : lf < htN l)
    (hg : GenAt (layer l) tree lf (leafSrc (layer l) lf) (leafDst lf) (startOf l co lf) 0 (fun _ _ => 0) g) :
    GenAt (layer l) tree lf (leafSrc (layer l) lf) (leafDst lf) (startOf l co lf) 0 (fun _ _ => 0) h := by
  have sp := TreeT.leafSpace (l := layer l) ⟨lf, hl⟩
  have size : (row91 (layer l)).size = htL l := by fin_cases l <;> rfl
  have len : htL l ≤ 22 := by fin_cases l <;> decide
  have hr (r : Reg) (h0 : r ≠ .x0) (h1 : r ≠ .x1) := hregs r h0 h1
  have hlo (a : Word) (ha : a.toNat < VM_LO) : h.getMem a = g.getMem a := hmem a (Or.inl ha)
  have hhi (a : Word) (ha : VM_HI ≤ a.toNat) : h.getMem a = g.getMem a := hmem a (Or.inr ha)
  refine ⟨?_, ?_, fun i hi => (hlo _ (by
      rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega)).trans (hg.zeros i hi),
    fun i hi => by omega,
    (hr .x5 (by decide) (by decide)).trans hg.x5,
    (hr .x9 (by decide) (by decide)).trans hg.x9,
    (hr .x11 (by decide) (by decide)).trans hg.x11,
    (hr .x12 (by decide) (by decide)).trans hg.x12,
    (hr .x21 (by decide) (by decide)).trans hg.x21,
    (hr .x22 (by decide) (by decide)).trans hg.x22,
    (hr .x23 (by decide) (by decide)).trans hg.x23,
    (hr .x24 (by decide) (by decide)).trans hg.x24,
    (hr .x25 (by decide) (by decide)).trans hg.x25,
    (hr .x26 (by decide) (by decide)).trans hg.x26,
    (hr .x27 (by decide) (by decide)).trans hg.x27⟩
  · intro i hi
    have hsrclo := sp.srcLo; have hsrchi := sp.srcHi
    dsimp only at hsrclo hsrchi
    refine node_keep (by omega) (hg.inputs i hi) fun z _ hz => hlo z (by unfold VM_LO; omega)
  · apply Buffers.init
    · have hblen : (paddedFoldTable (row91 (layer l))).length ≤ 2048 := by fin_cases l <;> decide +kernel
      have htab : VM_HI ≤ tabBase (layer l) ∧ tabBase (layer l) ≤ 0xff5000 := by fin_cases l <;> decide +kernel
      exact fun k hk => (hhi _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hg.bufs.ro k hk)
    · exact (hlo _ (by decide)).trans hg.bufs.treeWord
    · intro i hi; exact (hlo _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega)).trans (hg.zeros i hi)
    · intro i hi
      have max : (row91 (layer l)).m + 3 ≤ 10 := by fin_cases l <;> decide
      have : i < 10 := by omega
      exact (hlo _ (by interval_cases i <;> decide)).trans (hg.bufs.pairs i hi).treeWord
    · intro i hi pad
      have low := (hg.bufs.pairs i hi).snd (.inl pad)
      rw [S54F.Row.pair, if_pos pad] at low
      have : i = 6 := by
        fin_cases l <;> first | change i < 6 ∧ 12 ≤ 2 * i + 1 at pad; omega
                              | change i < 7 ∧ 13 ≤ 2 * i + 1 at pad; omega
      subst i
      exact ⟨(hlo _ (by decide)).trans low.1, (hlo _ (by decide)).trans low.2⟩
theorem saved_leaf_bridge (sites : Link.SavedAt hostIm) (hret_even : retPC &&& ~~~1#64 = retPC)
    (hl : lf < htN l) (g : MachineState)
    (hmode : g.getReg .x8 = Link.savedEntry (layer l))
    (hg : GenAt (layer l) tree lf (leafSrc (layer l) lf) (leafDst lf) (startOf l co lf) 0 (fun _ _ => 0) g)
    (hcur : Trace.Cursor (layer l) (Trace.first (layer l) lf) g) :
    NativeBridge hostIm retPC (Link.savedEntry (layer l)) g
      (PairedVerify.NewRow.htLeafM l tree lf co true) ((savedCost l lf).steps + 1)
      (fun g' y c =>
        g'.pc = g.pc + 4#64 ∧
        y.1.length = 3 ∧
        (∀ i < 3, NodeAt g' (w (leafDst lf + 24 * i)) (y.1.getD i 0)) ∧
        RegsPreserved Trace.Compact.clob g g' ∧
        MemEqOutside (Trace.frame (layer l) (leafDst lf)) g g' ∧
        Trace.Recorded (layer l) lf y.2 g' ∧
        c = (savedCost l lf).add ⟨1, 1, 0, 0⟩) := by
  intro h hpc hra hregs hmem
  have sp := TreeT.leafSpace (l := layer l) ⟨lf, hl⟩
  have hlow : Trace.isTop (layer l) = false := decide_eq_false (by unfold layer; simp; omega)
  have hcur' : Trace.Cursor (layer l) (Trace.first (layer l) lf) h := by
    simp only [Trace.Cursor, hlow, Bool.false_eq_true, if_false] at hcur ⊢
    exact (hregs .x31 (by decide) (by decide)).trans hcur
  have hrun := Trace.leaf_return (l := layer l) (base := Link.savedEntry (layer l)) sp hl
    (Trace.Compact.sites sites.bank) rfl (sites.fold _) (sites.ret _) hpc
    ((hregs .x8 (by decide) (by decide)).trans hmode) (genAt_transfer hregs hmem hl hg) hcur'
  refine hrun.conseq le_rfl ?_
  rintro h' y c ⟨hp', hlen, hroots, _, hmove, hrec, hc⟩ _
  have hup := sp.dstHi
  dsimp only at hup
  have hslab := FreshRows.slab_room l
  have hpvm : PreservesVM h h' := by
    apply PreservesVM.of_memEqOutside hmove.mem
    intro r hr
    simp only [Trace.frame, Trace.slab, hlow, Bool.false_eq_true, if_false, genRange, chRng,
      List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> left <;> unfold VM_LO <;> omega
  refine ⟨by rw [hp', hra, hret_even], hpvm, mkGuestState g h', rfl,
    mkGuestState_getReg_x1 g h', fun _ h0 h1 => mkGuestState_getReg_ne g h' h0 h1,
    fun _ ha => mkGuestState_getMem_safe g h' ha, rfl, hlen, ?_,
    mkGuestState_regsPreserved hregs hmove.regs,
    mkGuestState_memEqOutside hmem hmove.mem, ?_, hc⟩
  · intro i hi
    refine node_keep (by omega) (hroots i hi) fun z _ hz =>
      mkGuestState_getMem_safe g h' (Or.inl (by unfold VM_LO; omega))
  · exact FreshRows.recorded_keep (fun a _ ha => mkGuestState_getMem_safe g h' (Or.inl (by unfold VM_LO; omega))) hrec
theorem fold_leaf_bridge (sites : Link.SavedAt hostIm) (hret_even : retPC &&& ~~~1#64 = retPC)
    (hl : lf < htN l) (g : MachineState)
    (hmode : g.getReg .x8 = Link.foldEntry (layer l))
    (hg : GenAt (layer l) tree lf (leafSrc (layer l) lf) (leafDst lf) (startOf l co lf) 0 (fun _ _ => 0) g) :
    NativeBridge hostIm retPC (Link.foldEntry (layer l)) g
      (PairedVerify.NewRow.htLeafM l tree lf co false) ((Trace.Compact.plainPrice (layer l) (row91 (layer l)).size).steps + 2)
      (fun g' y c =>
        g'.pc = g.pc + 4#64 ∧
        y.1.length = 3 ∧ y.2 = [] ∧
        (∀ i < 3, NodeAt g' (w (leafDst lf + 24 * i)) (y.1.getD i 0)) ∧
        RegsPreserved Trace.Compact.clob g g' ∧
        MemEqOutside (genRange (leafDst lf)) g g' ∧
        c = (Trace.Compact.plainPrice (layer l) (row91 (layer l)).size).add ⟨2, 2, 0, 0⟩) := by
  intro h hpc hra hregs hmem
  have sp := TreeT.leafSpace (l := layer l) ⟨lf, hl⟩
  have hrun := sites.toLowerAt.leaf_return l.isLt sp hl hpc
    ((hregs .x8 (by decide) (by decide)).trans hmode) (genAt_transfer hregs hmem hl hg)
  refine hrun.conseq le_rfl ?_
  rintro h' y c ⟨hp', hlen, hempty, hroots, _, hreg, hmem', hc⟩ _
  have hup := sp.dstHi
  dsimp only at hup
  have hpvm : PreservesVM h h' := by
    apply PreservesVM.of_memEqOutside hmem'
    intro r hr
    simp only [genRange, chRng, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> left <;> unfold VM_LO <;> omega
  refine ⟨by rw [hp', hra, hret_even], hpvm, mkGuestState g h', rfl,
    mkGuestState_getReg_x1 g h', fun _ h0 h1 => mkGuestState_getReg_ne g h' h0 h1,
    fun _ ha => mkGuestState_getMem_safe g h' ha, rfl, hlen, hempty, ?_,
    mkGuestState_regsPreserved hregs hreg,
    mkGuestState_memEqOutside hmem hmem', hc⟩
  intro i hi
  refine node_keep (by omega) (hroots i hi) fun z _ hz =>
    mkGuestState_getMem_safe g h' (Or.inl (by unfold VM_LO; omega))
def activeVm (l : Fin 3) : List (BitVec 32) :=
  [Winner.initCall l false, callNativeWord (Link.savedEntry (layer l))]
theorem activeVm_length (l : Fin 3) : (activeVm l).length = 2 := rfl
def bodyVm (l : Fin 3) (miss : BitVec 32) : List (BitVec 32) :=
  Winner.code l ++ ([0x0080006f#32] ++ ([miss] ++ activeVm l))
theorem bodyVm_length (l : Fin 3) (miss : BitVec 32) : (bodyVm l miss).length = 19 := rfl
theorem active_run_vm (E : VmEngine hostIm guestIm retPC enterPC)
    (hret_even : retPC &&& ~~~1#64 = retPC)
    (shared : CodeAt guestIm 0x5020 Winner.helpers) (place : pc = Winner.callPC l false)
    (sites : Link.SavedAt hostIm) (hc : CodeAt guestIm pc (activeVm l)) (hp : s.pc = pc)
    (tr : s.getReg .x18 = w tree) (leaf : s.getReg .x19 = w lf)
    (hl : lf < htN l) (start : Winner.Input l lf co s)
    (ro : DataAt (paddedFoldTable (row91 (layer l))) (tabBase (layer l)) s) :
    VmRun E s (PairedVerify.NewRow.htLeafM l tree lf co true)
      (30 * 45 + ((savedCost l lf).steps + 1 + 90))
      (fun t y c =>
        t.pc = pc + 8 ∧ t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x20 = s.getReg .x20 ∧
        MemEqOutside (Trace.frame (layer l) (leafDst lf)) s t ∧
        Trace.Recorded (layer l) lf y.2 t ∧ y.1.length = 3 ∧
        (∀ i < 3, NodeAt t (w (leafDst lf + 24 * i)) (y.1.getD i 0)) ∧
        c.cycles ≤ 1441 + (savedCost l lf).cycles ∧ c.calls = (savedCost l lf).calls ∧
        c.blocks = (savedCost l lf).blocks) := by
  unfold activeVm at hc
  change CodeAt guestIm pc ([Winner.initCall l false] ++ [callNativeWord (Link.savedEntry (layer l))]) at hc
  obtain ⟨pa, hcall⟩ := split_code hc
  change CodeAt guestIm (pc + 4) [callNativeWord (Link.savedEntry (layer l))] at hcall
  obtain ⟨v, k, hk, sv, pv, sp, _, _, idx, fr, entry, g, cur⟩ :=
    winner_shared_safe (fresh := false) shared place pa hp tr leaf hl start ro
  have hok := savedEntry_ok l
  have hcn : CallNativeAt guestIm v.pc (Link.savedEntry (layer l)) := ⟨pv ▸ hcall, hok.1, hok.2.1, hok.2.2⟩
  have hbr := saved_leaf_bridge sites hret_even hl v entry g cur
  refine (VmRun.steps_then sv (VmRun.of_native (E := E) hcn hbr)).conseq (by omega) ?_
  rintro t y c ⟨c0, c1, _, hc0c, hc0b, hc0cl, ⟨cn, ⟨hpc', hlen, hroots, hreg, hmem, hrec, rfl⟩, _, hc1c, hc1b, hc1cl⟩, _, rfl⟩ _
  exact ⟨hpc'.trans (pv ▸ BitVec.add_assoc pc 4 4),
    (hreg .x2 (by decide)).trans sp, (hreg .x20 (by decide)).trans idx,
    fun q hq => (hmem q hq).trans (fr q fun r hr => hq r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))),
    hrec, hlen, hroots, by simp only [ExecCost.add] at hc1c ⊢; omega,
    by simp only [ExecCost.add, hc0cl, hc1cl, Nat.zero_add, Nat.add_zero],
    by simp only [ExecCost.add, hc0b, hc1b, Nat.zero_add, Nat.add_zero]⟩
end WinnerVm
section FreshRowsVm
open Retry Winner FreshRows Fold91
open Sr.Packed (StagedEnds)
open Sr.Packed.Setup (plan)
open Sr.UO.Retry (outPC)
/-- Abstract VM-side specification of `Starts.starts_run` for lower layers `l : Fin 3`,
    supplied by `SignVmTree.lean`. -/
def StartsLowerVm {hostIm guestIm : Image} {retPC enterPC : Word}
    (E : VmEngine hostIm guestIm retPC enterPC) (p : Parts)
    (stSteps stCyc : Fin 3 → Nat) : Prop :=
  ∀ {l : Fin 3} {sk : SecretKey} {msg : Message} {s : MachineState} {tree : Fin (2 ^ 64)},
    p.Inputs s sk msg → s.pc = Starts.pc (layer l) →
    s.getReg .x3 = w (dataBase p.runtime) → s.getReg .x18 = w tree →
    VmRun E s (PairedVerify.NewRow.coefsM (skSeedOf sk) l tree) (stSteps l)
      (fun t cs c =>
        t.pc = Starts.pc (layer l) 128 ∧ t.getReg .x2 = s.getReg .x2 ∧
        MemEqOutside Starts.frame s t ∧ p.Inputs t sk msg ∧
        Matrix (layer l) cs t ∧ c.cycles ≤ stCyc l ∧
        c.blocks = TreeField.prfCalls (layer l) ∧ c.calls = TreeField.prfCalls (layer l))
def foldStubPC (l : Fin 3) : Word := ![0x5114#64, 0x5120#64, 0x512c#64] l
def foldStubJump (l : Fin 3) : BitVec 32 := ![0x1e00006f#32, 0x3d40006f#32, 0x5c80006f#32] l
def foldStubBack (l : Fin 3) : BitVec 32 := ![0xe25ff06f#32, 0xc31ff06f#32, 0xa3dff06f#32] l
def foldStubCode (l : Fin 3) : List (BitVec 32) :=
  [0xfe840413#32, callNativeWord (Link.foldEntry (layer l)), foldStubBack l]
def foldStubsVm : List (BitVec 32) := foldStubCode 0 ++ foldStubCode 1 ++ foldStubCode 2
theorem foldStubsVm_len : foldStubsVm.length = 9 := rfl
def chooseVm : List (BitVec 32) := [0x01498463#32] -- beq x19, x20, +8 -> pc+12
def rowVm (l : Fin 3) : List (BitVec 32) :=
  [Winner.initCall l true] ++ chooseVm ++ [foldStubJump l, callNativeWord (Link.savedEntry (layer l)), 19#32] ++ nextRow l
def freshCodeVm (l : Fin 3) : List (BitVec 32) := FreshRows.beginCode ++ rowVm l
theorem freshCodeVm_len (l : Fin 3) : (freshCodeVm l).length = 10 := by fin_cases l <;> rfl
def bothVm (l : Fin 3) (hit : BitVec 32) : List (BitVec 32) :=
  bodyVm l 0x0100006f ++ ([hit] ++ freshCodeVm l)
theorem bothVm_len (l : Fin 3) (hit : BitVec 32) : (bothVm l hit).length = 30 := by
  rw [bothVm, List.length_append, bodyVm_length, List.length_append, freshCodeVm_len]; rfl
def searchJumpVm (l : Fin 3) : BitVec 32 := ![0x4600006f#32, 0x6480006f#32, 0x0310006f#32] l
def searchVm (l : Fin 3) : List (BitVec 32) := FreshRows.args l ++ [searchJumpVm l]
def driverVm (l : Fin 3) (hit : BitVec 32) : List (BitVec 32) := bothVm l hit ++ searchVm l
theorem driverVm_len (l : Fin 3) (hit : BitVec 32) : (driverVm l hit).length = 47 := by
  rw [driverVm, List.length_append, bothVm_len, searchVm, List.length_append]
  fin_cases l <;> rfl
def searchBridgeVm : List (BitVec 32) := [callNativeWord 0x3010#64, 0x04050663#32]
theorem searchBridgeVm_len : searchBridgeVm.length = 2 := rfl
shrincs_block chooseVmBlock := symRun {} chooseVm 0x1000#64 1
shrincs_block sub24Block := symRun {} [0xfe840413#32] 0x1000#64 1
shrincs_block nop1Block := symRun {} [19#32] 0x1000#64 1
shrincs_block bridgeBranchBlock := symRun {} [0x04050663#32] 0x1000#64 1
structure RowVmAt (im : Image) (pc : Word) (l : Fin 3) : Prop where
  args : CodeAt im pc [Winner.initCall l true]
  sharedInit : CodeAt im 0x5020 Winner.helpers
  place : pc = Winner.callPC l true
  test : CodeAt im (pc + 4) chooseVm
  goStub : CodeAt im (pc + 8) [foldStubJump l]
  savedCall : CodeAt im (pc + 12) [callNativeWord (Link.savedEntry (layer l))]
  pad : CodeAt im (pc + 16) [19#32]
  again : CodeAt im (pc + 20) (nextRow l)
  stub : CodeAt im (foldStubPC l) (foldStubCode l)
theorem rowVm_placed {im : Image} {pc : Word} {l : Fin 3}
    (sharedInit : CodeAt im 0x5020 Winner.helpers)
    (stub : CodeAt im (foldStubPC l) (foldStubCode l))
    (place : pc = Winner.callPC l true) (a : CodeAt im pc (rowVm l)) : RowVmAt im pc l := by
  have hsub (i n : Nat) (h : i + n ≤ (rowVm l).length) := CodeAt.sub a i n h
  have hlen : (rowVm l).length = 8 := by fin_cases l <;> rfl
  refine ⟨?_, sharedInit, place, ?_, ?_, ?_, ?_, ?_, stub⟩
  · simpa [rowVm] using hsub 0 1 (by omega)
  · simpa [rowVm, chooseVm] using hsub 1 1 (by omega)
  · simpa [rowVm, chooseVm] using hsub 2 1 (by omega)
  · simpa [rowVm, chooseVm] using hsub 3 1 (by omega)
  · simpa [rowVm, chooseVm] using hsub 4 1 (by omega)
  · have h5 := hsub 5 3 (by omega)
    have heq : ((rowVm l).drop 5).take 3 = nextRow l := by fin_cases l <;> rfl
    rw [heq] at h5; exact h5
variable {hostIm guestIm : Image} {retPC enterPC pc : Word} {s t : MachineState}
  {l : Fin 3} {tree lf i n : Nat} {co : List Nat}
theorem fresh_advance_safe (hc : RowVmAt guestIm pc l) (hp : s.pc = pc + 20)
    (hi : i < htN l) (r : s.getReg .x19 = w i) :
    ∃ t, SafeSteps guestIm s 3 3 t ∧ t.pc = FreshRows.resume l pc (i + 1) ∧
      t.getReg .x19 = w (i + 1) ∧ RegsPreserved [.x6, .x19] s t ∧ ∀ q, t.getMem q = s.getMem q := by
  have inc : s.getReg .x19 + 1#64 = w (i + 1) := by rw [r, w, w, BitVec.ofNat_add]
  have eq : s.getReg .x19 + 1#64 = w (htN l) ↔ i + 1 = htN l := by
    have := FreshRows.rows_bound l
    rw [inc, ← BitVec.toNat_inj, w, w, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
  have out : (if s.getReg .x19 + 1#64 != w (htN l) then 4076#64 else 4108#64) +
      (pc + 20 - 4096) = FreshRows.resume l pc (i + 1) := by
    simp only [bne_iff_ne, ne_eq, eq, ite_not, FreshRows.resume]
    split
    · exact bv_reloc_off pc 20 4108 32 rfl
    · exact (bv_reloc_off pc 20 4076 0 rfl).trans (BitVec.add_zero _)
  fin_cases l
  · exact ⟨_, symRun_safe_reloc FreshRows.evenNext rfl hc.again s hp trivial, out, inc, SymState.regsPreserved rfl s _, fun _ => rfl⟩
  · exact ⟨_, symRun_safe_reloc FreshRows.oddNext rfl hc.again s hp trivial, out, inc, SymState.regsPreserved rfl s _, fun _ => rfl⟩
  · exact ⟨_, symRun_safe_reloc FreshRows.evenNext rfl hc.again s hp trivial, out, inc, SymState.regsPreserved rfl s _, fun _ => rfl⟩
def unitCyclesVm (l : Fin 3) : Nat := (FreshRows.plainCost l).cycles + 1700
def turnStepsVm : Nat := 30 * 53 + 32000 + 90
theorem fresh_turn_vm (E : VmEngine hostIm guestIm retPC enterPC)
    (hret_even : retPC &&& ~~~1#64 = retPC)
    (sites : Link.SavedAt hostIm) (hc : RowVmAt guestIm pc l) (hi : i < htN l)
    (hl : lf < htN l) (h : FreshRows.State l pc tree lf i co s) :
    VmRun E s (PairedVerify.NewRow.htLeafM l tree i co (some lf == some i)) turnStepsVm
      (fun t y c =>
        FreshRows.State l pc tree lf (i + 1) co t ∧
        t.getReg .x2 = s.getReg .x2 ∧
        FreshRows.Writes l lf i s t ∧
        FreshRows.Roots i t y.1 ∧
        (if lf = i then Trace.Recorded (layer l) lf y.2 t else y.2 = []) ∧
        c.cycles ≤ unitCyclesVm l + (if lf = i then 5 * SFit.activeCount l else 0) ∧
        c.calls = (FreshRows.plainCost l).calls ∧
        c.blocks = c.calls) := by
  have pos := h.pos
  rw [FreshRows.resume, if_neg hi.ne] at pos
  obtain ⟨u, k0, hk0, su, pu, sp, tu, iu, ku, fr, entry, g, cur⟩ :=
    winner_shared_safe (fresh := true) hc.sharedInit hc.place hc.args pos h.regs.treeAt h.regs.index hi (h.matrix i hi) h.table
  have ix := iu.trans h.regs.index
  have sel := ku.trans h.regs.selected
  have htr := tu.trans h.regs.treeAt
  have hbrStep := symRun_safe_reloc chooseVmBlock rfl hc.test u pu trivial
  let v := chooseVmBlock.res.st.toState u (chooseVmBlock.res.pc.eval u + (pc + 4 - 0x1000#64))
  have hbr_pc : v.pc = (if lf = i then pc + 12 else pc + 8) := by
    have := FreshRows.rows_bound l
    have eq : w i = w lf ↔ lf = i := by
      rw [← BitVec.toNat_inj, w, w, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), eq_comm]
    simp only [v, SymState.toState_pc, chooseVmBlock.res, ShrincsGolfCandidate.M167_2832.Machine.Rv.E.eval, CmpOp.eval, beq_iff_eq, ix, sel, eq]
    split
    · exact bv_reloc_off pc 4 4104 12 rfl
    · exact bv_reloc_off pc 4 4100 8 rfl
  have hv_regs : ∀ r, v.getReg r = u.getReg r := fun r => by
    cases r <;> rfl
  have hv_mem : ∀ q, v.getMem q = u.getMem q := fun _ => rfl
  have hcb : chooseVmBlock.res.steps = 1 ∧ chooseVmBlock.res.cycles = 1 := ⟨rfl, rfl⟩
  have hsu := su.trans hbrStep
  by_cases eq : lf = i
  · subst lf
    rw [if_pos rfl] at hbr_pc
    rw [beq_self_eq_true]
    have hok := savedEntry_ok l
    have hcn : CallNativeAt guestIm v.pc (Link.savedEntry (layer l)) := ⟨hbr_pc ▸ hc.savedCall, hok.1, hok.2.1, hok.2.2⟩
    have hg' : GenAt (layer l) tree i (leafSrc (layer l) i) (leafDst i) (startOf l co i) 0 (fun _ _ => 0) v :=
      FreshRows.ready_keep g (fun r _ => hv_regs r) hv_mem
    have hcur' : Trace.Cursor (layer l) (Trace.first (layer l) i) v := by
      have hlow : Trace.isTop (layer l) = false := decide_eq_false (by unfold layer; simp; omega)
      simp only [Trace.Cursor, hlow, Bool.false_eq_true, if_false] at cur ⊢
      exact (hv_regs .x31).trans cur
    have hbr := saved_leaf_bridge sites hret_even hi v ((hv_regs .x8).trans entry) hg' hcur'
    have hpre := VmRun.steps_then hsu (VmRun.of_native (E := E) hcn hbr)
    refine (VmRun.then_steps_var (M := 4) hpre ?_).conseq ?_ (fun _ _ _ a _ => a)
    · rintro t y c ⟨c0, c1, hc0s, hc0c, hc0b, hc0cl, ⟨cn, ⟨hp', hlen, hroots, hreg, hmem, hrec, rfl⟩, hc1s, hc1c, hc1b, hc1cl⟩, _, rfl⟩ _
      have ht16 : t.pc = pc + 16 := hp'.trans (hbr_pc ▸ BitVec.add_assoc pc 12 4)
      have hnop := symRun_safe_reloc nop1Block rfl hc.pad t ht16 trivial
      let t1 := nop1Block.res.st.toState t (nop1Block.res.pc.eval t + (pc + 16 - 0x1000#64))
      have ht20 : t1.pc = pc + 20 := bv_reloc_off pc 16 4100 20 rfl
      have ht1_reg : ∀ r, t1.getReg r = t.getReg r := fun r => by cases r <;> rfl
      have ht1_mem : ∀ q, t1.getMem q = t.getMem q := fun _ => rfl
      obtain ⟨w1, hadv, pw1, iw1, rw1, mw1⟩ := fresh_advance_safe hc ht20 hi
        ((ht1_reg .x19).trans ((hreg .x19 (by decide)).trans ((hv_regs .x19).trans ix)))
      refine ⟨4, 4, w1, le_rfl, hnop.trans hadv, fun c2 hc2s hc2c hc2b hc2cl => ?_⟩
      have hlow : Trace.isTop (layer l) = false := decide_eq_false (by unfold layer; simp; omega)
      have hdst_hi := (TreeT.leafSpace (l := layer l) ⟨i, hi⟩).dstHi
      dsimp only at hdst_hi
      have hwr : FreshRows.Writes l i i s w1 := by
        intro q a b d e
        refine (mw1 q).trans ((ht1_mem q).trans ((hmem q ?_).trans ((hv_mem q).trans (fr q (by simp [chRng]; omega)))))
        simp [Trace.frame, Trace.slab, hlow, genRange, chRng]; omega
      have hsc_cyc : (savedCost l i).cycles = (FreshRows.plainCost l).cycles + 1 + 5 * SFit.activeCount l := by
        rw [savedCost, Trace.active_charge _ l.isLt, FreshRows.plainCost, Trace.Compact.plainPrice, leaf_charge]
        fin_cases l <;> rfl
      have hsc_cal : (savedCost l i).calls = (FreshRows.plainCost l).calls := by
        rw [savedCost, Trace.active_charge _ l.isLt, FreshRows.plainCost, Trace.Compact.plainPrice, leaf_charge]
        fin_cases l <;> rfl
      have hsc_blk : (savedCost l i).blocks = (FreshRows.plainCost l).calls := by
        rw [savedCost, Trace.active_charge _ l.isLt, FreshRows.plainCost, Trace.Compact.plainPrice, leaf_charge]
        fin_cases l <;> rfl
      refine ⟨⟨pw1,
        ⟨(rw1 .x18 (by decide)).trans ((ht1_reg .x18).trans ((hreg .x18 (by decide)).trans ((hv_regs .x18).trans htr))),
         iw1,
         (rw1 .x20 (by decide)).trans ((ht1_reg .x20).trans ((hreg .x20 (by decide)).trans ((hv_regs .x20).trans sel)))⟩,
        hwr.matrix h.matrix, hwr.table h.table⟩,
        (rw1 .x2 (by decide)).trans ((ht1_reg .x2).trans ((hreg .x2 (by decide)).trans ((hv_regs .x2).trans sp))),
        hwr, ⟨hlen, fun j hj => by simp only [NodeAt, mw1, ht1_mem]; exact hroots j hj⟩,
        by rw [if_pos rfl]; exact FreshRows.recorded_keep (fun q _ _ => (mw1 q).trans (ht1_mem q)) hrec,
        ?_, ?_, ?_⟩
      · rw [if_pos rfl]; unfold unitCyclesVm; simp only [ExecCost.add] at hc1c ⊢; omega
      · simp only [ExecCost.add, hc0cl, hc1cl, hc2cl, hsc_cal]; omega
      · simp only [ExecCost.add, hc0b, hc1b, hc2b, hc0cl, hc1cl, hc2cl, hsc_blk, hsc_cal]
    · have hst : (savedCost l i).steps + 1 ≤ 32000 := by
        rw [savedCost, Trace.active_charge _ l.isLt]; fin_cases l <;> decide
      unfold turnStepsVm; omega
  · rw [if_neg eq] at hbr_pc
    have hbeq : (some lf == some i) = false := by simp [eq]
    rw [hbeq]
    have hdec_go : decodeInstruction (foldStubJump l) =
        some (.base (.JAL .x0 (![480#21, 980#21, 1480#21] l))) := by fin_cases l <;> rfl
    have hdst_go : (pc + 8) + signExtend21 (![480#21, 980#21, 1480#21] l) = foldStubPC l := by
      rw [hc.place]; fin_cases l <;> rfl
    have hjgo := safe_jump hc.goStub _ hdec_go hbr_pc
    rw [hdst_go] at hjgo
    have hsub0 : CodeAt guestIm (foldStubPC l) [0xfe840413#32] := by
      simpa [foldStubCode] using CodeAt.sub hc.stub 0 1 (by simp [foldStubCode])
    have hsub1 : CodeAt guestIm (foldStubPC l + 4) [callNativeWord (Link.foldEntry (layer l))] := by
      simpa [foldStubCode] using CodeAt.sub hc.stub 1 1 (by simp [foldStubCode])
    have hsub2 : CodeAt guestIm (foldStubPC l + 8) [foldStubBack l] := by
      simpa [foldStubCode] using CodeAt.sub hc.stub 2 1 (by simp [foldStubCode])
    have hdec24 := symRun_safe_reloc sub24Block rfl hsub0 (v.setPC (foldStubPC l)) rfl trivial
    have hs24 : sub24Block.res.steps = 1 ∧ sub24Block.res.cycles = 1 := ⟨rfl, rfl⟩
    let v2 := sub24Block.res.st.toState (v.setPC (foldStubPC l)) (sub24Block.res.pc.eval (v.setPC (foldStubPC l)) + (foldStubPC l - 0x1000#64))
    have hv2_pc : v2.pc = foldStubPC l + 4 := bv_reloc_pc0 (foldStubPC l) 4
    have hv2_x8 : v2.getReg .x8 = Link.foldEntry (layer l) := by
      change v.getReg .x8 + 18446744073709551592#64 = _
      rw [hv_regs .x8, entry]; fin_cases l <;> rfl
    have hv2_reg : RegsPreserved [.x8] u v2 := fun r hr => by
      have h1 : v2.getReg r = (v.setPC (foldStubPC l)).getReg r := SymState.regsPreserved (clob := [.x8]) rfl _ _ r hr
      exact h1.trans (hv_regs r)
    have hv2_mem : ∀ q, v2.getMem q = u.getMem q := fun _ => rfl
    have hpre_steps := (hsu.trans hjgo).trans hdec24
    have hok := foldEntry_ok l
    have hcn : CallNativeAt guestIm v2.pc (Link.foldEntry (layer l)) := ⟨hv2_pc ▸ hsub1, hok.1, hok.2.1, hok.2.2⟩
    have hg' : GenAt (layer l) tree i (leafSrc (layer l) i) (leafDst i) (startOf l co i) 0 (fun _ _ => 0) v2 :=
      FreshRows.ready_keep g (hv2_reg.mono (by decide)) hv2_mem
    have hbr := fold_leaf_bridge sites hret_even hi v2 hv2_x8 hg'
    have hpre := VmRun.steps_then hpre_steps (VmRun.of_native (E := E) hcn hbr)
    refine (VmRun.then_steps_var (M := 4) hpre ?_).conseq ?_ (fun _ _ _ a _ => a)
    · rintro t y c ⟨c0, c1, hc0s, hc0c, hc0b, hc0cl, ⟨cn, ⟨hp', hlen, hempty, hroots, hreg, hmem, rfl⟩, hc1s, hc1c, hc1b, hc1cl⟩, _, rfl⟩ _
      have ht_back : t.pc = foldStubPC l + 8 := hp'.trans (hv2_pc ▸ BitVec.add_assoc (foldStubPC l) 4 4)
      have hdec_bk : decodeInstruction (foldStubBack l) =
          some (.base (.JAL .x0 (![BitVec.ofNat 21 (2^21 - 476), BitVec.ofNat 21 (2^21 - 976), BitVec.ofNat 21 (2^21 - 1476)] l))) := by
        fin_cases l <;> rfl
      have hdst_bk : (foldStubPC l + 8) + signExtend21 (![BitVec.ofNat 21 (2^21 - 476), BitVec.ofNat 21 (2^21 - 976), BitVec.ofNat 21 (2^21 - 1476)] l) = pc + 20 := by
        rw [hc.place]; fin_cases l <;> rfl
      have hjbk := safe_jump hsub2 _ hdec_bk ht_back
      rw [hdst_bk] at hjbk
      obtain ⟨w1, hadv, pw1, iw1, rw1, mw1⟩ := fresh_advance_safe hc (s := t.setPC (pc + 20)) rfl hi
        ((hreg .x19 (by decide)).trans ((hv2_reg .x19 (by decide)).trans ix))
      refine ⟨4, 4, w1, le_rfl, hjbk.trans hadv, fun c2 hc2s hc2c hc2b hc2cl => ?_⟩
      have hdst_hi := (TreeT.leafSpace (l := layer l) ⟨i, hi⟩).dstHi
      dsimp only at hdst_hi
      have hwr : FreshRows.Writes l lf i s w1 := by
        intro q a b d _
        refine (mw1 q).trans ((hmem q ?_).trans ((hv2_mem q).trans (fr q (by simp [chRng]; omega))))
        simp [genRange, chRng]; omega
      have hblk : (Trace.Compact.plainPrice (layer l) (row91 (layer l)).size).blocks =
          (Trace.Compact.plainPrice (layer l) (row91 (layer l)).size).calls := by
        rw [Trace.Compact.plainPrice, leaf_charge]; fin_cases l <;> rfl
      refine ⟨⟨pw1,
        ⟨(rw1 .x18 (by decide)).trans ((hreg .x18 (by decide)).trans ((hv2_reg .x18 (by decide)).trans htr)),
         iw1,
         (rw1 .x20 (by decide)).trans ((hreg .x20 (by decide)).trans ((hv2_reg .x20 (by decide)).trans sel))⟩,
        hwr.matrix h.matrix, hwr.table h.table⟩,
        (rw1 .x2 (by decide)).trans ((hreg .x2 (by decide)).trans ((hv2_reg .x2 (by decide)).trans sp)),
        hwr, ⟨hlen, fun j hj => by simp only [NodeAt, mw1]; exact hroots j hj⟩,
        by rw [if_neg eq]; exact hempty, ?_, ?_, ?_⟩
      · rw [if_neg eq, Nat.add_zero]; unfold unitCyclesVm FreshRows.plainCost; simp only [ExecCost.add] at hc1c ⊢; omega
      · simp only [ExecCost.add, hc0cl, hc1cl, hc2cl, FreshRows.plainCost]; omega
      · simp only [ExecCost.add, hc0b, hc1b, hc2b, hc0cl, hc1cl, hc2cl, hblk]
    · have hst : (Trace.Compact.plainPrice (layer l) (row91 (layer l)).size).steps + 2 ≤ 32000 := by
        rw [Trace.Compact.plainPrice, leaf_charge]; fin_cases l <;> decide
      unfold turnStepsVm; omega
theorem fresh_loop_vm (E : VmEngine hostIm guestIm retPC enterPC)
    (hret_even : retPC &&& ~~~1#64 = retPC)
    (sites : Link.SavedAt hostIm) (hc : RowVmAt guestIm pc l) (n : Nat)
    (endAt : i + n = htN l) (hl : lf < htN l) (h : FreshRows.State l pc tree lf i co s) :
    VmRun E s (seqM (fun j => PairedVerify.NewRow.htLeafM l tree j co (some lf == some j)) n i)
      (n * turnStepsVm)
      (fun t ys c =>
        t.pc = pc + 32 ∧ t.getReg .x2 = s.getReg .x2 ∧ FreshRows.Writes l lf i s t ∧
        (∀ j < n, FreshRows.Roots (i + j) t ((ys.map Prod.fst).getD j [])) ∧
        (if i ≤ lf then Trace.Recorded (layer l) lf (ys.flatMap Prod.snd) t else ys.flatMap Prod.snd = []) ∧
        c.cycles ≤ n * unitCyclesVm l + (if i ≤ lf then 5 * SFit.activeCount l else 0) ∧
        c.calls = n * (FreshRows.plainCost l).calls ∧ c.blocks = c.calls) := by
  induction n generalizing i s with
  | zero =>
    rw [seqM, Nat.zero_mul]
    refine (VmRun.of_steps_val [] (SafeSteps.refl _)).conseq le_rfl ?_
    rintro _ _ c ⟨rfl, rfl, _, hc0, hbl, hcl⟩ _
    refine ⟨by simpa only [FreshRows.resume, show i = htN l by omega, if_true] using h.pos,
      rfl, fun _ _ _ _ _ => rfl, fun _ h => by omega, by rw [if_neg (by omega)]; rfl,
      by omega, by simp [hcl], by rw [hbl, hcl]⟩
  | succ n ih =>
    rw [seqM]
    have hi : i < htN l := by omega
    have hhead := fresh_turn_vm E hret_even sites hc hi hl h
    refine VmRun.conseq (VmRun.bind (m₂ := n * turnStepsVm) hhead (fun t y _ ht _ => by
      have hm := VmRun.map (fun ys => y :: ys) (ih (i := i + 1) (by omega) ht.1)
      rw [map_eq_bind_pure_comp] at hm
      exact hm)) (by rw [Nat.succ_mul]; omega) ?_
    rintro u _ k ⟨t, y, k1, k2, ⟨htst, hsp1, hwr1, hrt1, hsv1, hcy1, hca1, hbl1⟩, _,
      ⟨ys, ⟨hpos2, hsp2, hwr2, hrt2, hsv2, hcy2, hca2, hbl2⟩, rfl⟩, _, rfl⟩ _
    refine ⟨hpos2, hsp2.trans hsp1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q a b d e
      refine (hwr2 q a b ?_ ?_).trans (hwr1 q a b d e)
      · unfold leafDst at d ⊢; omega
      · omega
    · rintro (_ | j) hj
      · rw [Nat.add_zero, List.map_cons, List.getD_cons_zero]
        exact hwr2.roots hi hrt1
      · rw [List.map_cons, List.getD_cons_succ, show i + (j + 1) = i + 1 + j by omega]
        exact hrt2 j (by omega)
    · rw [List.flatMap_cons]
      by_cases heq : lf = i
      · rw [if_pos heq] at hsv1
        rw [if_neg (by omega)] at hsv2
        rw [if_pos (by omega), hsv2, List.append_nil]
        exact hwr2.recorded (by omega) hsv1
      · rw [if_neg heq] at hsv1
        rw [hsv1, List.nil_append]
        split_ifs at hsv2 ⊢ <;> first | exact hsv2 | omega
    · simp only [ExecCost.add, Nat.succ_mul]
      split_ifs at hcy1 hcy2 ⊢ <;> omega
    · simp only [ExecCost.add, hca1, hca2, Nat.succ_mul, Nat.add_comm]
    · simp only [ExecCost.add, hbl1, hbl2, hca1, hca2]
theorem fresh_run_vm (E : VmEngine hostIm guestIm retPC enterPC)
    (hret_even : retPC &&& ~~~1#64 = retPC)
    (sites : Link.SavedAt hostIm)
    (sharedInit : CodeAt guestIm 0x5020 Winner.helpers)
    (stub : CodeAt guestIm (foldStubPC l) (foldStubCode l))
    (place : pc + 8 = Winner.callPC l true)
    (hc : CodeAt guestIm pc (freshCodeVm l)) (hp : s.pc = pc)
    (hl : lf < htN l) (tr : s.getReg .x18 = w tree) (leaf : s.getReg .x19 = w lf)
    (start : Matrix (layer l) co s) (ro : FreshRows.Table l s) :
    VmRun E s (seqM (fun j => PairedVerify.NewRow.htLeafM l tree j co (some lf == some j)) (htN l) 0)
      (30 * 2 + htN l * turnStepsVm)
      (fun t ys c =>
        t.pc = pc + 40 ∧ t.getReg .x2 = s.getReg .x2 ∧ FreshRows.Writes l lf 0 s t ∧
        StagedEnds (plan (layer l) tree) t (ys.map Prod.fst) ∧
        Trace.Recorded (layer l) lf (ys.flatMap Prod.snd) t ∧
        c.cycles ≤ 60 + htN l * unitCyclesVm l + 5 * SFit.activeCount l ∧
        c.calls = htN l * (FreshRows.plainCost l).calls ∧ c.calls = c.blocks) := by
  obtain ⟨first, body⟩ := split_code hc
  change CodeAt guestIm (pc + 8) (rowVm l) at body
  have hpre := symRun_safe_reloc FreshRows.firstBlock rfl first s hp trivial
  have hfb : FreshRows.firstBlock.res.steps = 2 := rfl
  let v := FreshRows.firstBlock.res.st.toState s (FreshRows.firstBlock.res.pc.eval s + (pc - 0x1000#64))
  have hv_st : FreshRows.State l (pc + 8) tree lf 0 co v :=
    ⟨by rw [FreshRows.resume, if_neg (by omega)]; exact bv_reloc_pc0 pc 8,
     ⟨tr, rfl, leaf⟩, fun j hj k hk => start j hj k hk, table_keep_high ro (fun _ _ => rfl)⟩
  have hloop := fresh_loop_vm E hret_even sites (rowVm_placed sharedInit stub place body) (htN l) (Nat.zero_add _) hl hv_st
  refine (VmRun.steps_then hpre hloop).conseq (by rw [hfb]) ?_
  rintro t ys c ⟨c0, c1, _, hc0c, hc0b, hc0cl, ⟨hpos, hsp, hwr, hrt, hsv, hcy, hca, hbl⟩, _, rfl⟩ _
  rw [if_pos (Nat.zero_le _)] at hsv hcy
  refine ⟨hpos.trans (BitVec.add_assoc pc 8 32), hsp, hwr,
    ⟨fun j hj => by simpa only [Nat.zero_add] using (hrt j hj).1,
     fun j hj => by simpa only [Nat.zero_add, leafDst, w] using (hrt j hj).2⟩,
    hsv, by simp only [ExecCost.add, hfb] at hc0c ⊢; omega,
    by simp only [ExecCost.add, hc0cl, hca, Nat.zero_add],
    by simp only [ExecCost.add, hc0cl, hc0b, hca, hbl, Nat.zero_add]⟩
theorem fresh_args_safe (hc : CodeAt guestIm pc (FreshRows.args l)) (hp : s.pc = pc)
    {gd : PairedVerify.Item} {cr : Nat} (dg : Mid.DigMem s gd) (carry : s.getMem 0x1a038 = w cr) :
    ∃ t, SafeSteps guestIm s 16 16 t ∧ t.pc = pc + 64 ∧ t.getReg .x4 = 0x3000 ∧
      (∀ q, t.getMem q = s.getMem q) ∧ FreshRows.Params l gd.pos cr t := by
  obtain ⟨t, hst, hpost⟩ := FreshRows.args_run hc hp dg carry
  suffices ∃ u, SafeSteps guestIm s 16 16 u by
    obtain ⟨u, hu⟩ := this; exact ⟨_, Steps.det hu.toSteps hst ▸ hu, hpost⟩
  fin_cases l
  · exact ⟨_, symRun_safe_reloc FreshRows.arg0 rfl hc s hp (by simp only [obligsSafe, FreshRows.arg0.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval]; try decide)⟩
  · exact ⟨_, symRun_safe_reloc FreshRows.arg1 rfl hc s hp (by simp only [obligsSafe, FreshRows.arg1.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval]; try decide)⟩
  · exact ⟨_, symRun_safe_reloc FreshRows.arg2 rfl hc s hp (by simp only [obligsSafe, FreshRows.arg2.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval]; try decide)⟩
theorem lower_search_bridge {p : Parts} (fit : p.Fits)
    (hlow : Sr.UO.Retry.Lower.At hostIm)
    (hfail : ∃ d, CodeAt hostIm outPC [p.fail] ∧ decodeInstruction p.fail = some (.base (.JAL .x0 d)) ∧ outPC + signExtend21 d = retPC)
    (hwin : ∃ d, CodeAt hostIm 0x26d0 [p.win] ∧ decodeInstruction p.win = some (.base (.JAL .x0 d)) ∧ 0x26d0 + signExtend21 d = retPC)
    {gd : PairedVerify.Item} {cr : Nat} {ends : List (List Node)}
    (lt : cr < htCarryT (l.val + 1)) (g : MachineState)
    (hpar : FreshRows.Params l gd.pos cr g)
    (hdata : DataAt p.runtime.data (dataBase p.runtime) g)
    (hroots : StagedEnds (plan (layer l) (htTree l gd.pos.nat)) g ends) :
    NativeBridge hostIm retPC 0x3010#64 g
      (fullUP (FreshRows.upper gd.pos l ends) (accU (skipOK (l.val + 1)) (l.val + 1) cr) (htShape l) (htHeight l))
      (Sr.UO.Retry.Lower.price (layer l) + 1)
      (fun g' y c =>
        g'.pc = g.pc + 4#64 ∧
        Sr.UO.OfferFix (FreshRows.parentAt l gd.pos cr) g' ∧
        MemEqOutside FreshRows.searchFrame g g' ∧
        g'.getReg .x2 = w 0xf9ff70 ∧
        DataAt p.runtime.data (dataBase p.runtime) g' ∧
        c.blocks ≤ (htShape l).lazyHard (fun _ => 1) (htHeight l) + mTop l ∧
        c.cycles + 104550 ≤ Sr.UO.Retry.Lower.price (layer l) ∧
        match y with
        | none => g'.getReg .x10 = 0
        | some (pair, ans) =>
            g'.getReg .x10 = 1 ∧ Machine.PairAt g' 0x60000 (htShape l) pair ∧
            WDigs g' ((decodeHWotsTarget (l.val + 1) cr ans).getD []) (htL (l.val + 1))) := by
  intro h hpc hra hregs hmem
  have hlo (a : Word) (ha : a.toNat < VM_LO) : h.getMem a = g.getMem a := hmem a (Or.inl ha)
  have hhi (a : Word) (ha : VM_HI ≤ a.toNat) : h.getMem a = g.getMem a := hmem a (Or.inr ha)
  have hdb : dataBase p.runtime = 0xfd7940 := p.base_addr fit
  have hdata_h : DataAt p.runtime.data (dataBase p.runtime) h := fun k hk => by
    have hge : VM_HI ≤ (BitVec.ofNat 64 (dataBase p.runtime + 8 * k)).toNat := by
      have hlen : dataBase p.runtime + p.runtime.data.length = MEMORY_BYTES := (p.layout fit).2
      rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hlen; omega)]
      unfold VM_HI; omega
    exact (hhi _ hge).trans (hdata k hk)
  obtain ⟨_, ro, book⟩ := p.data_at fit hdata_h
  obtain ⟨_, tables, _, clip⟩ := p.table_at fit hdata_h
  have hpar_h : Sr.UO.Retry.Lower.Parent h (FreshRows.parentAt l gd.pos cr) :=
    ⟨(hregs .x10 (by decide) (by decide)).trans hpar.packet,
     (hregs .x11 (by decide) (by decide)).trans hpar.parent,
     (hregs .x28 (by decide) (by decide)).trans hpar.value,
     (hregs .x29 (by decide) (by decide)).trans hpar.metadata,
     rfl, ro, tables, clip⟩
  have hroots_h : StagedEnds (plan (layer l) (htTree l gd.pos.nat)) h ends := by
    refine ⟨hroots.size, fun i hi j hj => ?_⟩
    have hsp := TreeT.leafSpace (l := layer l) ⟨i, hi⟩
    have hup := hsp.dstHi
    dsimp only at hup
    unfold leafDst at hup
    refine node_keep (by omega) (hroots.mem i hi j hj) fun z _ hz => hlo z (by unfold VM_LO; omega)
  have hrun := Sr.UO.Retry.Lower.msU_run_fixed hlow hpc l.isLt (FreshRows.parent_lt l gd.pos) lt
    ((hregs .x3 (by decide) (by decide)).trans hpar.book) (book _) hpar_h hroots_h
    ((hregs .x2 (by decide) (by decide)).trans hpar.stack) (by decide) (by decide) (by decide)
    ((hregs .x12 (by decide) (by decide)).trans hpar.word)
  refine SimRun.then_steps_var (M := 1) hrun ?_
  rintro h' y c ⟨hfix, hfr, hsp, hbl, hcy, hout⟩ _
  have hsm := FreshRows.short_frame hfr
  have hpvm : PreservesVM h h' := by
    apply PreservesVM.of_memEqOutside hsm
    intro r hr
    simp only [FreshRows.searchFrame, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> left <;> unfold VM_LO <;> omega
  have hbound : 0xfa0000 ≤ dataBase p.runtime := by rw [hdb]; decide
  have hdt := Sr.UO.search_data (by decide) hbound (p.layout fit).2 hdata_h hfr
  have hmg : MemEqOutside FreshRows.searchFrame g (mkGuestState g h') := mkGuestState_memEqOutside hmem hsm
  have hdt_g : DataAt p.runtime.data (dataBase p.runtime) (mkGuestState g h') := fun k hk => by
    have hge : VM_HI ≤ (BitVec.ofNat 64 (dataBase p.runtime + 8 * k)).toNat := by
      have hlen : dataBase p.runtime + p.runtime.data.length = MEMORY_BYTES := (p.layout fit).2
      rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hlen; omega)]; unfold VM_HI; omega
    exact (mkGuestState_getMem_safe g h' (Or.inr hge)).trans (hdt k hk)
  obtain ⟨_, ro_g, _⟩ := p.data_at fit hdt_g
  obtain ⟨_, tables_g, _, clip_g⟩ := p.table_at fit hdt_g
  have hfix_g : Sr.UO.OfferFix (FreshRows.parentAt l gd.pos cr) (mkGuestState g h') :=
    ⟨(mkGuestState_getMem_safe g h' (Or.inl (by decide))).trans hfix.hd,
     (mkGuestState_getMem_safe g h' (Or.inl (by decide))).trans hfix.tree,
     (mkGuestState_getMem_safe g h' (Or.inl (by decide))).trans hfix.z6,
     (mkGuestState_getMem_safe g h' (Or.inl (by decide))).trans hfix.z7,
     (mkGuestState_getMem_safe g h' (Or.inl (by decide))).trans hfix.cr,
     (mkGuestState_getMem_safe g h' (Or.inl (by decide))).trans hfix.m,
     hfix.addr, ro_g, tables_g, clip_g⟩
  cases y with
  | none =>
    obtain ⟨df, hcf, hdecf, hdstf⟩ := hfail
    have hj := Sr.UO.Retry.jump hcf df hdecf hout.1
    rw [hdstf] at hj
    refine ⟨1, 1, h'.setPC retPC, le_rfl, hj, rfl, hpvm, mkGuestState g (h'.setPC retPC), rfl,
      mkGuestState_getReg_x1 g (h'.setPC retPC), fun _ h0 h1 => mkGuestState_getReg_ne g (h'.setPC retPC) h0 h1,
      fun _ ha => mkGuestState_getMem_safe g (h'.setPC retPC) ha, rfl, hfix_g, hmg,
      (mkGuestState_getReg_ne g _ (by decide) (by decide)).trans (hsp.trans ((hregs .x2 (by decide) (by decide)).trans hpar.stack)),
      hdt_g, by simpa only [ExecCost.add, Nat.add_zero] using hbl,
      by simp only [ExecCost.add]; omega,
      (mkGuestState_getReg_ne g _ (by decide) (by decide)).trans hout.2⟩
  | some z =>
    rcases z with ⟨pair, ans⟩
    obtain ⟨dw, hcw, hdecw, hdstw⟩ := hwin
    have hj := Sr.UO.Retry.jump hcw dw hdecw hout.1
    rw [hdstw] at hj
    refine ⟨1, 1, h'.setPC retPC, le_rfl, hj, rfl, hpvm, mkGuestState g (h'.setPC retPC), rfl,
      mkGuestState_getReg_x1 g (h'.setPC retPC), fun _ h0 h1 => mkGuestState_getReg_ne g (h'.setPC retPC) h0 h1,
      fun _ ha => mkGuestState_getMem_safe g (h'.setPC retPC) ha, rfl, hfix_g, hmg,
      (mkGuestState_getReg_ne g _ (by decide) (by decide)).trans (hsp.trans ((hregs .x2 (by decide) (by decide)).trans hpar.stack)),
      hdt_g, by simpa only [ExecCost.add, Nat.add_zero] using hbl,
      by simp only [ExecCost.add]; omega,
      (mkGuestState_getReg_ne g _ (by decide) (by decide)).trans hout.2.1, ?_, ?_⟩
    · refine Release.pair (s := h') (a := 0x60000) (b := 0x60000) (by omega) ?_ hout.2.2.1
      intro k hk
      have hmax : Release.words l ≤ 8192 := by fin_cases l <;> decide
      exact mkGuestState_getMem_safe g (h'.setPC retPC) (Or.inl (by
        rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega))
    · intro k hk
      have hmax : htL (l.val + 1) ≤ 22 := by fin_cases l <;> decide
      refine (mkGuestState_getMem_safe g (h'.setPC retPC) (Or.inl ?_)).trans (hout.2.2.2 k hk)
      simp only [S2795.Machine.Img.ADDR_WOTS_DIGS, BitVec.toNat_add, BitVec.toNat_ofNat]
      unfold VM_LO; omega
theorem reread_vm (E : VmEngine hostIm guestIm retPC enterPC)
    {q : VT × VT} {U : Sr.UO.Up}
    (hc : CodeAt guestIm pc FreshRows.reread) (hp : s.pc = pc)
    (a : Machine.PairAt s 0x60000 (htShape l) q)
    (ok : Sr.UO.UpOK U) (fix : Sr.UO.OfferFix U s) :
    VmRun E s (hQuery (wireHWots U.y U.tree U.lf 0 q.1.val q.2.val)) (30 * 14 + 23)
      (fun t _ c => t.pc = pc + 60 ∧ t.getReg .x2 = s.getReg .x2 ∧
        MemEqOutside FreshRows.readFrame s t ∧ c.cycles ≤ 30 * 14 + ORACLE_QUERY_RISCV_CYCLES + 23 ∧
        c.blocks = 1 ∧ c.calls = 1) := by
  have hpre_sf := symRun_safe_reloc FreshRows.payloadBlock rfl (split_code hc).1 s hp (by
    simp only [obligsSafe, FreshRows.payloadBlock.res, obligAllSafe, obligHoldsSafe, Addr.eval, ShrincsGolfCandidate.M167_2832.Machine.Rv.E.eval]; try decide)
  obtain ⟨u, hpre_st, pos, h5, h10, h11, h12, va, vb, sp, mem⟩ := FreshRows.payload_run (split_code hc).1 hp a
  have hpre : SafeSteps guestIm s 14 14 u := Steps.det hpre_sf.toSteps hpre_st ▸ hpre_sf
  have fx := fix.placed (t := u) fun x hx => mem x (by simp [Sr.UO.placed, Sr.UO.UB] at hx ⊢; exact hx.1)
  have hf := (CodeAt.fetch_at hc 14 0x73 rfl u pos).trans decode_ecall
  have hv := hashArgumentsValid_of u _ _ 1 h10 h11 h12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hsafe : SafeHash u := by unfold SafeHash; rw [h10, h11, h12]; decide
  have hq : hashInput u = wireHWots U.y U.tree U.lf 0 q.1.val q.2.val :=
    Sr.UO.msg_input u U 0x4920 _ _ ok fx (.inr rfl) h10 h11 vb va
  refine (VmRun.steps_then hpre (VmRun.of_hash (E := E) hf h5 hv hsafe hq)).conseq le_rfl ?_
  rintro _ ans c ⟨c0, c1, _, hc0c, hc0b, hc0cl, ⟨rfl, _, hc1c, hc1b, hc1cl⟩, _, rfl⟩ _
  have hqb : (wireHWots U.y U.tree U.lf 0 q.1.val q.2.val).blocks = 1 := by
    unfold wireHWots; exact ShrincsGolfCandidate.S2795.Wire.mkQuery_blocks 1 (by decide) _
  refine ⟨by rw [writeHash_pc, pos, BitVec.add_assoc]; rfl,
    (writeHash_getReg u ans _).trans sp, ?_, ?_,
    by simp only [ExecCost.add, hc0b, hc1b, hqb, Nat.zero_add],
    by simp only [ExecCost.add, hc0cl, hc1cl, Nat.zero_add]⟩
  · intro x hx
    simp only [FreshRows.readFrame, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx
    refine Eq.trans ?_ (mem x (by simpa using hx.1))
    have out := hx.2
    apply writeHash_getMem_ne <;> rw [h12] <;> rintro rfl <;> revert out <;> decide
  · simp only [ExecCost.add, hqb, Nat.mul_one] at hc1c ⊢; omega
end FreshRowsVm
section StoreCarrySafe
open Retry Store Fold91
variable {im : Image} {pc : Word} {s t : MachineState} {gd : PairedVerify.Item}
  {l : Fin 3} {n : Nat} {win : Selected}
theorem store_write_safe (hc : CodeAt im pc (Store.code l)) (hp : s.pc = pc)
    (dg : Mid.DigMem s gd) (hn : n < 26) (size : cell s (Store.count l) = w n)
    (a : PairAt s 0x60000 (htShape l) win.pair) (ok : WotsOK (l.val + 1) win.word)
    (digitsAt : WDigs s win.word (htL (l.val + 1))) :
    ∃ t, SafeSteps im s (Store.cost l) (Store.cost l + 3) t ∧ t.pc = pc + 136 ∧
      t.getReg .x20 = w (recordAt l n) ∧ MemEqOutside (Store.frame l n) s t ∧
      cell t (Store.count l) = w (n + 1) ∧ WinAt t l n (htTree l gd.pos.nat) win := by
  obtain ⟨t_orig, hst_orig, hpost_orig⟩ := Store.write_run hc hp dg hn size a ok digitsAt
  obtain ⟨head, r⟩ := split_code hc
  change CodeAt im (pc + 80) _ at r
  obtain ⟨move, r⟩ := split_code r
  change CodeAt im (pc + 80 + 20) _ at r
  obtain ⟨args, copy⟩ := split_code r
  change CodeAt im (pc + 80 + 20 + 16) _ at copy
  obtain ⟨hd, r1⟩ := split_code head
  change CodeAt im (pc + 36) _ at r1
  obtain ⟨ptr, post⟩ := split_code r1
  obtain ⟨u0, su0, pu0, _, m0, key, _, num, addr, stride⟩ := winner_head_safe hd hp dg
  have hptr_sf : ∃ u, SafeSteps im u0 9 12 u := by
    fin_cases l
    · exact ⟨_, symRun_safe_reloc Store.ptr0 rfl ptr u0 pu0 trivial⟩
    · exact ⟨_, symRun_safe_reloc Store.ptr1 rfl ptr u0 pu0 trivial⟩
    · exact ⟨_, symRun_safe_reloc Store.ptr2 rfl ptr u0 pu0 trivial⟩
  obtain ⟨_, hptr_sf⟩ := hptr_sf
  obtain ⟨u1, su1, pu1, a1, m1⟩ := Store.pointers_run ptr pu0 key (num.trans size) addr stride
  have hsu1 : SafeSteps im u0 9 12 u1 := Steps.det hptr_sf.toSteps su1 ▸ hptr_sf
  have hpub_sf := symRun_safe_reloc Store.pub rfl post u1 pu1 (by
    simp only [obligsSafe, Store.pub.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, a1.addr, a1.num, BitVec.add_zero]
    unfold Store.count recordAt base SFit.retry
    constructor <;> exact safeAccessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega) (Or.inl (by unfold VM_LO; omega)))
  obtain ⟨u, su2, pu, reg, num', key', mem⟩ := Store.publish_run post pu1 hn a1
  have hsu2 : SafeSteps im u1 2 2 u := Steps.det hpub_sf.toSteps su2 ▸ hpub_sf
  have hsu := (su0.trans hsu1).trans hsu2
  obtain ⟨lo, sep, hi, al, pos, max⟩ := Store.bounds l hn
  have hcountLo : 0x18040 ≤ Store.count l ∧ Store.count l < 0x18058 := by unfold Store.count; omega
  have keep (d : Nat) (hd : d < 0x10000 ∨ 0x60000 ≤ d ∧ d < 0x70000) :
      cell u d = cell s d :=
    (mem _ (Resume.distinct (by omega) (by omega) (by omega))
      (Resume.distinct (by omega) (by omega) (by omega))).trans ((m1 _).trans (m0 _))
  have orig : PairAt u 0x60000 (htShape l) win.pair := by
    refine Release.pair (a := 0x60000) (b := 0x60000) (by omega) ?_ a
    have cap : Release.words l ≤ 8192 := by fin_cases l <;> decide
    exact fun k hk => keep _ (by omega)
  have hpu : u.pc = pc + 80 := by
    rw [pu]; change pc + 36 + 36 + 8 = pc + 80; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  obtain ⟨v, huv, pv, rv, _, _⟩ :=
    Release.save_retry_safe (i := n) (by change n ≤ 25; omega) l.isLt move hpu reg.src reg.dst reg.stop orig
  have hdig_sf : ∃ u, SafeSteps im v 4 4 u := by
    fin_cases l
    · exact ⟨_, symRun_safe_reloc Store.dig0 rfl args v pv trivial⟩
    · exact ⟨_, symRun_safe_reloc Store.dig1 rfl args v pv trivial⟩
    · exact ⟨_, symRun_safe_reloc Store.dig0 rfl args v pv trivial⟩
  obtain ⟨_, hdig_sf⟩ := hdig_sf
  obtain ⟨z, hvz, pz, src, dst, stop, _, _⟩ := Store.digits_run args pv ((rv _ (by decide)).trans reg.addr)
  have hsfz : SafeSteps im v 4 4 z := Steps.det hdig_sf.toSteps hvz ▸ hdig_sf
  obtain ⟨t, hzt, _⟩ := Release.move_run_safe (a := 0x1260) (n := htL (l.val + 1))
    copy pz pos src dst stop (by decide) (by omega) (.inl (by omega))
    (by unfold MEMORY_BYTES; omega) (by unfold MEMORY_BYTES; omega)
    (Or.inl (by unfold VM_LO; omega)) (Or.inl (by unfold VM_LO; omega))
  have htot := ((hsu.trans huv).trans hsfz).trans hzt
  have hbill : 9 + 9 + 2 + 5 * Release.words l + 4 + 5 * htL (l.val + 1) = Store.cost l ∧
      9 + 12 + 2 + 5 * Release.words l + 4 + 5 * htL (l.val + 1) = Store.cost l + 3 := by
    unfold Store.cost; omega
  have hsf : SafeSteps im s (Store.cost l) (Store.cost l + 3) t := htot.of_eq hbill.1 hbill.2
  exact ⟨_, Steps.det hsf.toSteps hst_orig ▸ hsf, hpost_orig⟩
theorem store_route_safe {entry : Word} (fail : Bool) (hc : CodeAt im entry (Store.route fail))
    (hp : s.pc = entry) (tag : s.getMem 0x1a040 = pc + 188) (al : Store.Aligned pc) :
    ∃ t, SafeSteps im s 3 3 t ∧ t.pc = (if fail then pc + 328 else pc + 188) ∧
      ∀ q, t.getMem q = s.getMem q := by
  obtain ⟨head, go⟩ := split_code hc
  change CodeAt im (entry + 8) _ at go
  have hst := symRun_safe_reloc Store.loadBlock rfl head s hp (by
    simp only [obligsSafe, Store.loadBlock.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval]; try decide)
  let v := Store.loadBlock.res.st.toState s (Store.loadBlock.res.pc.eval s + (entry - 0x1000#64))
  have pos : v.pc = entry + 8 := bv_reloc_pc0 entry 8
  have r : v.getReg .x6 = pc + 188 := tag
  let off := if fail then 140#12 else 0#12
  have hf : fetch im v = some (.base (.JALR .x0 .x6 off)) :=
    (CodeAt.fetch_at go 0 _ rfl v (by simpa using pos)).trans (by cases fail <;> rfl)
  let toPC := if fail then pc + 328 else pc + 188
  have hstep : ordinaryStep v (.base (.JALR .x0 .x6 off)) = some (v.setPC toPC) := by
    cases fail
    · simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, off, toPC, r, signExtend12]
      exact congrArg v.setPC al.1
    · have eq : pc + 188 + 140 = pc + 328 := BitVec.add_assoc _ _ _
      simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, off, toPC, r, signExtend12]
      change v.setPC ((pc + 188 + 140) &&& ~~~1#64) = _
      rw [eq, al.2]; rfl
  exact ⟨_, hst.trans (SafeSteps.step hf hstep trivial (SafeSteps.refl _)), rfl, fun _ => rfl⟩
theorem carry_run_safe {l : Fin 4} {i : Nat} {q : VT × VT}
    (hc : CodeAt im pc (Carry.code l)) (hp : s.pc = pc)
    (hi : i < 26) (key : l.val ≠ 3 → s.getReg .x20 = w (recordAt l i))
    (pair : PairAt s (w (Carry.base l i)) (htShape l) q) (dg : Mid.DigMem s gd) :
    ∃ t, SafeSteps im s 28 43 t ∧ t.pc = pc + 112 ∧
      t.getMem 0x1a038 = w (auth0Strip l (sibling gd.pos l q)).2 ∧
      t.getMem (Carry.slot l) = s.getReg .x20 ∧
      ∀ a, a ≠ 0x1a038 → a ≠ Carry.slot l → t.getMem a = s.getMem a := by
  obtain ⟨t_orig, hst_orig, hpost_orig⟩ := Carry.run hc hp hi key pair dg
  obtain ⟨p, r⟩ := split_code hc
  change CodeAt im (pc + 20) _ at r
  obtain ⟨idx, r⟩ := split_code r
  change CodeAt im (pc + 20 + 40) _ at r
  obtain ⟨limb, r⟩ := split_code r
  change CodeAt im (pc + 20 + 40 + 24) _ at r
  obtain ⟨rd, sv⟩ := split_code r
  have lf := HtS.leaf_bound gd.pos l.isLt
  have hp_sf : ∃ u, SafeSteps im s 5 5 u := by
    fin_cases l
    · exact ⟨_, symRun_safe_reloc Carry.parent0 rfl p s hp (by simp only [obligsSafe, Carry.parent0.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval]; try decide)⟩
    · exact ⟨_, symRun_safe_reloc Carry.parent1 rfl p s hp (by simp only [obligsSafe, Carry.parent1.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval]; try decide)⟩
    · exact ⟨_, symRun_safe_reloc Carry.parent2 rfl p s hp (by simp only [obligsSafe, Carry.parent2.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval]; try decide)⟩
    · exact ⟨_, symRun_safe_reloc Carry.parent3 rfl p s hp (by simp only [obligsSafe, Carry.parent3.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval]; try decide)⟩
  obtain ⟨_, hp_sf⟩ := hp_sf
  obtain ⟨a, sa, pa, ptr, _, ma⟩ := Carry.parent_run p hp hi key
  have hsa : SafeSteps im s 5 5 a := Steps.det hp_sf.toSteps sa ▸ hp_sf
  have hi_sf : ∃ u, SafeSteps im a 10 13 u := by
    fin_cases l
    · exact ⟨_, symRun_safe_reloc Carry.index0 rfl idx a pa (by simp only [obligsSafe, Carry.index0.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval]; try decide)⟩
    · exact ⟨_, symRun_safe_reloc Carry.index1 rfl idx a pa (by simp only [obligsSafe, Carry.index1.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval]; try decide)⟩
    · exact ⟨_, symRun_safe_reloc Carry.index2 rfl idx a pa (by simp only [obligsSafe, Carry.index2.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval]; try decide)⟩
    · exact ⟨_, symRun_safe_reloc Carry.index3 rfl idx a pa (by simp only [obligsSafe, Carry.index3.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval]; try decide)⟩
  obtain ⟨_, hi_sf⟩ := hi_sf
  obtain ⟨b, ab, pb, bptr, mb⟩ := Carry.index_run idx pa ptr lf ((ma _ (by fin_cases l <;> decide)).trans (dg.leaf l l.isLt))
  have hab : SafeSteps im a 10 13 b := Steps.det hi_sf.toSteps ab ▸ hi_sf
  obtain ⟨sib, hv⟩ := HtS.sibling_mem gd.pos l.isLt pair
  have sep := Carry.room l hi lf
  have hslot_lt : (Carry.slot l).toNat ≤ 0x1a060 := by fin_cases l <;> decide
  have away (k : Nat) (hk : k ≤ 8) : Carry.addr l i (gd.pos.leafAt l) + w k ≠ Carry.slot l := by
    unfold Carry.addr w; unfold Ne
    rw [bv_ofNat_add, bv_ofNat_add, ← BitVec.toNat_inj, bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at sep; omega)]
    omega
  have haddr_hi : Carry.base l i + 32 * (HtS.lfN l (gd.pos.leafAt l) ^^^ 1) + 16 ≤ VM_LO := by
    have hlt : HtS.lfN l (gd.pos.leafAt l) < 2048 := by
      unfold HtS.lfN shallow leafIdx; split <;> fin_cases l <;> simp [htHeight, htN, htDeep] at * <;> omega
    have hx := Nat.xor_lt_two_pow (n := 11) hlt (by decide : 1 < 2 ^ 11)
    unfold Carry.base Retry.heap Retry.base SFit.retry VM_LO; split_ifs <;> omega
  have hok_limb : safeAccessValid (b.getReg .x10) 8 = true ∧ safeAccessValid (b.getReg .x10 + 8) 8 = true := by
    rw [bptr, Carry.addr, w, w, bv_ofNat_add, show (8 : Word) = w 8 from rfl, w, bv_ofNat_add]
    constructor <;> exact safeAccessValid_of_align8 (by omega) (by unfold MEMORY_BYTES at sep ⊢; omega) (Or.inl (by unfold VM_LO at haddr_hi ⊢; omega))
  have hl_sf : ∃ u, SafeSteps im b 6 6 u := by
    fin_cases l
    · exact ⟨_, symRun_safe_reloc Carry.limbs0 rfl limb b pb (by simp only [obligsSafe, Carry.limbs0.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact hok_limb.symm)⟩
    · exact ⟨_, symRun_safe_reloc Carry.limbs1 rfl limb b pb (by simp only [obligsSafe, Carry.limbs1.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact hok_limb.symm)⟩
    · exact ⟨_, symRun_safe_reloc Carry.limbs2 rfl limb b pb (by simp only [obligsSafe, Carry.limbs2.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact hok_limb.symm)⟩
    · exact ⟨_, symRun_safe_reloc Carry.limbs3 rfl limb b pb (by simp only [obligsSafe, Carry.limbs3.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact hok_limb.symm)⟩
  obtain ⟨_, hl_sf⟩ := hl_sf
  obtain ⟨c, bc, pc', lo, high, hd, hk, _⟩ := Carry.limbs_run limb pb hi lf bptr
    ((mb _).trans ((ma _ (by simpa using away 0 (by decide))).trans sib.1))
    ((mb _).trans ((ma _ (away 8 le_rfl)).trans sib.2.1))
  have hbc : SafeSteps im b 6 6 c := Steps.det hl_sf.toSteps bc ▸ hl_sf
  have cap : 0 < htCarryT l ∧ htCarryT l ≤ 2 ^ 20 := by fin_cases l <;> decide
  obtain ⟨d, hcd, pd, _, _, _⟩ := residue_run_safe rd c pc' _ _ cap.1 cap.2 (.inl hv) lo high hd hk
  have hsv_sf := symRun_safe_reloc Carry.saveBlock rfl sv d pd (by
    simp only [obligsSafe, Carry.saveBlock.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval]; try decide)
  have htot := (((hsa.trans hab).trans hbc).trans hcd).trans hsv_sf
  exact ⟨_, Steps.det htot.toSteps hst_orig ▸ htot, hpost_orig⟩
end StoreCarrySafe
section RowVm
open Retry Winner FreshRows Store Row Fold91
def stageVm (l : Fin 3) : List (BitVec 32) := driverVm l 0x0f80006f ++ Store.code l
theorem stageVm_len (l : Fin 3) : (stageVm l).length = 81 := by
  rw [stageVm, List.length_append, driverVm_len, Store.length]
def rowCodeVm (l : Fin 3) : List (BitVec 32) :=
  Carry.code (Row.parent l) ++ (Row.setup l ++ ([Row.go l] ++
    (stageVm l ++ ([Row.hit l] ++ [Row.miss l]))))
theorem rowCodeVm_len (l : Fin 3) : (rowCodeVm l).length = 122 := by
  simp only [rowCodeVm, List.length_append, Carry.length, stageVm_len]; fin_cases l <;> rfl
def rowBodyVm : List (BitVec 32) :=
  rowCodeVm 2 ++ (rowCodeVm 1 ++ (rowCodeVm 0 ++ (Winner.helpers ++
    (foldStubsVm ++ (List.replicate 174 (19 : BitVec 32) ++
      (searchBridgeVm ++ (Store.shared ++ Carry.code 0)))))))
theorem rowBodyVm_len : rowBodyVm.length = 661 := by
  simp only [rowBodyVm, List.length_append, rowCodeVm_len, Winner.helpers_length,
    foldStubsVm_len, List.length_replicate, searchBridgeVm_len, (Store.lengths 0).2, Carry.length]
structure RowVmLinked (guestIm hostIm : Image) (p : Parts) (retPC : Word) (l : Fin 3) : Prop where
  carry : CodeAt guestIm (Row.start l) (Carry.code (Row.parent l))
  args : CodeAt guestIm (Row.start l + 112) (Row.setup l)
  launch : CodeAt guestIm (Row.start l + 152) [Row.go l]
  driver : CodeAt guestIm (Row.entry l) (driverVm l 0x0f80006f)
  store : CodeAt guestIm (Row.entry l + 188) (Store.code l)
  padNop : CodeAt guestIm 0x53ec [19#32]
  bridge : CodeAt guestIm 0x53f0 searchBridgeVm
  read : CodeAt guestIm 0x53f8 FreshRows.reread
  yes : CodeAt guestIm (0x53f8 + 60) (Store.route false)
  no : CodeAt guestIm (0x53f8 + 72) (Store.route true)
  sharedInit : CodeAt guestIm 0x5020 Winner.helpers
  stub : CodeAt guestIm (foldStubPC l) (foldStubCode l)
  hitExit : CodeAt guestIm (Row.entry l + 324) [Row.hit l]
  missExit : CodeAt guestIm (Row.entry l + 328) [Row.miss l]
  lowerExit : ∃ d, CodeAt guestIm (Starts.pc (layer l) 128) [p.exit l] ∧
    decodeInstruction (p.exit l) = some (.base (.JAL .x0 d)) ∧
    Starts.pc (layer l) 128 + signExtend21 d = Row.entry l
  hostLower : Sr.UO.Retry.Lower.At hostIm
  hostFail : ∃ d, CodeAt hostIm Sr.UO.Retry.outPC [p.fail] ∧
    decodeInstruction p.fail = some (.base (.JAL .x0 d)) ∧
    Sr.UO.Retry.outPC + signExtend21 d = retPC
  hostWin : ∃ d, CodeAt hostIm 0x26d0 [p.win] ∧
    decodeInstruction p.win = some (.base (.JAL .x0 d)) ∧
    0x26d0 + signExtend21 d = retPC
theorem rowBodyVm_linked {guestIm hostIm : Image} {p : Parts} {retPC : Word}
    (hexit_eq : p.exit = Row.exit)
    (hc : CodeAt guestIm 0x4a68 rowBodyVm)
    (hexit : ∀ l : Fin 3, CodeAt guestIm (Starts.pc (layer l) 128) [p.exit l])
    (hlow : Sr.UO.Retry.Lower.At hostIm)
    (hfail : ∃ d, CodeAt hostIm Sr.UO.Retry.outPC [p.fail] ∧
      decodeInstruction p.fail = some (.base (.JAL .x0 d)) ∧ Sr.UO.Retry.outPC + signExtend21 d = retPC)
    (hwin : ∃ d, CodeAt hostIm 0x26d0 [p.win] ∧
      decodeInstruction p.win = some (.base (.JAL .x0 d)) ∧ 0x26d0 + signExtend21 d = retPC) :
    (∀ k, RowVmLinked guestIm hostIm p retPC k) ∧ CodeAt guestIm 0x544c (Carry.code 0) := by
  obtain ⟨c2, r⟩ := split_code hc
  rw [Fold91.next, rowCodeVm_len] at r; change CodeAt guestIm 0x4c50 _ at r
  obtain ⟨c1, r⟩ := split_code r
  rw [Fold91.next, rowCodeVm_len] at r; change CodeAt guestIm 0x4e38 _ at r
  obtain ⟨c0, r⟩ := split_code r
  rw [Fold91.next, rowCodeVm_len] at r; change CodeAt guestIm 0x5020 _ at r
  obtain ⟨helpers, r⟩ := split_code r
  rw [Fold91.next, Winner.helpers_length] at r; change CodeAt guestIm 0x5114 _ at r
  obtain ⟨stubs, r⟩ := split_code r
  rw [Fold91.next, foldStubsVm_len] at r; change CodeAt guestIm 0x5138 _ at r
  obtain ⟨hpad, r⟩ := split_code r
  rw [Fold91.next, List.length_replicate] at r; change CodeAt guestIm 0x53f0 _ at r
  have hpadNop : CodeAt guestIm 0x53ec [19#32] := by
    have hs := CodeAt.sub hpad 173 1 (by decide)
    simpa [List.drop_replicate, List.take_replicate] using hs
  obtain ⟨bridge, r⟩ := split_code r
  rw [Fold91.next, searchBridgeVm_len] at r; change CodeAt guestIm 0x53f8 _ at r
  obtain ⟨sh, carry0⟩ := split_code r
  rw [Fold91.next, (Store.lengths 0).2] at carry0; change CodeAt guestIm 0x544c _ at carry0
  obtain ⟨read, shr⟩ := split_code sh
  change CodeAt guestIm (0x53f8 + 60) _ at shr
  obtain ⟨yes, no⟩ := split_code shr
  change CodeAt guestIm (0x53f8 + 60 + 12) _ at no
  rw [BitVec.add_assoc] at no
  have hstub (k : Fin 3) : CodeAt guestIm (foldStubPC k) (foldStubCode k) := by
    fin_cases k
    · simpa [foldStubsVm, foldStubPC, foldStubCode] using CodeAt.sub stubs 0 3 (by decide)
    · simpa [foldStubsVm, foldStubPC, foldStubCode] using CodeAt.sub stubs 3 3 (by decide)
    · simpa [foldStubsVm, foldStubPC, foldStubCode] using CodeAt.sub stubs 6 3 (by decide)
  refine ⟨fun k => ?_, carry0⟩
  have hck : CodeAt guestIm (Row.start k) (rowCodeVm k) := by fin_cases k; exacts [c0, c1, c2]
  obtain ⟨ca, r⟩ := split_code hck
  rw [Fold91.next, Carry.length] at r; change CodeAt guestIm (Row.start k + 112) _ at r
  obtain ⟨ar, r⟩ := split_code r
  change CodeAt guestIm (Row.start k + 112 + 40) _ at r; rw [BitVec.add_assoc] at r
  obtain ⟨go, r⟩ := split_code r
  change CodeAt guestIm (Row.start k + 152 + 4) _ at r; rw [BitVec.add_assoc] at r
  obtain ⟨stg, r⟩ := split_code r
  rw [Fold91.next, stageVm_len] at r; change CodeAt guestIm (Row.entry k + 324) _ at r
  obtain ⟨ht, ms⟩ := split_code r
  change CodeAt guestIm (Row.entry k + 324 + 4) _ at ms; rw [BitVec.add_assoc] at ms
  obtain ⟨drv, sto⟩ := split_code stg
  rw [Fold91.next, driverVm_len] at sto
  refine ⟨ca, ar, go, drv, sto, hpadNop, bridge, read, yes, no, helpers, hstub k, ht, ms, ?_, hlow, hfail, hwin⟩
  refine ⟨![0x16a8, 0x143c, 0x11d0] k, hexit k, ?_, by fin_cases k <;> rfl⟩
  rw [hexit_eq]; fin_cases k <;> rfl
theorem row_prepare_safe {guestIm hostIm : Image} {p : Parts} {retPC : Word} {l : Fin 3}
    {s : MachineState} {gd : PairedVerify.Item} {n : Nat} {q : VT × VT}
    (fit : p.Fits) (hc : RowVmLinked guestIm hostIm p retPC l)
    (hp : s.pc = Row.start l) (hn : n < 26)
    (key : (Row.parent l).val ≠ 3 → s.getReg .x20 = w (recordAt (l.val + 1) n))
    (pair : PairAt s (w (Carry.base (Row.parent l) n)) (htShape (l.val + 1)) q) (dg : Mid.DigMem s gd) :
    ∃ t, SafeSteps guestIm s 39 54 t ∧ t.pc = Starts.pc (layer l) ∧
      t.getReg .x3 = w (dataBase p.runtime) ∧ t.getReg .x18 = w (htTree l gd.pos.nat) ∧
      t.getMem 0x1a040 = Row.entry l + 188 ∧
      t.getMem 0x1a038 = w (auth0Strip (l.val + 1) (sibling gd.pos (l.val + 1) q)).2 ∧
      t.getMem (Carry.slot (Row.parent l)) = s.getReg .x20 ∧ MemEqOutside (Row.frame l) s t := by
  obtain ⟨b, sb, pb, carry, slot, mb⟩ := carry_run_safe hc.carry hp hn key pair dg
  have hpos := (mb _ (by decide) (by fin_cases l <;> decide)).trans dg.pos
  change b.getMem 0x10e0 = _ at hpos
  have htr : b.getMem 0x10e0 >>> (htBitOffset l + htHeight l) = w (htTree l gd.pos.nat) := by
    rw [hpos, w, bv_shr_ofNat_eq _ _ (Short.pos_lt gd.pos)]; rfl
  have hpre : ∃ t, SafeSteps guestIm b 10 10 t ∧ t.pc = Row.start l + 152 ∧
      t.getReg .x3 = w 0xfd7940 ∧ t.getReg .x18 = w (htTree l gd.pos.nat) ∧
      t.getMem 0x1a040 = Row.entry l + 188 ∧ ∀ a, a ≠ 0x1a040 → t.getMem a = b.getMem a := by
    fin_cases l
    · exact ⟨_, symRun_safe_reloc Row.setup0 rfl hc.args b pb (by simp only [obligsSafe, Row.setup0.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval]; try decide),
        rfl, rfl, htr, rfl, fun a h => by simp [SymState.toState_getMem, Row.setup0.res, memEval, Addr.eval, E.eval, show a ≠ 0x1a040#64 from h]⟩
    · exact ⟨_, symRun_safe_reloc Row.setup1 rfl hc.args b pb (by simp only [obligsSafe, Row.setup1.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval]; try decide),
        rfl, rfl, htr, rfl, fun a h => by simp [SymState.toState_getMem, Row.setup1.res, memEval, Addr.eval, E.eval, show a ≠ 0x1a040#64 from h]⟩
    · exact ⟨_, symRun_safe_reloc Row.setup2 rfl hc.args b pb (by simp only [obligsSafe, Row.setup2.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval]; try decide),
        rfl, rfl, htr, rfl, fun a h => by simp [SymState.toState_getMem, Row.setup2.res, memEval, Addr.eval, E.eval, show a ≠ 0x1a040#64 from h]⟩
  obtain ⟨v, sv, pv, gp, tr, tag, mv⟩ := hpre
  have hj := safe_jump hc.launch (![0x1fe8dc, 0x1feb48, 0x1fedb4] l) (by fin_cases l <;> rfl) pv
  rw [p.base_addr fit]
  refine ⟨_, (sb.trans sv).trans hj, by fin_cases l <;> rfl, gp, tr, tag,
    (mv _ (by decide)).trans carry, (mv _ (by fin_cases l <;> decide)).trans slot, ?_⟩
  intro a ha
  simp [Row.frame] at ha
  refine (mv a ?_).trans (mb a ?_ ?_)
  all_goals rintro rfl
  · change (106560 < _ ∨ _ ≤ 106560) ∧ _ at ha; omega
  · change (106552 < _ ∨ _ ≤ 106552) ∧ _ at ha; omega
  · have eq : (Carry.slot (Row.parent l)).toNat = 0x1a048 + 8 * (l.val + 1) := by fin_cases l <;> rfl
    rw [eq] at ha; omega
def signTreeStepsVm (stSteps : Fin 3 → Nat) (l : Fin 3) : Nat :=
  stSteps l + 30 * 168 + (30 * 2 + htN l * turnStepsVm) + 30 * 18 +
  (Sr.UO.Retry.Lower.price (layer l) + 1 + 90) + 30 * 1 + (30 * 14 + 23) + 30 * 41106
def signTreeExtraCyc (stCyc : Fin 3 → Nat) (l : Fin 3) : Nat :=
  stCyc l + 5100 + (60 + htN l * unitCyclesVm l + 5 * SFit.activeCount l) +
  Sr.UO.Retry.Lower.price (layer l) + 1240000
theorem row_signTree_vm {hostIm guestIm : Image} {retPC enterPC : Word}
    (E : VmEngine hostIm guestIm retPC enterPC)
    (hret_even : retPC &&& ~~~1#64 = retPC)
    {p : Parts} {l : Fin 3} {gd : PairedVerify.Item} {sk : SecretKey} {msg : Message}
    {top : Scheme.Top} {x : BitVec 256} {fuel i j : Nat} {cache : PrefixCache}
    {s : MachineState} {stSteps stCyc : Fin 3 → Nat}
    (hstarts : StartsLowerVm E p stSteps stCyc)
    (fit : p.Fits) (hc : RowVmLinked guestIm hostIm p retPC l) (cap : j ≤ REJ_CAP)
    (hp : s.pc = Starts.pc (layer l)) (base : s.getReg .x3 = w (dataBase p.runtime))
    (tr : s.getReg .x18 = w (htTree l gd.pos.nat)) (tag : s.getMem 0x1a040 = Row.entry l + 188)
    (sv : Resume.Saved p s sk msg top x fuel i j gd.pos) (dg : Mid.DigMem s gd)
    (a : Store.Ready s j l cache) (up : Node)
    (carry : s.getMem 0x1a038 = w (auth0Strip (l.val + 1) up).2) :
    VmRun E s (pairedTreeS (againU fullUP) (skSeedOf sk) gd.pos l up cache)
      (signTreeStepsVm stSteps l)
      (fun t y c =>
        c.cycles ≤ signTreeExtraCyc stCyc l ∧
        MemEqOutside (Store.effects l cache) s t ∧
        Resume.Saved p t sk msg top x fuel i j gd.pos ∧
        Mid.DigMem t gd ∧
        Store.result (Row.entry l) l gd j cache t y) := by
  have tree_lt : htTree l gd.pos.nat < 2 ^ 64 :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (Short.pos_lt gd.pos)
  obtain ⟨d, hexit_code, hdec_exit, hdst_exit⟩ := hc.lowerExit
  obtain ⟨hboth, hsearch⟩ := split_code hc.driver
  rw [Fold91.next, bothVm_len] at hsearch
  obtain ⟨hbody, hboth_r⟩ := split_code hboth
  rw [Fold91.next, bodyVm_length] at hboth_r
  obtain ⟨hhit_br, hfresh_code⟩ := split_code hboth_r
  change CodeAt guestIm (Row.entry l + 76 + 4) (freshCodeVm l) at hfresh_code
  rw [BitVec.add_assoc] at hfresh_code
  obtain ⟨hcheck, hbody_r⟩ := split_code hbody
  change CodeAt guestIm (Row.entry l + 60) _ at hbody_r
  obtain ⟨hgo_hit, hbody_r2⟩ := split_code hbody_r
  obtain ⟨hgo_miss, hact⟩ := split_code hbody_r2
  change CodeAt guestIm (Row.entry l + 60 + 4) [0x0100006f#32] at hgo_miss
  change CodeAt guestIm (Row.entry l + 60 + 4 + 4) (activeVm l) at hact
  rw [BitVec.add_assoc] at hgo_miss
  rw [BitVec.add_assoc, BitVec.add_assoc] at hact
  have hl := Winner.leaf_lt gd.pos l
  have hhitPC : Row.entry l + 68 = Winner.callPC l false := by fin_cases l <;> rfl
  have hfreshPC : Row.entry l + 80 + 8 = Winner.callPC l true := by fin_cases l <;> rfl
  have hal : Store.Aligned (Row.entry l) := by fin_cases l <;> exact ⟨by decide, by decide⟩
  have hlower := hstarts (tree := ⟨htTree l gd.pos.nat, tree_lt⟩) sv.inp hp base tr
  cases hit : cache.wins.lookup (l.val, htTree l gd.pos.nat) with
  | some win =>
    simp only [pairedTreeS, hit]
    have hcont : ∀ (t : MachineState) (cs : List Nat) (c1 : ExecCost),
        (t.pc = Starts.pc (layer l) 128 ∧ t.getReg .x2 = s.getReg .x2 ∧
          MemEqOutside Starts.frame s t ∧ p.Inputs t sk msg ∧
          Matrix (layer l) cs t ∧ c1.cycles ≤ stCyc l ∧
          c1.blocks = TreeField.prfCalls (layer l) ∧ c1.calls = TreeField.prfCalls (layer l)) →
        c1.steps ≤ stSteps l →
        VmRun E t (PairedVerify.NewRow.htLeafM l (htTree l gd.pos.nat) (gd.pos.leafAt l) cs true >>=
          fun x => pure (some (win, x.2, cache)))
          (30 * 168 + (30 * 45 + ((savedCost l (gd.pos.leafAt l)).steps + 1 + 90)) + 30 * 1)
          (fun u y c2 =>
            c1.cycles + c2.cycles ≤ signTreeExtraCyc stCyc l ∧
            MemEqOutside (Store.effects l cache) s u ∧
            Resume.Saved p u sk msg top x fuel i j gd.pos ∧
            Mid.DigMem u gd ∧
            Store.result (Row.entry l) l gd j cache u y) := by
      rintro t cs c1 ⟨pos, stack, fr, inputs, mat, hcy1, _, _⟩ _
      have hj1 := safe_jump hexit_code d hdec_exit pos
      rw [hdst_exit] at hj1
      have dig := Winner.digest_keep dg (t := t) (fun q lo hi => fr q (by simp [Starts.frame]; omega))
      obtain ⟨v, kv, cv, hkv, hcv, tv, sp, m, key, leaf, res⟩ :=
        winner_lookup_safe hcheck (s := t.setPC (Row.entry l)) rfl
          (Winner.digest_keep dig (fun _ _ _ => rfl))
          (same_bans (fun _ => rfl) (a.1.prefixAt.keep (Winner.protect fr)))
      rw [hit, Winner.Result] at res
      obtain ⟨pv, idx, hidx, x20_v, winAt⟩ := res
      have hj2 := safe_jump hgo_hit 8 rfl pv
      let u := v.setPC (Row.entry l + 60 + signExtend21 8)
      have same (q) : u.getMem q = t.getMem q := m q
      have start : Winner.Input l (gd.pos.leafAt l) cs u := fun r hr => by simp only [NodeAt, same]; exact mat _ hl r hr
      have ro := table_keep_high (Fold91.loaded (p.data_at fit inputs.1).2.1 (layer l)) (t := u) (fun q _ => same q)
      have hact_run := active_run_vm E hret_even hc.sharedInit hhitPC hc.hostLower.folds hact
        (s := u) (BitVec.add_assoc (Row.entry l) 60 8) key leaf hl start ro
      have hpre := (hj1.trans tv).trans hj2
      have hmid := VmRun.steps_then hpre (VmRun.map (fun x => some (win, x.2, cache)) hact_run)
      rw [map_eq_bind_pure_comp] at hmid
      refine VmRun.conseq (VmRun.then_steps_var (M := 1) hmid ?_) (by omega) (fun _ _ _ z _ => z)
      rintro b _ c2 ⟨c0, c_act, _, hc0c, _, _, ⟨leafRes, ⟨hlast, hsp_b, hx20_b, hmem_b, hrec, _, _, hcy_act, _, _⟩, rfl⟩, _, rfl⟩ _
      have hlast' : b.pc = Row.entry l + 76 := hlast.trans (BitVec.add_assoc (Row.entry l) 68 8)
      have hj3 := safe_jump hhit_br 248 rfl hlast'
      refine ⟨1, 1, b.setPC (Row.entry l + 76 + signExtend21 248), le_rfl, hj3, fun c3 _ hc3c _ _ => ?_⟩
      have old : MemEqOutside Starts.frame s u := fun q hq => (same q).trans (fr q hq)
      have hkeep : MemEqOutside (SFit.treeFrame l true) s (b.setPC (Row.entry l + 76 + signExtend21 248)) :=
        Winner.frame_keep hl old hmem_b
      have hne : l.val ≠ 3 := by omega
      have hslab := FreshRows.slab_room l
      have hpref := a.1.prefixAt.keep (t := b.setPC _) (fun d hd => hkeep _ (by
        rw [bv_ofNat_toNat_of_lt (by omega)]; simp [SFit.treeFrame, hne]; omega))
      have found : WinAt u l idx (htTree l gd.pos.nat) win :=
        ⟨winAt.bound, (same _).trans winAt.key,
         Release.pair (a := heap l idx) (b := heap l idx) (s := t.setPC (Row.entry l)) (by omega) (fun _ _ => same _) winAt.pair,
         winAt.size, fun r hr => ⟨(winAt.digit r hr).1, (same _).trans (winAt.digit r hr).2⟩⟩
      have hsc_le : (savedCost l (gd.pos.leafAt l)).cycles ≤ htN l * unitCyclesVm l + 5 * SFit.activeCount l := by
        rw [savedCost, Trace.active_charge _ l.isLt, unitCyclesVm, FreshRows.plainCost, Trace.Compact.plainPrice, leaf_charge]
        fin_cases l <;> decide
      refine ⟨?_, ?_, sv.keep fit (fun d hd => hkeep d (by simp [SFit.treeFrame, hne]; omega)),
        Winner.digest_keep dg (fun d lo hi => hkeep d (by simp [SFit.treeFrame, hne]; omega)),
        BitVec.add_assoc (Row.entry l) 76 248, ⟨hpref, a.1.one, a.1.zero⟩, fun k hk => a.2 k (by omega),
        ⟨idx, hidx, hx20_b.trans x20_v, Winner.win_keep hl hidx hmem_b found⟩,
        FreshRows.recorded_keep (s := b) (fun _ _ _ => rfl) hrec⟩
      · unfold signTreeExtraCyc; simp only [ExecCost.add]; omega
      · intro d hd; apply hkeep
        simp only [Store.effects, FreshRows.workFrame, List.forall_mem_append] at hd
        have inc : SFit.treeFrame l true = SFit.treeFrame l false ++ [(0x3c000, 0x3c210)] := by simp [SFit.treeFrame]
        rw [inc, List.forall_mem_append]; exact ⟨hd.1.1.1, hd.1.2⟩
    have hbd : stSteps l + (30 * 168 + (30 * 45 + ((savedCost l (gd.pos.leafAt l)).steps + 1 + 90)) + 30 * 1) ≤
        signTreeStepsVm stSteps l := by
      have hst : (savedCost l (gd.pos.leafAt l)).steps + 1 ≤ 32000 := by
        rw [savedCost, Trace.active_charge _ l.isLt]; fin_cases l <;> decide
      unfold signTreeStepsVm turnStepsVm
      have hht : 1 ≤ htN l := by fin_cases l <;> decide
      have := Nat.mul_le_mul_right (30 * 53 + 32000 + 90) hht
      omega
    refine (VmRun.bind hlower hcont).conseq hbd ?_
    rintro u y c ⟨_, _, c1, c2, _, _, ⟨hcy, hfr, hsv, hdg, hout⟩, _, rfl⟩ _
    exact ⟨hcy, hfr, hsv, hdg, hout⟩
  | none =>
    rw [Store.miss_eq (l := l) _ _ hit, FreshRows.tree_again]
    have hlt_cr : (auth0Strip (l.val + 1) up).2 < htCarryT (l.val + 1) :=
      Nat.mod_lt _ (by fin_cases l <;> decide)
    have htree_vm : VmRun E s (pairedTreeU fullUP (skSeedOf sk) l (htTree l gd.pos.nat)
        (gd.pos.leafAt l) (htTree (l.val + 1) gd.pos.nat) (gd.pos.leafAt (l.val + 1)) (auth0Strip (l.val + 1) up).2)
        (stSteps l + 30 * 168 + (30 * 2 + htN l * turnStepsVm) + 30 * 18 + (Sr.UO.Retry.Lower.price (layer l) + 1 + 90))
        (fun u y c =>
          u.pc = 0x53f4 ∧ u.getReg .x2 = w 0xf9ff70 ∧
          MemEqOutside (FreshRows.workFrame l) s u ∧
          Mid.DigMem u gd ∧
          Trace.Recorded (layer l) (gd.pos.leafAt l) y.active u ∧
          Sr.UO.OfferFix (FreshRows.parentAt l gd.pos (auth0Strip (l.val + 1) up).2) u ∧
          c.cycles ≤ stCyc l + 5100 + (60 + htN l * unitCyclesVm l + 5 * SFit.activeCount l) +
            Sr.UO.Retry.Lower.price (layer l) + 600 ∧
          match y.top with
          | none => u.getReg .x10 = 0
          | some (pair, ans) =>
              u.getReg .x10 = 1 ∧ Machine.PairAt u 0x60000 (htShape l) pair ∧
              WDigs u ((decodeHWotsTarget (l.val + 1) (auth0Strip (l.val + 1) up).2 ans).getD []) (htL (l.val + 1))) := by
      unfold pairedTreeU PairedVerify.NewRow.htLeavesM
      rw [bind_assoc]
      let Qtree (cy : Nat) (u : MachineState) (y : TreeU) (c : ExecCost) : Prop :=
        u.pc = 0x53f4 ∧ u.getReg .x2 = w 0xf9ff70 ∧
        MemEqOutside (FreshRows.workFrame l) s u ∧
        Mid.DigMem u gd ∧
        Trace.Recorded (layer l) (gd.pos.leafAt l) y.active u ∧
        Sr.UO.OfferFix (FreshRows.parentAt l gd.pos (auth0Strip (l.val + 1) up).2) u ∧
        c.cycles ≤ cy ∧
        match y.top with
        | none => u.getReg .x10 = 0
        | some (pair, ans) =>
            u.getReg .x10 = 1 ∧ Machine.PairAt u 0x60000 (htShape l) pair ∧
            WDigs u ((decodeHWotsTarget (l.val + 1) (auth0Strip (l.val + 1) up).2 ans).getD []) (htL (l.val + 1))
      refine VmRun.conseq (VmRun.bind (m₂ := 30 * 168 + (30 * 2 + htN l * turnStepsVm) + 30 * 18 + (Sr.UO.Retry.Lower.price (layer l) + 1 + 90))
        (P₂ := fun _ _ _ => Qtree (5100 + (60 + htN l * unitCyclesVm l + 5 * SFit.activeCount l) + Sr.UO.Retry.Lower.price (layer l) + 600)) hlower ?_) (by omega) ?_
      · rintro t cs c1 ⟨pos, stack, fr, inputs, mat, hcy1, _, _⟩ _
        have hj1 := safe_jump hexit_code d hdec_exit pos
        rw [hdst_exit] at hj1
        have dig := Winner.digest_keep dg (t := t) (fun q lo hi => fr q (by simp [Starts.frame]; omega))
        obtain ⟨v, kv, cv, hkv, hcv, tv, sp, m, key, leaf, res⟩ :=
          winner_lookup_safe hcheck (s := t.setPC (Row.entry l)) rfl
            (Winner.digest_keep dig (fun _ _ _ => rfl))
            (same_bans (fun _ => rfl) (a.1.prefixAt.keep (Winner.protect fr)))
        rw [hit, Winner.Result] at res
        have hj2 := safe_jump hgo_miss 16 rfl res
        let u := v.setPC (Row.entry l + 64 + signExtend21 16)
        have hpc_u : u.pc = Row.entry l + 80 := BitVec.add_assoc (Row.entry l) 64 16
        have same (q) : u.getMem q = t.getMem q := m q
        have ro := table_keep_high (Fold91.loaded (p.data_at fit inputs.1).2.1 (layer l)) (t := u) (fun q _ => same q)
        have mat_u : Matrix (layer l) cs u := fun i hi r hr => by simp only [NodeAt, same]; exact mat i hi r hr
        have hrows := fresh_run_vm E hret_even hc.hostLower.folds hc.sharedInit hc.stub hfreshPC
          hfresh_code hpc_u hl key leaf mat_u ro
        have hpre := (hj1.trans tv).trans hj2
        have hrows_all := VmRun.steps_then hpre hrows
        rw [bind_assoc]
        refine VmRun.conseq (VmRun.bind (m₂ := 30 * 18 + (Sr.UO.Retry.Lower.price (layer l) + 1 + 90))
          (P₂ := fun _ _ _ => Qtree (Sr.UO.Retry.Lower.price (layer l) + 600)) hrows_all ?_) (by omega) ?_
        · rintro w1 ys c2 ⟨c2a, c2b, _, hc2ac, _, _, ⟨hpos_w, hsp_w, hwr_w, hends, hrec_w, hcy_w, _, _⟩, _, rfl⟩ _
          rw [pure_bind]
          have hpos_s : w1.pc = Row.entry l + 120 := hpos_w.trans (BitVec.add_assoc (Row.entry l) 80 40)
          have hne : l.val ≠ 3 := by omega
          have hslab := FreshRows.slab_room l
          have hfr_w : MemEqOutside (SFit.treeFrame l false) s w1 :=
            FreshRows.frame (fun q hq => (same q).trans (fr q hq)) hwr_w
          have hdig_w := Winner.digest_keep dg (t := w1) (fun q lo hi => hfr_w q (by simp [SFit.treeFrame, hne]; omega))
          have hcar_w : w1.getMem 0x1a038 = w (auth0Strip (l.val + 1) up).2 :=
            (hfr_w _ (by simp [SFit.treeFrame, hne]; omega)).trans carry
          have hdata_w : DataAt p.runtime.data (dataBase p.runtime) w1 :=
            (Release.inputs fit sv.inp (fun q hq => hfr_w q (by simp [SFit.treeFrame, hne]; omega))).1
          obtain ⟨hargs_c, hj_srch⟩ := split_code hsearch
          change CodeAt guestIm (Row.entry l + 120 + 64) [searchJumpVm l] at hj_srch
          rw [BitVec.add_assoc] at hj_srch
          obtain ⟨w2, hs_args, hp_w2, _, hm_w2, hpar_w2⟩ := fresh_args_safe hargs_c hpos_s hdig_w hcar_w
          have hdec_s : decodeInstruction (searchJumpVm l) =
              some (.base (.JAL .x0 (![1120#21, 1608#21, 2096#21] l))) := by fin_cases l <;> rfl
          have hdst_s : Row.entry l + (120 + 64) + signExtend21 (![1120#21, 1608#21, 2096#21] l) = 0x53ec#64 := by
            fin_cases l <;> rfl
          have hj_br := safe_jump hj_srch _ hdec_s (hp_w2.trans (BitVec.add_assoc (Row.entry l) 120 64))
          rw [hdst_s] at hj_br
          have hnop := symRun_safe_reloc nop1Block rfl hc.padNop (w2.setPC 0x53ec#64) rfl trivial
          have hnop_s : nop1Block.res.steps = 1 := rfl
          let w3 := nop1Block.res.st.toState (w2.setPC 0x53ec#64) (nop1Block.res.pc.eval (w2.setPC 0x53ec#64) + (0x53ec#64 - 0x1000#64))
          have hw3_pc : w3.pc = 0x53f0#64 := rfl
          have hw3_reg : ∀ r, w3.getReg r = w2.getReg r := fun r => by cases r <;> rfl
          have hm_w3 (q) : w3.getMem q = w1.getMem q := hm_w2 q
          have hends3 : Sr.Packed.StagedEnds (Sr.Packed.Setup.plan (layer l) (htTree l gd.pos.nat)) w3 (ys.map Prod.fst) :=
            ⟨hends.size, fun i hi j hj => by simp only [NodeAt, hm_w3]; exact hends.mem i hi j hj⟩
          have hdata3 : DataAt p.runtime.data (dataBase p.runtime) w3 := fun k hk => (hm_w3 _).trans (hdata_w k hk)
          have hcn_s : CallNativeAt guestIm w3.pc 0x3010#64 :=
            ⟨hw3_pc ▸ (by simpa [searchBridgeVm] using CodeAt.sub hc.bridge 0 1 (by decide)), by decide, by decide, by decide⟩
          have hbr_s := lower_search_bridge fit hc.hostLower hc.hostFail hc.hostWin hlt_cr w3
            ⟨(hw3_reg _).trans hpar_w2.book, (hw3_reg _).trans hpar_w2.stack, (hw3_reg _).trans hpar_w2.word,
             (hw3_reg _).trans hpar_w2.packet, (hw3_reg _).trans hpar_w2.parent, (hw3_reg _).trans hpar_w2.value,
             (hw3_reg _).trans hpar_w2.metadata⟩
            hdata3 hends3
          have hcall_s := VmRun.steps_then ((hs_args.trans hj_br).trans hnop) (VmRun.of_native (E := E) hcn_s hbr_s)
          have hcall_m := VmRun.map (fun top => ({ active := ys.flatMap Prod.snd, top := top } : TreeU)) hcall_s
          rw [map_eq_bind_pure_comp] at hcall_m
          refine VmRun.conseq hcall_m (by rw [hnop_s]) ?_
          rintro u _ c3 ⟨top, ⟨c3a, c3b, _, hc3ac, _, _, ⟨cn, ⟨hpc_u', hfix, hsm, hsp_u, _, _, hcy_s, hout⟩, _, hc3bc, _, _⟩, _, rfl⟩, rfl⟩ _
          refine ⟨hpc_u'.trans (by rw [hw3_pc]; decide), hsp_u, ?_, FreshRows.digest_search hsm (Winner.digest_keep hdig_w (fun q _ _ => hm_w3 q)),
            FreshRows.recorded_keep (fun q lo hi => (hsm q (by simp [FreshRows.searchFrame]; omega)).trans (hm_w3 q)) hrec_w,
            hfix, ?_, hout⟩
          · intro q hq
            simp only [FreshRows.workFrame, List.forall_mem_append] at hq
            exact (hsm q hq.2).trans ((hm_w3 q).trans (hfr_w q hq.1))
          · simp only [ExecCost.add, hnop_s] at hc3ac ⊢; omega
        · rintro u y c ⟨_, _, c2, c3, ⟨c2a, c2b, _, hc2ac, _, _, ⟨_, _, _, _, _, hcy_w, _, _⟩, _, rfl⟩, _, ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, _, rfl⟩ _
          exact ⟨h1, h2, h3, h4, h5, h6, by simp only [ExecCost.add]; omega, h8⟩
      · rintro u y c ⟨_, _, c1, c2, ⟨_, _, _, _, _, hcy1, _, _⟩, _, ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, _, rfl⟩ _
        exact ⟨h1, h2, h3, h4, h5, h6, by simp only [ExecCost.add]; omega, h8⟩
    have htree_inv := VmRun.inv htree_vm (Store.treeU_inv (skSeedOf sk) l (htTree l gd.pos.nat)
      (gd.pos.leafAt l) (htTree (l.val + 1) gd.pos.nat) (gd.pos.leafAt (l.val + 1)) (auth0Strip (l.val + 1) up).2)
    have hbr_code : CodeAt guestIm 0x53f4 [0x04050663#32] := by
      simpa [searchBridgeVm] using CodeAt.sub hc.bridge 1 1 (by decide)
    have hfull := VmRun.bind htree_inv (ideal₂ := FreshRows.askTop (htTree (l.val + 1) gd.pos.nat) (gd.pos.leafAt (l.val + 1)) l) (m₂ := 30 * 1 + (30 * 14 + 23) + 30 * 41106)
      (P₂ := fun _ _ c1 u z c2 =>
        c1.cycles + c2.cycles ≤ signTreeExtraCyc stCyc l ∧
        MemEqOutside (Store.effects l cache) s u ∧
        Resume.Saved p u sk msg top x fuel i j gd.pos ∧
        Mid.DigMem u gd ∧
        Store.result (Row.entry l) l gd j cache u (Store.choose gd.pos l (auth0Strip (l.val + 1) up).2 cache z))
      (fun u y c1 ⟨⟨hpc_u, hsp_u, hfr_u, hdg_u, hrec_u, hfix_u, hcy_u, hout_u⟩, hok_y⟩ _ => by
        have hstep_br := symRun_safe_reloc bridgeBranchBlock rfl hbr_code u hpc_u trivial
        have hbb : bridgeBranchBlock.res.steps = 1 ∧ bridgeBranchBlock.res.cycles = 1 := ⟨rfl, rfl⟩
        let v := bridgeBranchBlock.res.st.toState u (bridgeBranchBlock.res.pc.eval u + (0x53f4#64 - 0x1000#64))
        have hv_mem (q) : v.getMem q = u.getMem q := rfl
        have hv_reg (r) : v.getReg r = u.getReg r := by cases r <;> rfl
        obtain ⟨hck_u, hr_u⟩ := Store.work_keep (gd := gd) fit hfr_u sv a
        have htag_u := (Store.tag_keep hfr_u).trans tag
        unfold FreshRows.askTop
        cases heq : y.top with
        | none =>
          rw [heq] at hout_u
          have hv_pc : v.pc = 0x53f8 + 72 := by
            simp only [v, SymState.toState_pc, bridgeBranchBlock.res, ShrincsGolfCandidate.M167_2832.Machine.Rv.E.eval, CmpOp.eval, beq_iff_eq, hout_u]
            decide
          obtain ⟨t, hrt, hpt, hmt⟩ := store_route_safe (pc := Row.entry l) true hc.no hv_pc ((hv_mem _).trans htag_u) hal
          have htot := hstep_br.trans hrt
          refine (VmRun.of_steps_val y htot).conseq (by omega) ?_
          rintro t_out _ c2 ⟨rfl, rfl, _, hc2c, _, _⟩ _
          have hsame (q) : t_out.getMem q = u.getMem q := (hmt q).trans (hv_mem q)
          refine ⟨by unfold signTreeExtraCyc; omega, ?_,
            hck_u.keep fit (fun q _ => hsame q), Winner.digest_keep hdg_u (fun q _ _ => hsame q), ?_⟩
          · intro d hd
            simp only [Store.effects, List.forall_mem_append] at hd
            exact (hsame d).trans (hfr_u d hd.1.1)
          · unfold Store.choose; rw [heq]
            exact ⟨hpt, hr_u.1.prefixAt.keep (fun _ _ => hsame _), hr_u.1.one, hr_u.1.zero⟩
        | some pr =>
          rcases pr with ⟨pair, ans⟩
          rw [heq] at hout_u
          obtain ⟨hx10, hpair, hdigs⟩ := hout_u
          have hv_pc : v.pc = 0x53f8 := by
            simp only [v, SymState.toState_pc, bridgeBranchBlock.res, ShrincsGolfCandidate.M167_2832.Machine.Rv.E.eval, CmpOp.eval, beq_iff_eq, hx10]
            decide
          have hpair_v : Machine.PairAt v 0x60000 (htShape l) pair :=
            Release.pair (s := u) (a := 0x60000) (b := 0x60000) (by omega) (fun _ _ => hv_mem _) hpair
          have hok_up : Sr.UO.UpOK (FreshRows.parentAt l gd.pos (auth0Strip (l.val + 1) up).2) :=
            Sr.UO.Retry.Lower.parent_ok l.isLt (FreshRows.parent_lt l gd.pos) hlt_cr
          have hrr := reread_vm E hc.read hv_pc hpair_v hok_up (hfix_u.placed (fun _ _ => hv_mem _))
          have hpre_rr := VmRun.steps_then hstep_br (VmRun.map (fun _ => y) hrr)
          rw [map_eq_bind_pure_comp] at hpre_rr
          refine VmRun.conseq (VmRun.then_steps_var (M := 41106) hpre_rr ?_) (by omega) (fun _ _ _ z _ => z)
          rintro w _ c2 ⟨c2a, c2b, _, hc2ac, _, _, ⟨_, ⟨hp_rr, _, hfr_rr, hc_rr, _, _⟩, rfl⟩, _, rfl⟩ _
          have hsub_rr : MemEqOutside FreshRows.searchFrame u w := fun q hq =>
            (hfr_rr q (by simp [FreshRows.searchFrame, FreshRows.readFrame] at hq ⊢; omega)).trans (hv_mem q)
          have hfr_w : MemEqOutside (FreshRows.workFrame l) s w := fun q hq =>
            (hsub_rr q (List.forall_mem_append.mp hq).2).trans (hfr_u q hq)
          have hdg_w := FreshRows.digest_search hsub_rr hdg_u
          have hrec_w := FreshRows.recorded_keep (fun q lo hi => hsub_rr q (by
            have := FreshRows.slab_room l; simp [FreshRows.searchFrame]; omega)) hrec_u
          obtain ⟨hck_w, hr_w⟩ := Store.work_keep (gd := gd) fit hfr_w sv a
          have htag_w := (Store.tag_keep hfr_w).trans tag
          have hpair_w : Machine.PairAt w 0x60000 (htShape l) pair :=
            Release.pair (s := u) (a := 0x60000) (b := 0x60000) (by omega) (fun k hk =>
              have hmax : Release.words l ≤ 8192 := by fin_cases l <;> decide
              (hfr_rr _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [FreshRows.readFrame]; omega)).trans (hv_mem _)) hpair
          have hdigs_w : WDigs w ((decodeHWotsTarget (l.val + 1) (auth0Strip (l.val + 1) up).2 ans).getD []) (htL (l.val + 1)) := by
            intro k hk
            have hmax : htL (l.val + 1) ≤ 22 := by fin_cases l <;> decide
            exact (hfr_rr _ (by simp [FreshRows.readFrame, S2795.Machine.Img.ADDR_WOTS_DIGS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)).trans
              ((hv_mem _).trans (hdigs k hk))
          let win : Selected := ⟨pair, (decodeHWotsTarget (l.val + 1) (auth0Strip (l.val + 1) up).2 ans).getD []⟩
          let n := (wins l cache.wins).length
          have hn : n < 26 := by have := hr_w.2 _ le_rfl; change j ≤ 25 at cap; omega
          obtain ⟨w1, hrt, hp1, hm1⟩ := store_route_safe (pc := Row.entry l) false hc.yes hp_rr htag_w hal
          have hpair_w1 : Machine.PairAt w1 0x60000 (htShape l) win.pair :=
            Release.pair (a := 0x60000) (b := 0x60000) (by omega) (fun _ _ => hm1 _) hpair_w
          obtain ⟨t, hwr_t, hpt, haddr, hmem_t, hnum, hwin_t⟩ :=
            store_write_safe (win := win) hc.store hp1
              (Winner.digest_keep hdg_w (fun q _ _ => hm1 q)) hn
              ((hm1 _).trans (hr_w.1.prefixAt.win l l.isLt).2.1)
              hpair_w1 (Store.acc_word (by omega) (hok_y pair ans heq)) (fun k hk => (hm1 _).trans (hdigs_w k hk))
          have hbill := (Store.stage_cost l).1
          have hmem_wt : MemEqOutside (Store.frame l n) w t := fun q hq => (hmem_t q hq).trans (hm1 q)
          obtain ⟨next, hlower_b⟩ := Store.commit hr_w cap rfl hmem_wt hnum hwin_t
          obtain ⟨sv', dg', act'⟩ := Store.after_write fit hn hmem_wt hck_w hdg_w hrec_w
          refine ⟨3 + Store.cost l, 3 + (Store.cost l + 3), t, by omega, hrt.trans hwr_t, fun c3 _ hc3c _ _ => ?_⟩
          refine ⟨?_, ?_, sv', dg', ?_⟩
          · unfold signTreeExtraCyc; simp only [ExecCost.add, ORACLE_QUERY_RISCV_CYCLES] at hc_rr ⊢; omega
          · intro d hd
            simp only [Store.effects, List.forall_mem_append] at hd
            exact (hmem_wt d hd.2).trans (hfr_w d hd.1.1)
          · unfold Store.choose; rw [heq]
            exact ⟨hpt.trans (BitVec.add_assoc (Row.entry l) 188 136), next, hlower_b, ⟨n, hn, haddr, hwin_t⟩, act'⟩)
    refine VmRun.conseq (VmRun.map (Store.choose gd.pos l (auth0Strip (l.val + 1) up).2 cache) hfull) (by unfold signTreeStepsVm; omega) ?_
    rintro u _ c ⟨z, ⟨_, _, c1, c2, _, _, ⟨hcy, hfr, hsv, hdg, hout⟩, _, rfl⟩, rfl⟩ _
    exact ⟨hcy, hfr, hsv, hdg, hout⟩
def rowStepsVm (stSteps : Fin 3 → Nat) (l : Fin 3) : Nat :=
  30 * 39 + signTreeStepsVm stSteps l + 30 * 1
def rowChargeVm (stCyc : Fin 3 → Nat) (l : Fin 3) : Nat :=
  signTreeExtraCyc stCyc l + 1200
structure DoneVm (p : Parts) (stCyc : Fin 3 → Nat) (l : Fin 3) (gd : PairedVerify.Item) (sk : SecretKey)
    (msg : Message) (top : Scheme.Top) (x : BitVec 256) (fuel i j : Nat) (cache : PrefixCache)
    (s t : MachineState) (y : Store.Answer) (c : ExecCost) : Prop where
  cycles : c.cycles ≤ rowChargeVm stCyc l
  mem : MemEqOutside (Row.frame l ++ Store.effects l cache) s t
  checkpoint : Resume.Saved p t sk msg top x fuel i j gd.pos
  digest : Mid.DigMem t gd
  slot : t.getMem (Carry.slot (Row.parent l)) = s.getReg .x20
  out : Row.result l gd j cache t y
  valid : ∀ win active c, y = some (win, active, c) → Range.Valid active
theorem row_run_vm {hostIm guestIm : Image} {retPC enterPC : Word}
    (E : VmEngine hostIm guestIm retPC enterPC)
    (hret_even : retPC &&& ~~~1#64 = retPC)
    {p : Parts} {l : Fin 3} {gd : PairedVerify.Item} {sk : SecretKey} {msg : Message}
    {top : Scheme.Top} {x : BitVec 256} {fuel i j n : Nat} {cache : PrefixCache}
    {s : MachineState} {q : VT × VT} {stSteps stCyc : Fin 3 → Nat}
    (hstarts : StartsLowerVm E p stSteps stCyc)
    (fit : p.Fits) (hc : RowVmLinked guestIm hostIm p retPC l) (cap : j ≤ REJ_CAP)
    (hp : s.pc = Row.start l) (hn : n < 26)
    (key : (Row.parent l).val ≠ 3 → s.getReg .x20 = w (recordAt (l.val + 1) n))
    (pair : PairAt s (w (Carry.base (Row.parent l) n)) (htShape (l.val + 1)) q)
    (sv : Resume.Saved p s sk msg top x fuel i j gd.pos) (dg : Mid.DigMem s gd)
    (a : Store.Ready s j l cache) :
    VmRun E s (pairedTreeS (againU fullUP) (skSeedOf sk) gd.pos l
      (sibling gd.pos (l.val + 1) q) cache) (rowStepsVm stSteps l)
      (DoneVm p stCyc l gd sk msg top x fuel i j cache s) := by
  obtain ⟨b, sb, pb, gp, tr, tag, carry, slot, mem⟩ := row_prepare_safe fit hc hp hn key pair dg
  have checkpoint := sv.keep (t := b) fit (fun z hz => mem z (by simp [Row.frame]; omega))
  have dg' := Winner.digest_keep (t := b) dg (fun z lo hi => mem z (by simp [Row.frame]; omega))
  have live : Store.Ready b j l cache :=
    ⟨⟨a.1.prefixAt.keep (fun z hz => mem _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [Row.frame]; omega)),
      a.1.one, a.1.zero⟩, a.2⟩
  have hcall := row_signTree_vm E hret_even hstarts fit hc cap pb gp tr tag checkpoint dg' live _ carry
  have hchk := VmRun.inv hcall (Range.selected _ _ _ _ _ _)
  refine (VmRun.then_steps_var (M := 1) (VmRun.steps_then sb hchk) ?_).conseq (by unfold rowStepsVm; omega) (fun _ _ _ z _ => z)
  rintro t y c ⟨c0, c1, _, hc0c, _, _, ⟨⟨hcy1, hfr1, hck1, hdg1, hout1⟩, hval⟩, _, rfl⟩ _
  have hdisp : SafeSteps guestIm t 1 1 (t.setPC (Row.endPC l y)) := by
    cases y with
    | none =>
      have hst := safe_jump hc.missExit (![0x1ff950, 0x1ffb54, 0x1ffd54] l) (by fin_cases l <;> rfl) hout1.1
      have eq : Row.entry l + 328 + signExtend21 (![0x1ff950, 0x1ffb54, 0x1ffd54] l) = Row.endPC l none := by
        fin_cases l <;> rfl
      rwa [eq] at hst
    | some z =>
      obtain ⟨win, act, c'⟩ := z
      have hst := safe_jump hc.hitExit (![1076, 8, 8] l) (by fin_cases l <;> rfl) hout1.1
      have eq : Row.entry l + 324 + signExtend21 (![1076, 8, 8] l) = Row.endPC l (some (win, act, c')) := by
        fin_cases l <;> rfl
      rwa [eq] at hst
  refine ⟨1, 1, t.setPC (Row.endPC l y), le_rfl, hdisp, fun c2 _ hc2c _ _ => ?_⟩
  refine ⟨by unfold rowChargeVm; simp only [ExecCost.add]; omega, ?_,
    hck1.keep fit (fun _ _ => rfl), Winner.digest_keep hdg1 (fun _ _ _ => rfl),
    (Row.slot_keep live cap hfr1).trans slot, Row.finish hout1, hval⟩
  intro z hz
  rw [List.forall_mem_append] at hz
  exact (hfr1 z hz.2).trans (mem z hz.1)
end RowVm
end ShrincsGolfCandidate.S2769.Machine.SignVmAtt
