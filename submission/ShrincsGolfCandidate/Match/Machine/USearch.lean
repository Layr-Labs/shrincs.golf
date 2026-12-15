import ShrincsGolfCandidate.Match.Machine.UFts
import ShrincsGolfCandidate.Match.Machine.SrAll
import ShrincsGolfCandidate.Match.Machine.SrSum
import ShrincsGolfCandidate.Match.Machine.UJoin
import ShrincsGolfCandidate.Match.Machine.SrLazyEnd

/-! # Joint search from the first read to return
A fresh entry may yield a whole queue of candidate pairs. Test twins only
on acceptance and fail on exhaustion. The cost accounts separately for
the remaining entries, rounds, offers, and refused words. -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine ShrincsGolfCandidate.S2769.Machine.Sr.Z ShrincsGolfCandidate.S2769.Machine.Sr.Top
open ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.SgNat
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe

set_option maxRecDepth 8000

/-- The program in the hybrid sign image (native search). -/
local notation "bS" => NAT_PC_ms_search

/-! ### Memory -/

/-- All that the search writes after its entry. -/
abbrev RU (T : Tab) : List (Nat × Nat) :=
  [(0xfd9208, 0xfd9320), (0x1000, 0x1060), (0x1260, 0x1310), (UB, UB + 0xb8), (T.hp + 64, T.hp + 64 * T.tip0), (0x110000, RETRY_END), (T.F - 48, T.F), (T.F + 112, T.F + 144)]

theorem Amt.go {image : Image} {α : Type} {s t : MachineState} {n cyc k1 : Nat} {i : OracleComp HashSpec α} {K : Nat} {Q : MachineState → α → Nat → Prop} (hs : Steps image s n cyc t) (h1 : n ≤ k1) (h2 : cyc ≤ k1)
    (h3 : k1 ≤ K) (h : Amt image t i (K - k1) fun u a _ m => Q u a m) : Amt image s i K fun u a _ m => Q u a m :=
  (Amt.steps hs h1 h2 h).mono (by omega) fun _ _ _ _ _ h => h

/-- SRCH: SR keeps only `AmtSafe.inv`; the plain version (z894a's `Top.Amt.inv`). -/
theorem Top.Amt.inv {image : Image} {s : MachineState} {α : Type} {i : OracleComp HashSpec α} {K : Nat} {Q : MachineState → α → Nat → Nat → Prop} {P : α → Prop} (h : Amt image s i K Q) (hP : PathInv P i) :
    Amt image s i K fun t a k m => Q t a k m ∧ P a :=
  (SimRun.inv h hP).conseq le_rfl fun _ _ _ ⟨⟨k, h0, h1, h2, h3⟩, p⟩ _ => ⟨k, h0, h1, h2, h3, p⟩

variable {T : Tab} {U : Up} {c : Ctx} {β N k : Nat} {tl tr : Tr}

/-- One call of the search. -/
structure GJ (T : Tab) (U : Up) (c : Ctx) (β N k : Nat) (tl tr : Tr) : Prop where
  g : GU T U
  lim : Lim T
  h4 : 4 ≤ T.tip0
  f : Fits T c (.join β N tl tr) 1 k 0
  ask : ∀ v w, c.ask k 0 0 v w = wireHWots U.y U.tree U.lf 0 v w
  fl : T.w 0 3 = 1#64
  tight : ∀ i, i < 2 * T.tip0 → ∀ a, Own T i a → a < RETRY_END

/-- Retry searches leave the difference table and its outputs untouched. -/
abbrev RetryWr (T : Tab) := [(0x1000, 0x1060), (0x110000, RETRY_END), (T.F + 112, T.F + 144)]

theorem retry_tight {l : Nat} (h3 : l ≠ 3) (layout : LayoutOK l T) :
    ∀ i, i < 2 * T.tip0 → ∀ a, Own T i a → a < RETRY_END := by
  intro i hi a ha
  have eh : srEntHi ≤ RETRY_END := by decide
  have endL : bucketEnd l = RETRY_END := if_neg h3
  rcases ha with h | ⟨nd,h | h | h⟩
  · have := layout.state i hi
    rw [if_neg h3] at this
    unfold RETRY_END; omega
  · exact h.2.trans_le ((layout.eb i nd).2.2.2.trans eh)
  · exact h.2.trans_le ((layout.lb i nd).2.2.2.trans_eq endL)
  · exact h.2.trans_le ((layout.ub i nd).2.2.2.trans_eq endL)

theorem inv_retry (J : GJ T U c β N k tl tr) {s t : MachineState} (I : Inv T 1 s t) :
    MemEqOutside (RetryWr T) s t := by
  intro a ha
  have h := ha (0x110000, RETRY_END) (by simp)
  by_cases mid : RETRY_END ≤ a.toNat ∧ a.toNat < srTabHi
  · have m : srTabHi ≤ MEMORY_BYTES := by decide
    have e := I.same a.toNat (by omega) (by
      have f := J.g.ok.F
      have z : 0x1060 ≤ RETRY_END := by decide
      unfold Scr; omega) (by
        rintro ⟨i,_,hi,own⟩
        exact (Nat.not_lt.mpr mid.1) (J.tight i hi _ own))
    simpa using e
  apply I.keep.2
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ha _ (by simp)
  · dsimp only at h ⊢; omega
  · exact ha _ (by simp)

theorem wr_RU {s t : MachineState} (h : MemEqOutside (RetryWr T) s t) : MemEqOutside (RU T) s t := fun a ha => h a fun r hr => ha r (by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto)
theorem mv_RU {s t : MachineState} (h : MemEqOutside [(UB + 144, UB + 152)] s t) : MemEqOutside (RU T) s t := out_sub h (by simp)
theorem pk_RU {s t : MachineState} (h : MemEqOutside (pkW T) s t) : MemEqOutside (RU T) s t := out_sub h (by simp)
theorem u1_RU (h4 : 4 ≤ T.tip0) {s t : MachineState} (h : MemEqOutside (u1R T) s t) : MemEqOutside (RU T) s t := out_sub h (by
  have hE : 0x200000 ≤ RETRY_END := by decide
  have hs : Tab.sa 1 = 0x110020 := rfl
  simp only [u1R, List.forall_mem_cons, List.exists_mem_cons_iff, List.not_mem_nil, false_implies, implies_true, and_true, false_and, exists_false, or_false]; omega)
/-- `UFix` needs only these words. -/
theorem fixK (g : GU T U) {s t : MachineState} (h : ∀ n, (UB ≤ n ∧ n < UB + 112 ∨ 0x10000 ≤ n ∧ n < 0x110000 ∨ 0xfd0000 ≤ n ∧ n < 0xfd9208 ∨ T.F + 144 ≤ n ∧ n < 2 ^ 24) → gm t n = gm s n) (fx : UFix U s) : UFix U t := by
  have h1 := g.nums; have h2 := g.F2; have hy := g.up.y
  refine ⟨(h _ (by omega)).trans fx.hd, (h _ (by omega)).trans fx.tree, (h _ (by omega)).trans fx.z6, (h _ (by omega)).trans fx.z7, (h _ (by omega)).trans fx.cr, (h _ (by omega)).trans fx.m, ?_, ?_, ?_, ?_⟩
  · intro i hi; rw [← fx.mt i hi, ← BitVec.ofNat_add]; exact h _ (by omega)
  · intro r hr x hx
    have h1 : dpA U.y ≤ 0x40000 ∧ 0x10000 ≤ dpA U.y := by unfold dpA; split <;> decide
    have h2 := (numU hy.2).2.2.2.2.2.2.2.2
    rw [← fx.dp r hr x hx]; exact h _ (by omega)
  · intro i u hi hu
    have hlo : (SG_VM_UOPS + BitVec.ofNat 64 (8 * i)).toNat = 0xfd0000 + 8 * i := by
      simp only [SG_VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have heq : SG_VM_UOPS + BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (0xfd0000 + 8 * i) :=
      BitVec.eq_of_toNat_eq (by rw [hlo, bv_ofNat_toNat_of_lt (by omega)])
    have hfu := fx.uops i u hi hu
    rw [heq] at hfu ⊢; exact (h _ (by omega)).trans hfu
  · exact (h 0xfd9200 (by omega)).trans fx.cb0

/-- What the search machine does not write. -/
theorem wr_keep (J : GJ T U c β N k tl tr) {s t : MachineState} (h : MemEqOutside (RetryWr T) s t) (n : Nat) (hn : 0x1060 ≤ n ∧ n < 0x110000 ∨ 0xfd0000 ≤ n ∧ n < 0xfd9208 ∨ T.F ≤ n ∧ n < T.F + 112 ∨ T.F + 144 ≤ n ∧ n < 2 ^ 24) : gm t n = gm s n := by
  have cut : RETRY_END ≤ srTabHi := by decide
  have hF := J.g.ok.F; have hF' := J.g.F
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  exact out_at h (by omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega)
theorem mv_keep {s t : MachineState} (h : MemEqOutside [(UB + 144, UB + 152)] s t) (n : Nat) (hn : n < UB + 144 ∨ UB + 152 ≤ n ∧ n < 2 ^ 24) : gm t n = gm s n := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hB : UB = 0x4900 := rfl
  exact out_at h (by omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; omega)

theorem Mv.env (g : GU T U) {p : Nat} {s t : MachineState} (m : Mv p s t) (E : Env T s) : Env T t := by
  have h1 := g.nums; have h2 := g.hp; have h3 := g.F; have h4 := g.tb
  have hB : UB = 0x4900 := rfl
  refine Env.out E g.ok (fun q hq => m.regs q (by revert q; decide)) m.mem ?_ ?_ <;> simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] <;> omega

theorem Mv.all {p : Nat} {s t : MachineState} (m : Mv p s t) : RegsPreserved allClob s t := m.regs.mono (by decide)

theorem digs_keep {rs : List (Nat × Nat)} {s t : MachineState} {ds : List Nat} {y : Nat} (hy : y < 4) (h : MemEqOutside rs s t) (hd : ∀ r ∈ rs, r.2 ≤ 0x1260 ∨ 0x1310 ≤ r.1) (w : WDigs s ds (htL y)) : WDigs t ds (htL y) := fun i hi => by
  have hL : ∀ y < 4, htL y ≤ 22 := by decide
  have := hL y hy
  refine (h _ fun r hr => ?_).trans (w i hi)
  have e : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1260 + 8 * i := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp; omega
  rw [e]; have := hd r hr; omega

/-! ### The end -/

structure FinU (T : Tab) (U : Up) (tl tr : Tr) (s u : MachineState) (y : Option ((VT × VT) × BitVec 256)) : Prop where
  pc : u.pc = ad bS 346
  sp : u.getReg .x2 = BitVec.ofNat 64 T.F
  regs : RegsPreserved allClob s u
  mem : MemEqOutside (RU T) s u
  res : match y with
    | none => u.getReg .x10 = 0#64
    | some (p, a) => u.getReg .x10 = 1#64 ∧ (Fit tl p.1 ∧ Fit tr p.2) ∧ VTAt u (BitVec.ofNat 64 T.hp) p.1 2 ∧ VTAt u (BitVec.ofNat 64 T.hp) p.2 3 ∧ ∃ ds, decodeHWotsTarget U.y U.cr a = some ds ∧ WDigs u ds (htL U.y)

theorem FinU.of {s t u : MachineState} {y : Option ((VT × VT) × BitVec 256)} (h : FinU T U tl tr t u y) (r : RegsPreserved allClob s t) (m : MemEqOutside (RU T) s t) : FinU T U tl tr s u y :=
  ⟨h.pc, h.sp, r.trans h.regs (fun _ h => h) (fun _ h => h), m.trans h.mem, h.res⟩

theorem sp_keep {s t : MachineState} (h : RegsPreserved allClob s t) : t.getReg .x2 = s.getReg .x2 := h _ (by decide)

/-- `u_fail` to the end. -/
theorem failS {s : MachineState} (hpc : s.pc = ufP) (sp : s.getReg .x2 = BitVec.ofNat 64 T.F) : ∃ u, Steps emuSignImage s 2 2 u ∧ FinU T U tl tr s u none := by
  obtain ⟨t, p, e, q, r, m⟩ := fail_run s hpc
  exact ⟨t, q, p, (r _ (by decide)).trans sp, r.mono (by decide), fun a _ => m a, e⟩

/-- The signer redirects search word 101, join word 1 and twins word 3.
Only these three walks are parameters of the retry loop. -/
structure SignWalk (T : Tab) (c : Ctx) (β N0 k : Nat) (tl tr : Tr) : Prop where
  pick : ∀ {l r : PSt} {x1 x2 : Nat} {s : MachineState} (_P : PSrc T c tl tr (k - 1) l r x1 x2 s) (_E : Env T s)
    (_r9 : s.getReg .x9 = BitVec.ofNat 64 T.tb) (_w1 : gm s (T.hp + 88) = BitVec.ofNat 64 x1) (_w2 : gm s (T.hp + 120) = BitVec.ofNat 64 x2) (_hpc : s.pc = ad bS 83),
    ∃ u n' k', n' ≤ k' ∧ k' + 60 ≤ 128 * T.tip0 ∧ Steps emuSignImage s n' k' u ∧ u.pc = ad bS 346 ∧ u.getReg .x2 = s.getReg .x2 ∧ u.getReg .x10 = 1#64 ∧ RegsPreserved allClob s u ∧ MemEqOutside (pkW T) s u ∧
      VTAt u (BitVec.ofNat 64 T.hp) (l.pick x1) 2 ∧ VTAt u (BitVec.ofNat 64 T.hp) (r.pick x2) 3
  twins : ∀ {st : PSt} (_sm : Small T st), ∀ (N : Nat) {s : MachineState} {i : Nat},
    i + (N + 1) = 2 * T.tip0 → 2 ≤ i → Env T s → LazyAt T s (.join β N0 tl tr) 1 0 st → Lvl T s i → s.pc = ad bS 71 →
    ∃ u n' k', n' ≤ k' ∧ k' ≤ twC T (N + 1) i + 32 * T.tip0 ∧ Steps emuSignImage s n' k' u ∧ Env T u ∧ LazyAt T u (.join β N0 tl tr) 1 0 st ∧ RegsPreserved twCl s u ∧ (MemEqOutside (RetryWr T) s u ∧ Top.KM s u) ∧
      (u.pc = ad bS 82 ∧ (∀ j, i ≤ j → j < 2 * T.tip0 → ∀ es, AtE st 1 j es → (es.map PEnt.v).Nodup) ∨ u.pc = ad bS 116 ∧ ∃ j es, j ≠ 1 ∧ AtE st 1 j es ∧ ¬ (es.map PEnt.v).Nodup)
  fill : ∀ (h : HalfP) (s : MachineState), s.pc = ad bS 48 → Env T s → AtJ T s 1 0 →
    HalfOK T β N0 tl tr 1 0 [] h s →
    Amt emuSignImage s (fillP β (nextP c tl (k - 1) 0) (nextP c tr (k - 1) 1) (tl.cap + tr.cap) h)
      (300 * (most tl + most tr - (have' h.l + have' h.r)) + 8 + max (fz tl) (fz tr))
      fun u y κ m => Inv T 1 s u ∧ HalfOK T β N0 tl tr 1 0 [] y.2 u ∧
        m + have' h.l + have' h.r = have' y.2.l + have' y.2.r ∧
        if y.1 = true then κ ≤ 300 * m + 2 ∧ u.pc = ad bS 56 ∧ y.2.q ≠ [] ∧ AtJ T u 1 0
        else κ ≤ 300 * m + 8 + max (fz tl) (fz tr) ∧ u.pc = ad bS 116 ∧ y.2.q = []

theorem signF2 {image : Image} {b : Word} (hc : SearchAt image b sgSearch) (s : MachineState) (hpc : s.pc = ad b 69) :
    ∃ t, Stp image b 2 71 [.x8, .x27] s t ∧
      t.getReg .x8 = 2#64 ∧
      t.getReg .x27 = 2#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  have hw : (sgSearch.drop 69).take 2 = Top.bS 69 2 := by decide
  have h2 := hc.sub 69 2
  rw [hw] at h2
  refine ⟨_, ⟨symRun_safe_reloc kF2 rfl h2 s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kF2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

/-- The chosen tree, from word 82 with state 1. -/
theorem pickU (walk : SignWalk T c β N k tl tr) (J : GJ T U c β N k tl tr) {l r : PSt} {x1 x2 : Nat} {a : BitVec 256} {ds : List Nat} {s : MachineState} (hpc : s.pc = ad bS 82) (f : Flg T s) (w : ub s 144 = 1#64) (P : PSrc T c tl tr (k - 1) l r x1 x2 s)
    (w1 : gm s (T.hp + 88) = BitVec.ofNat 64 x1) (w2 : gm s (T.hp + 120) = BitVec.ofNat 64 x2) (hd : decodeHWotsTarget U.y U.cr a = some ds) (hw : WDigs s ds (htL U.y)) :
    ∃ u n' k', n' ≤ k' ∧ k' ≤ 128 * T.tip0 ∧ Steps emuSignImage s n' k' u ∧ FinU T U tl tr s u (some ((l.pick x1, r.pick x2), a)) := by
  have h1 := J.g.nums; have h2 := J.g.hp; have h4 := J.h4
  have hB : UB = 0x4900 := rfl
  obtain ⟨t, m, e9⟩ := mvClean J.g.ok f hpc w
  obtain ⟨k0, hk0, q0⟩ := m.run
  have E := m.env J.g f.env
  obtain ⟨u, n', k', b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := walk.pick (PSrc.out J.g.ok P m.mem (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; omega)) E e9 ((mv_keep m.mem _ (by omega)).trans w1) ((mv_keep m.mem _ (by omega)).trans w2) m.pc
  refine ⟨u, _, _, ?_, ?_, q0.trans b3, b4, b5.trans E.sp, m.all.trans b7 (fun _ h => h) (fun _ h => h), (mv_RU m.mem).trans (pk_RU b8), b6, ⟨P.wl.pick P.h1, P.wr.pick P.h2⟩, b9, b10, ds, hd, ?_⟩
  · omega
  · omega
  · exact digs_keep J.g.up.y.2 b8 (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; omega) (digs_keep J.g.up.y.2 m.mem (by simp) hw)

/-! ### The twin check (69 to 82 or 116) -/

theorem chkS (walk : SignWalk T c β N k tl tr) (J : GJ T U c β N k tl tr) {l r : PSt} {st : Nat} {q : List (Nat × Nat)} {s : MachineState} (hpc : s.pc = ad bS 69) (E : Env T s) (e9 : s.getReg .x9 = BitVec.ofNat 64 T.tb)
    (la : LazyAt T s (.join β N tl tr) 1 0 (.join [] l r st q)) (el : Even tl l) (er : Even tr r) :
    ∃ u n' k', n' ≤ k' ∧ k' ≤ 2 + twC T (2 * T.tip0 - 2) 2 + 32 * T.tip0 ∧ Steps emuSignImage s n' k' u ∧ Env T u ∧ LazyAt T u (.join β N tl tr) 1 0 (.join [] l r st q) ∧ RegsPreserved allClob s u ∧ MemEqOutside (RetryWr T) s u ∧ Top.KM s u ∧
      (u.pc = ad bS 82 ∧ (l.twins || r.twins) = false ∨ u.pc = ad bS 116 ∧ (l.twins || r.twins) = true) := by
  have h4 := J.h4
  have f := J.f
  have fl := f.2.2.2.2.2.1
  have fr := f.2.2.2.2.2.2
  obtain ⟨s1, h1, a8, a27, m1⟩ := signF2 srAtU.search s hpc
  have E1 : Env T s1 := Env.out (rs := []) E J.g.ok (fun q hq => h1.regs q (by revert q; decide)) (fun a _ => m1 a) (by simp) (by simp)
  have la1 : LazyAt T s1 (.join β N tl tr) 1 0 (.join [] l r st q) := LazyAt.frameZ J.g.ok f le_rfl (fun _ _ _ _ _ => m1 _) la
  have sm : Small T (.join [] l r st q) := fun j es hj j1 => by
    rcases hj with ⟨rfl, -⟩ | h | h
    · exact absurd rfl j1
    · exact small_of fl (by decide) el h
    · exact small_of fr (by decide) er h
  obtain ⟨u, n', k', b1, b2, b3, E2, la2, g2, ⟨o2, km⟩, res⟩ := walk.twins sm (2 * T.tip0 - 3) (i := 2) (by omega) le_rfl E1 la1 ⟨a8, (h1.keep .x9).trans e9, a27⟩ h1.pc
  rw [show 2 * T.tip0 - 3 + 1 = 2 * T.tip0 - 2 by omega] at b2
  have tw : (l.twins || r.twins) = false ↔ ∀ j es, AtE (.join [] l r st q) 1 j es → j ≠ 1 → (es.map PEnt.v).Nodup := by
    rw [Bool.or_eq_false_iff, twins_iff l 2, twins_iff r 3]
    constructor
    · rintro ⟨x1, x2⟩ j es (⟨rfl, -⟩ | h | h) j1
      exacts [absurd rfl j1, x1 j es h, x2 j es h]
    · refine fun x => ⟨fun j es h => x j es (.inr (.inl h)) ?_, fun j es h => x j es (.inr (.inr h)) ?_⟩
      · have := (AtE.nd fl la.2.2.2.2.2.1 h).1; omega
      · have := (AtE.nd fr la.2.2.2.2.2.2 h).1; omega
  refine ⟨u, _, _, by omega, by omega, h1.run.toSteps.trans b3, E2, la2, h1.regs.trans g2 (by decide) (by decide), fun a ha => (o2 a ha).trans (m1 a), fun a x1 x2 => (km a x1 x2).trans (m1 _), ?_⟩
  rcases res with ⟨pu, nd⟩ | ⟨pu, j, es, j1, hj, nd⟩
  · exact .inl ⟨pu, tw.2 fun j es hj j1 => by obtain ⟨x1, x2, -⟩ := AtE.nd f la hj; exact nd j (by omega) x2 es hj⟩
  · refine .inr ⟨pu, ?_⟩
    by_contra h
    exact nd (tw.1 (by simpa using h) j es hj j1)

/-- An accepted pair of the first phase, from word 69 with state 1. -/
theorem accS (walk : SignWalk T c β N k tl tr) (J : GJ T U c β N k tl tr) {l r : PSt} {st : Nat} {q : List (Nat × Nat)} {p : Nat × Nat} {a : BitVec 256} {ds : List Nat} {s : MachineState} (hpc : s.pc = ad bS 69) (f : Flg T s)
    (e9 : s.getReg .x9 = BitVec.ofNat 64 T.tb) (la : LazyAt T s (.join β N tl tr) 1 0 (.join [] l r st q)) (el : Even tl l) (er : Even tr r) (wl : Wf tl l) (wr : Wf tr r) (hp : p ∈ q) (w : ub s 144 = 1#64)
    (w1 : gm s (T.hp + 88) = BitVec.ofNat 64 p.1) (w2 : gm s (T.hp + 120) = BitVec.ofNat 64 p.2) (hd : decodeHWotsTarget U.y U.cr a = some ds) (hw : WDigs s ds (htL U.y)) :
    ∃ u n' k', n' ≤ k' ∧ k' ≤ 2 + twC T (2 * T.tip0 - 2) 2 + 32 * T.tip0 + 128 * T.tip0 ∧ Steps emuSignImage s n' k' u ∧ FinU T U tl tr s u (if l.twins || r.twins then none else some ((l.pick p.1, r.pick p.2), a)) := by
  have h1 := J.g.nums; have h2 := J.g.hp; have h3 := J.g.F; have h4 := J.h4
  have hB : UB = 0x4900 := rfl
  obtain ⟨t, n1, k1, b1, b2, b3, E, la2, g, o, -, res⟩ := chkS walk J hpc f.env e9 la el er
  have F : Flg T t := ⟨E, (wr_keep J o _ (by omega)).trans f.tb, f.fl⟩
  have w' : ub t 144 = 1#64 := (wr_keep J o _ (by omega)).trans w
  rcases res with ⟨pc, tw⟩ | ⟨pc, tw⟩
  · obtain ⟨-, -, -, -, l5, l6, l7⟩ := la2
    obtain ⟨p1, p2⟩ := l5 p hp
    obtain ⟨u, n', k', c1, c2, c3, c4⟩ := pickU walk J pc F w' ⟨J.f.2.2.2.2.2.1, J.f.2.2.2.2.2.2, wl, wr, p1, p2, LazyAt.ent l6, LazyAt.ent l7⟩ ((wr_keep J o _ (by omega)).trans w1) ((wr_keep J o _ (by omega)).trans w2) hd
      (digs_keep J.g.up.y.2 o (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega) hw)
    rw [tw]
    exact ⟨u, _, _, by omega, by omega, b3.trans c3, c4.of g (wr_RU o)⟩
  · obtain ⟨u, m, e, -, -⟩ := mvStop J.g.ok F pc
    obtain ⟨k0, hk0, q0⟩ := m.run
    rw [tw]
    exact ⟨u, _, _, by omega, by omega, b3.trans q0, (⟨m.pc, (m.env J.g E).sp, m.all, mv_RU m.mem, e⟩ : FinU T U tl tr t u none).of g (wr_RU o)⟩

/-- Exhaustion costs seven steps, returns failure and preserves every
memory word. No further offer or batch is evaluated. -/
theorem exhausted {T : Tab} (hT : TabOK T) {s : MachineState} (f : Flg T s)
    (hpc : s.pc = ad NAT_PC_ms_search 116) (h : HalfP) :
    Amt emuSignImage s (restUP h) 7 (fun t r k m =>
      r = none ∧ Mv 346 s t ∧ t.getReg .x10 = 0#64 ∧ k = 7 ∧ m = 0 ∧
      ∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨t, move, ret, run, mem⟩ := mvStop hT f hpc
  exact Amt.steps (k1 := 7) (K := 0) run le_rfl le_rfl
    (Amt.pure ⟨rfl, move, ret, rfl, rfl, mem⟩)

/-! ### The first phase -/

/-- `m1_pair` at the root, then `ms_far`, to `u1_offers` (`found_blk` with the registers that the offers need). -/
theorem foundU (g : GU T U) (flg : T.w 0 3 = 1#64) {s : MachineState} (hpc : s.pc = ad bS 56) (hE : Env T s) {st : Nat} {p : Nat × Nat} {q : List (Nat × Nat)}
    (hA : AtJ T s 1 0) (hw : s.getMem (BitVec.ofNat 64 (Tab.sa 1 + 8)) = BitVec.ofNat 64 st) (hq : WaitAt T s 1 st (p :: q)) :
    ∃ t m k', m ≤ 17 ∧ k' ≤ 17 ∧ Steps emuSignImage s m k' t ∧ t.pc = NAT_PC_u1_offers ∧ Env T t ∧ AtJ T t 1 0 ∧ RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hT := g.ok
  have h0 := hT.tip0
  have g1 := g.nums
  obtain ⟨n, hA, -⟩ := hA
  have htl := hT.tbLo
  obtain ⟨t1, a1, p1, r1, K1, M1⟩ := S2795.Machine.TreeT.call_step (callAt (i := 39) srAtU.search 17 573 0x015000ef#32 _ (by decide) rfl (by decide) (by decide)) s (by rw [hpc])
  have k1 : ∀ r, r ≠ .x1 → t1.getReg r = s.getReg r := fun r hr => K1 r (by simpa using hr)
  obtain ⟨t2, R2, x10, x11, p2, K2, M2⟩ := shared_pair_spec srAtU.toSrShared hT t1 1 st p q p1 le_rfl (by omega) ((k1 _ (by decide)).trans hA.2.1) ((M1 _).trans hw) (by
    obtain ⟨e, ps, w0, w1, w2, w3⟩ := hq
    exact ⟨e, ps, w0, (M1 _).trans w1, (M1 _).trans w2, Chain.frameZ (n := ps.sum + 1) (fun j _ => M1 _) ps (fun j hj => Nat.lt_succ_of_le (List.single_le_sum (by simp) j hj)) w3⟩)
  obtain ⟨m, k', hm, hk, a2⟩ := R2
  have x8 : t2.getReg .x8 = 1#64 := (K2 _ (by decide)).trans ((k1 _ (by decide)).trans hA.1.1)
  have c57 := srAtU.search.sub 57 2
  rw [show (sgSearch.drop 57).take 2 = (CODE_ms_search.drop 57).take 2 by decide] at c57
  have a3 := symRun_reloc l6 rfl c57 t2 (by rw [p2, r1]; exact adad bS 56 1) trivial
  have r := SymState.regsPreserved (st := l6.res.st) (clob := [.x6]) rfl t2 (l6.res.pc.eval t2 + (bS + BitVec.ofNat 64 (4 * 57) - 0x1000#64))
  have M3 := SymState.memEq_of_nil (st := l6.res.st) rfl t2 (l6.res.pc.eval t2 + (bS + BitVec.ofNat 64 (4 * 57) - 0x1000#64))
  have K : RegsPreserved [.x1, .x5, .x6, .x10, .x11] s (l6.res.st.toState t2 (l6.res.pc.eval t2 + (bS + BitVec.ofNat 64 (4 * 57) - 0x1000#64))) :=
    (K1.trans K2 (by decide) (by decide)).trans r (fun _ h => h) (by decide)
  have M : ∀ a, (l6.res.st.toState t2 (l6.res.pc.eval t2 + (bS + BitVec.ofNat 64 (4 * 57) - 0x1000#64))).getMem a = s.getMem a := fun a => (M3 a).trans ((M2 a).trans (M1 a))
  have pc : (l6.res.st.toState t2 (l6.res.pc.eval t2 + (bS + BitVec.ofNat 64 (4 * 57) - 0x1000#64))).pc = ad bS 67 := by
    rw [SymState.toState_pc]
    simp only [l6.res, E.eval, x8]
    exact bv_reloc_off bS _ 0x1028#64 _ rfl
  generalize l6.res.st.toState t2 (l6.res.pc.eval t2 + (bS + BitVec.ofNat 64 (4 * 57) - 0x1000#64)) = v at *
  have e9 : v.getReg .x9 = BitVec.ofNat 64 T.tb := (K _ (by decide)).trans hA.1.2
  have eo : BitVec.ofNat 64 T.tb + 24#64 = BitVec.ofNat 64 (T.tb + 24) := ad8 _ _
  have fl : s.getMem (BitVec.ofNat 64 (T.tb + 24)) = 1#64 := (flagM hE).trans flg
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨v1, q1, m1⟩ := goF (Or.inr srAtU) v pc (by rw [e9, eo]; exact ok (by omega) (by omega))
  rw [if_neg (by rw [e9, eo, M, fl]; decide)] at q1
  obtain ⟨v2, q2, p2', r2, m2⟩ := far_run 0 (by decide) v1 q1.pc
  have K' : RegsPreserved [.x1, .x5, .x6, .x10, .x11] s v2 := fun r hr => (r2 r).trans ((q1.regs r fun h => hr (by revert h; cases r <;> decide)).trans (K r hr))
  have M' : ∀ a, v2.getMem a = s.getMem a := fun a => (m2 a).trans ((m1 a).trans (M a))
  exact ⟨v2, 1 + m + 2 + 3 + 1, 1 + k' + 2 + 3 + 1, by omega, by omega, (((a1.trans a2.toSteps).trans a3).trans q1.run.toSteps).trans q2, p2', Env.out (rs := []) hE hT (fun q hq => K' q (by revert q; decide)) (fun a _ => M' a) (by simp) (by simp),
    ⟨n, ⟨⟨(K' _ (by decide)).trans hA.1.1, (K' _ (by decide)).trans hA.1.2⟩, (K' _ (by decide)).trans hA.2.1, (K' _ (by decide)).trans hA.2.2⟩, fun h => absurd rfl h⟩, K'.mono (by decide), M'⟩

theorem chain_eq {f : Nat} {s : MachineState} {eb : Nat} : ∀ {L M : List Nat}, Chain f s eb L → Chain f s eb M → hd1 L = hd1 M → L = M
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp [hd1] at h
  | _ :: _, [], _, _, h => by simp [hd1] at h
  | x :: L, y :: M, a, b, h => by
    obtain rfl : x = y := by simpa [hd1] using h
    rw [chain_eq a.2 b.2 (a.1.symm.trans b.1)]

theorem chain_suf {f : Nat} {s : MachineState} {eb : Nat} : ∀ (A : List Nat) {B : List Nat}, Chain f s eb (A ++ B) → Chain f s eb B
  | [], _, h => h
  | _ :: A, _, h => chain_suf A h.2

theorem chain_nodup {f : Nat} {s : MachineState} {eb : Nat} : ∀ {L : List Nat}, Chain f s eb L → L.Nodup
  | [], _ => List.nodup_nil
  | x :: L, h => by
    refine List.nodup_cons.2 ⟨fun hx => ?_, chain_nodup h.2⟩
    obtain ⟨A, B, e⟩ := List.append_of_mem hx
    have h2 : Chain f s eb (x :: B) := chain_suf A (e ▸ h.2)
    have := congrArg List.length (chain_eq h h2 rfl)
    rw [e] at this; simp at this; omega

/-- A round has no more pairs than a list has entries. -/
theorem wait_len {s : MachineState} {st n : Nat} {q : List (Nat × Nat)} (h : WaitAt T s 1 st q) (hq : ∀ p ∈ q, p.1 < n ∧ p.2 < n) : q.length ≤ n := by
  obtain ⟨e, ps, rfl, -, -, ch⟩ := h
  have sub : ps ⊆ List.range n := fun x hx => by
    have := hq _ (List.mem_map_of_mem hx)
    rw [List.mem_range]; split_ifs at this <;> [exact this.2; exact this.1]
  rw [List.length_map]
  simpa using (List.subperm_of_subset (chain_nodup ch) sub).length_le

/-- Own cycles of `tryP`. -/
def tryC (T : Tab) (tl tr : Tr) (l r : PSt) (f n j : Nat) : Nat :=
  300 * (most tl + most tr - (tot l + tot r)) + 96 * f + 58 * n + cWd * (j + 1) + (twC T (2 * T.tip0 - 2) 2 + 160 * T.tip0 + 58 * tl.cap + 800)

theorem tryS (walk : SignWalk T c β N k tl tr) (J : GJ T U c β N k tl tr) (plain : Signer.Plain c) : ∀ (f n j : Nat) (h : HalfP) (s : MachineState), s.pc = ad bS 48 → Env T s → AtJ T s 1 0 → HalfOK T β N tl tr 1 0 [] h s → h.q = [] →
    UAt T U n j s → Wf tl h.l → Wf tr h.r → 1 ≤ n → n < 2 ^ 32 → j < 2 ^ 32 → tl.cap + tr.cap < f + h.s →
    Amt emuSignImage s (tryP c (accU (skipOK U.y) U.y U.cr) β tl tr k f n j h) (tryC T tl tr h.l h.r f n j) fun v y _ m => FinU T U tl tr s v y ∧ m + tot h.l + tot h.r ≤ most tl + most tr + n
  | 0, n, j, h, s, _, _, _, H, _, _, _, _, _, _, _, hf => by
    have := H.ll; have := H.lr; have := Even.capZ H.el; have := Even.capZ H.er; omega
  | f + 1, n, j, h, s, hpc, E, A, H, hq, u, wl, wr, n1, n2, j2, hf => by
    have g1 := J.g.nums; have g2 := J.g.hp; have g3 := J.g.F; have g4 := J.h4
    have hT := J.g.ok
    have hB : UB = 0x4900 := rfl
    have hs : Tab.sa 1 = 0x110020 := rfl
    have fc : tl.cap = tr.cap := J.f.2.2.2.2.1
    have fl := J.f.2.2.2.2.2.1
    have fr := J.f.2.2.2.2.2.2
    have zl := fz_le hT fl (by omega)
    have zr := fz_le hT fr (by omega)
    rw [show (2 * 1 : Nat).log2 = 1 by decide] at zl
    rw [show (2 * 1 + 1 : Nat).log2 = 1 by decide] at zr
    have t1 := Even.mostZ H.el
    have t2 := Even.mostZ H.er
    rw [have_tot] at t1 t2
    have G := walk.fill h s hpc E A H
    have I1 := fill_wf (b := β) (next_wf c plain tl (k - 1) 0) (next_wf c plain tr (k - 1) 1) (tl.cap + tr.cap) h h ⟨wl, wr, le_rfl, le_rfl, by simp [hq]⟩
    have I3 := fill_advance (β := β) (nl := nextP c tl (k - 1) 0)
      (nr := nextP c tr (k - 1) 1) (tl.cap + tr.cap) h
    rw [tryP]
    unfold tryC
    generalize hX : cWd * (j + 1) = X
    refine Amt.bind (Top.Amt.inv (Top.Amt.inv G I1) I3) (by simp only [have_tot]; omega) ?_
    rintro s1 ⟨ok, h'⟩ κ m hκ ⟨⟨⟨I, H', c1, res⟩, i1⟩, i3⟩
    dsimp only at H' c1 res i1 i3 ⊢
    rw [have_tot, have_tot, have_tot, have_tot] at c1
    have t1' := Even.mostZ H'.el
    have t2' := Even.mostZ H'.er
    rw [have_tot] at t1' t2'
    have R1 := I.keep.1
    have O1 : MemEqOutside (RetryWr T) s s1 := inv_retry J I
    have k1 : ∀ x, (0x1060 ≤ x ∧ x < 0x110000 ∨ 0xfd0000 ≤ x ∧ x < 0xfd9208 ∨ T.F ≤ x ∧ x < T.F + 112 ∨ T.F + 144 ≤ x ∧ x < 2 ^ 24) → gm s1 x = gm s x := wr_keep J O1
    have u1 : UAt T U n j s1 := ⟨fixK J.g (fun x hx => k1 x (by omega)) u.fix, (k1 _ (by omega)).trans u.n, (k1 _ (by omega)).trans u.j, (k1 _ (by omega)).trans u.w, (k1 _ (by omega)).trans u.tb⟩
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, if_false] at res ⊢
      obtain ⟨c2, p1, -⟩ := res
      refine (exhausted hT ⟨I.env, u1.tb, J.fl⟩ p1 h').mono
        (by omega) ?_
      rintro v _ _ _ _ ⟨rfl, m1, ret, _, rfl, _⟩
      exact ⟨(⟨m1.pc, (m1.env J.g I.env).sp, m1.all, mv_RU m1.mem, ret⟩ :
        FinU T U tl tr s1 v none).of R1 (wr_RU O1), by omega⟩
    | true =>
      simp only [if_true] at res ⊢
      obtain ⟨c2, p1, q0, A1⟩ := res
      have ql : h'.q.length ≤ tl.cap := wait_len H'.lazy.2.2.1 fun p hp => by
        have := H'.lazy.2.2.2.2.1 p hp; have := Even.capZ H'.el; have := Even.capZ H'.er; omega
      have hs' := i3.2 hq q0
      obtain ⟨p, q, hpq⟩ := List.exists_cons_of_ne_nil q0
      obtain ⟨s2, mm, kk, b1, b2, b3, p2, E2, A2, R2, M2⟩ := foundU J.g J.fl p1 I.env A1 H'.lazy.2.1 (hpq ▸ H'.lazy.2.2.1)
      have H2 : HalfOK T β N tl tr 1 0 [] h' s2 := ⟨LazyAt.frameZ hT J.f le_rfl (fun _ _ _ _ _ => M2 _) H'.lazy, H'.ll, H'.lr, H'.el, H'.er⟩
      have u2 : UAt T U n j s2 := ⟨fixK J.g (fun x _ => M2 _) u1.fix, (M2 _).trans u1.n, (M2 _).trans u1.j, (M2 _).trans u1.w, (M2 _).trans u1.tb⟩
      have S := u1Spec s2 T U c β N k n j tl tr h' p2 hT J.g.tu J.f.sits J.g.up J.g.F J.g.F2 J.g.tb J.g.hp J.ask E2 A2 H2 q0 u2 n1 n2 j2
      rw [hX] at S
      refine Amt.go (Q := fun v y m' => FinU T U tl tr s v y ∧ m + m' + tot h.l + tot h.r ≤ most tl + most tr + n) (k1 := 17) b3 b1 b2 (by omega) (Amt.bind S (by omega) ?_)
      rintro s3 y κ3 m3 hκ3 ⟨o3, sp3, n3, res⟩
      have O3 : MemEqOutside (RU T) s s3 := ((wr_RU O1).trans fun a _ => M2 a).trans (u1_RU J.h4 o3)
      rcases y with (_ | ⟨p', a⟩) | ⟨n', j'⟩
      · have R3 : RegsPreserved allClob s s3 := (R1.trans R2 (fun _ h => h) (fun _ h => h)).trans (res.1.mono (by decide)) (fun _ h => h) (fun _ h => h)
        obtain ⟨v, q, F⟩ := failS (U := U) (tl := tl) (tr := tr) res.2.1 sp3
        exact (Amt.steps (k1 := 2) (K := 0) q le_rfl le_rfl (Amt.pure ⟨F.of R3 O3, by omega⟩)).mono (by have := res.2.2; omega) fun _ _ _ _ _ h => h
      · obtain ⟨r3, p3, E3, hp, la3, w3, tb3, e93, i1', i2', ⟨ds, d1, -, d3⟩, c3⟩ := res
        have R3 : RegsPreserved allClob s s3 := (R1.trans R2 (fun _ h => h) (fun _ h => h)).trans r3 (fun _ h => h) (fun _ h => h)
        obtain ⟨v, n', k', z1, z2, z3, z4⟩ := accS walk J p3 ⟨E3, tb3, J.fl⟩ e93 la3 H'.el H'.er i1.l i1.r hp w3 i1' i2' d1 d3
        exact (Amt.steps (k1 := k') (K := 0) z3 z1 le_rfl (Amt.pure ⟨z4.of R3 O3, by omega⟩)).mono (by omega) fun _ _ _ _ _ h => h
      · obtain ⟨r3, p3, E3, A3, H3, u3, n1', nn, mq, jj, c3⟩ := res
        have R3 : RegsPreserved allClob s s3 := (R1.trans R2 (fun _ h => h) (fun _ h => h)).trans r3 (fun _ h => h) (fun _ h => h)
        have S3 := tryS walk J plain f n' j' { h' with q := [] } s3 p3 E3 A3 H3 rfl u3 i1.l i1.r n1' (by omega) (by omega) (by dsimp only; omega)
        unfold tryC at S3
        have bj : cWd * (j' + 1) + cWd * (j - j') = X := by rw [← hX, ← mul_add]; congr 1; omega
        dsimp only at S3 ⊢
        generalize cWd * (j' + 1) = X1 at bj S3
        generalize cWd * (j - j') = X2 at bj c3
        refine S3.mono (by omega) fun v y κ' m' _ ⟨F, x⟩ => ⟨F.of R3 O3, by omega⟩

theorem most_lazy : ∀ (t : Tr) (i : Nat), most t = t.lazyAt (fun _ => 1) i
  | .tip _, _ => by simp [most, Tr.lazyAt]
  | .join _ _ l r, i => by simp [most, Tr.lazyAt, most_lazy l (i - 1), most_lazy r (i - 1)]

def fullC (T : Tab) (tl tr : Tr) (n : Nat) : Nat :=
  tryC T tl tr (PSt.init tl) (PSt.init tr) (tl.cap + tr.cap + 1) n SKIP_K

/-- All offers of an initialized joint search, including the last refusal
or exhaustion. The call budget is the plain lazy cap plus one per offer. -/
theorem fullS (walk : SignWalk T c β N k tl tr) {s : MachineState} (J : GJ T U c β N k tl tr) (plain : Signer.Plain c)
    (pc : s.pc = ad bS 48) (E : Env T s) (A : AtJ T s 1 0)
    (L : LazyAt T s (.join β N tl tr) 1 0 (PSt.init (.join β N tl tr)))
    (u : UAt T U N SKIP_K s) (n1 : 1 ≤ N) (n2 : N < 2 ^ 32) :
    Amt emuSignImage s (fullUP c (accU (skipOK U.y) U.y U.cr) (.join β N tl tr) k)
      (fullC T tl tr N) fun v y _ m => FinU T U tl tr s v y ∧
        m ≤ N + (Tr.join β N tl tr).lazyHard (fun _ => 1) k := by
  have H : HalfOK T β N tl tr 1 0 [] ⟨PSt.init tl, PSt.init tr, 0, []⟩ s :=
    ⟨L, by simp [Z.init_es], by simp [Z.init_es], even_init tl, even_init tr⟩
  have S := tryS walk J plain (tl.cap + tr.cap + 1) N SKIP_K ⟨PSt.init tl, PSt.init tr, 0, []⟩
    s pc E A H rfl u (wf_init tl) (wf_init tr) n1 n2 (by decide) (by dsimp only; omega)
  rw [fullUP]
  refine S.mono le_rfl fun v y _ m _ ⟨fin, hm⟩ => ⟨fin, ?_⟩
  rw [Tr.lazyHard, ← most_lazy, ← most_lazy]
  omega

/-- The larger lazy, twins and selection bounds fit in the unspent
42 cycles per offer on all retry tables. -/
private def extra (i : Nat) : Tr → Prop
  | .tip _ => False
  | .join _ n l r => 94 * (most l + most r) + 86 * tip0 i ≤ 18 * n

private instance decExtra (i : Nat) (t : Tr) : Decidable (extra i t) := by
  cases t <;> unfold extra <;> infer_instance

private theorem reserve {i : Nat} (hi : i < 7) (h3 : i ≠ 3) : extra i (Wk.tabTr i) := by
  interval_cases i <;> first | contradiction | decide +kernel

/-- SRCH: the VM's cold `u_word`/`u_hit` (`cWd = 370200` per refused word, 898: 13900), 11 more own cycles per
round and 400 per search are paid by `MS_CB_EXTRA`. -/
private def vmRoom : Tr → Prop
  | .tip _ => False
  | .join _ _ l r => 11 * (l.cap + r.cap + 1) + 356300 * (SKIP_K + 1) + 402 ≤ MS_CB_EXTRA

private instance decVmRoom (t : Tr) : Decidable (vmRoom t) := by
  cases t <;> unfold vmRoom <;> infer_instance

private theorem vm_room {i : Nat} (hi : i < 7) (h3 : i ≠ 3) : vmRoom (Wk.tabTr i) := by
  interval_cases i <;> first | contradiction | decide +kernel

private theorem charge (M R N D W L C : Nat)
    (base : Wk.cIn + (206 * M + 85 * R + 13900 * (SKIP_K + 1) + (W + 74 * D + 58 * L + 400)) + 15 + 2000000 ≤ C)
    (spare : 94 * M + 86 * D ≤ 18 * N) (vm : 11 * R + 356300 * (SKIP_K + 1) + 402 ≤ MS_CB_EXTRA) :
    Wk.cIn + (300 * M + 96 * R + 58 * N + cWd * (SKIP_K + 1) + (W + 160 * D + 58 * L + 800)) + 17 + 2000000 ≤ C + MS_CB_EXTRA + PC_NAT * N := by
  unfold PC_NAT; unfold cWd; linarith only [base,spare,vm]

/-- The arithmetic of the joint search includes the prologue and return.
Each actual offer uses 58 of its 76 allotted cycles (`PC_NAT`). -/
theorem full_room {l F tb hp : Nat} {x2 : Word} {inp : Inputs}
    (hl : l < 7) (h3 : l ≠ 3) (ht : Wk.tabTr l = .join β N tl tr) :
    Wk.cIn + fullC (msT l F tb hp x2 inp) tl tr N + 17 + 2000000 ≤ msCyc l + MS_CB_EXTRA + PC_NAT * N := by
  have a := Wk.sum_tab hl
  rw [Wk.msSum, if_neg h3, ht, Wk.lazyBase] at a
  have z : ∀ t : Tr, tot (PSt.init t) = 0 := fun t => (have_tot _).symm.trans (have_init t)
  have e : (msT l F tb hp x2 inp).tip0 = tip0 l := rfl
  rw [fullC, tryC, z, z, e, Wk.twC_eq]
  simp only [Nat.add_zero, Nat.sub_zero]
  have spare := reserve hl h3
  rw [ht,extra] at spare
  have vm := vm_room hl h3
  rw [ht,vmRoom] at vm
  exact charge (most tl + most tr) (tl.cap + tr.cap + 1) N (tip0 l) (Wk.twN l) tl.cap (msCyc l) a spare vm

namespace Guard

theorem cycles {u β F tb hp : Nat} {w : BitVec 64} {inp : Inputs}
    {l r : Tr} (hu : 4 ≤ u) (hu' : u < 7) (ht : ftsShape u = .join β (mTop 4) l r) :
    Wk.cIn + fullC (msT u F tb hp w inp) l r (mTop 4) + 17 + 2000000 + 40 * 17280 ≤ fOwnNat := by
  have he : msCyc u = msCyc 4 := by interval_cases u <;> rfl
  have a := full_room (F := F) (tb := tb) (hp := hp) (x2 := w) (inp := inp) hu' (by omega)
    (show Wk.tabTr u = .join β (mTop 4) l r by rw [Wk.tabTr, if_neg (by omega), ht])
  rw [he] at a
  unfold fOwnNat; omega

end Guard


/-! ### Composition of the HT retry call -/

theorem initOffer (g : GU T U) {s t : MachineState}
    (fx : UFix U s) (n : ub s 112 = BitVec.ofNat 64 N) (j : ub s 120 = BitVec.ofNat 64 SKIP_K)
    (w : ub s 144 = 0#64) (sav : Sav T s t)
    (out : MemEqOutside [(T.F, T.F + 112), (0x110000, RETRY_END)] s t) :
    UAt T U N SKIP_K t := by
  have f := g.ok.F; have f' := g.F
  have b : RETRY_END ≤ srTabHi := by decide
  have a : 0x110000 ≤ srTabHi := by decide
  have hB : UB = 0x4900 := rfl
  have keep : ∀ x, (UB ≤ x ∧ x < UB + 152 ∨ 0x10000 ≤ x ∧ x < 0x110000 ∨ 0xfd0000 ≤ x ∧ x < 0xfd9208 ∨ T.F + 144 ≤ x ∧ x < 2 ^ 24) →
      gm t x = gm s x := fun x hx => out_at out (by unfold MEMORY_BYTES; omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega)
  exact ⟨fixK g (fun x hx => keep x (by omega)) fx, (keep _ (by omega)).trans n,
    (keep _ (by omega)).trans j, (keep _ (by omega)).trans w,sav.1⟩

abbrev retryRanges (s : MachineState) (T : Tab) :=
  (0xfd9208, 0xfd9320) :: uMem ++ [(T.hp + 64, T.hp + 64 * T.tip0), (MS_STATE, RETRY_END), stk s 192]

theorem retryOut (J : GJ T U c β N k tl tr) {s t v : MachineState} (P : Pre T s)
    (out : MemEqOutside [(T.F, T.F + 112), (0x110000, RETRY_END)] s t)
    (mem : MemEqOutside (RU T) t v) : MemEqOutside (retryRanges s T) s v := by
  have f := J.g.ok.F
  have sp : (s.getReg .x2).toNat = T.F + 144 := by rw [P.sp,tn f.2.2]
  apply out_sub (MemEqOutside.trans (ranges := [(T.F, T.F + 112), (0x110000, RETRY_END)] ++ RU T)
    (out_sub out (fun x hx => ⟨x,List.mem_append_left _ hx,le_rfl,le_rfl⟩))
    (out_sub mem (fun x hx => ⟨x,List.mem_append_right _ hx,le_rfl,le_rfl⟩)))
  simp only [retryRanges, RU, uMem, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
    or_imp, forall_and, forall_eq, exists_eq_or_imp, exists_eq_left, stk, MS_STATE, UB, ADDR_UB, sp]
  omega

theorem jointRun (walk : SignWalk T c β N k tl tr) (J : GJ T U c β N k tl tr)
    (plain : Signer.Plain c) (retry : T.tip0 ≠ 412) (n1 : 1 ≤ N) (n2 : N < 2 ^ 32)
    {s : MachineState} (pc : s.pc = bS) (P : Pre T s)
    (fx : UFix U s) (n : ub s 112 = BitVec.ofNat 64 N) (j : ub s 120 = BitVec.ofNat 64 SKIP_K)
    (w : ub s 144 = 0#64) :
    Amt emuSignImage s (fullUP c (accU (skipOK U.y) U.y U.cr) (.join β N tl tr) k)
      (105506 + (fullC T tl tr N + 17)) fun v y _ m =>
        Ret s v callerClob (retryRanges s T) ∧ m ≤ N + (Tr.join β N tl tr).lazyHard (fun _ => 1) k ∧
        match y with
        | none => v.getReg .x10 = 0#64
        | some (p,a) => v.getReg .x10 = 1#64 ∧ PairAt v (BitVec.ofNat 64 T.hp) (.join β N tl tr) p ∧
          WDigs v ((decodeHWotsTarget U.y U.cr a).getD []) (htL U.y) := by
  have ht := J.g.ok
  obtain ⟨t,h,E,v8,v9,v24,S,z1,z2,out⟩ := SavedEntry.entryS natSite srAtU ht (pc.trans (BitVec.add_zero _).symm) P
  have cl : clearHi T = RETRY_END := if_neg retry
  rw [cl] at out
  have L := lazy_init ht P.cleared z1 (by simpa only [clearHi,if_neg retry] using z2) J.f le_rfl
  have A : AtJ T t 1 0 := ⟨(t.getReg .x25).toNat, ⟨⟨v8,v9⟩,v24,by simp⟩,fun e => absurd rfl e⟩
  have body := fullS walk J plain h.pc E A L (initOffer J.g fx n j w S out) n1 n2
  have nIn : SavedEntry.natIn T ≤ 105506 := by unfold SavedEntry.natIn clearCount; rw [if_neg retry]; omega
  refine Amt.steps (k1 := 105506) (K := fullC T tl tr N + 17) h.run.toSteps nIn nIn ?_
  rw [← bind_pure (fullUP _ _ _ _)]
  refine Amt.bind body (Nat.le_add_right _ _) ?_
  rintro u y κ m hκ ⟨fin,calls⟩
  have f := ht.F
  have hp := ht.hp
  have ub0 : UB = 0x4900 := rfl
  have b : RETRY_END ≤ srTabHi := by decide
  have a : 0x110000 ≤ srTabHi := by decide
  have sv := S.out ht fin.mem (by
    simp only [RU,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; omega)
  have regs : RegsPreserved (.x2 :: allClob) s u :=
    h.regs.trans fin.regs (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h)
  obtain ⟨v,run,ret,g,x10,keep⟩ := SavedEntry.retS natSite ht P.sp sv fin.sp regs fin.pc
  refine (Amt.steps (k1 := 17) (K := 0) run.toSteps le_rfl le_rfl (Amt.pure ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
  refine ⟨⟨ret,g,fun a ha => (keep a).trans (retryOut J P out fin.mem a ha)⟩,by omega,?_⟩
  have vt : ∀ {x : VT} {i : Nat}, VTAt u (BitVec.ofNat 64 T.hp) x i → VTAt v (BitVec.ofNat 64 T.hp) x i := fun {x} => by
    induction x with
    | low a n _ => intro i h; simpa only [VTAt,NodeAt,keep] using h
    | up a x y _ hx hy => intro i h; exact ⟨by simpa only [NodeAt,keep] using h.1,hx h.2.1,hy h.2.2⟩
  have res := fin.res
  rcases y with _ | ⟨p,ans⟩
  · exact x10.trans res
  obtain ⟨one,fit,l,r,ds,eq,d⟩ := res
  refine ⟨x10.trans one,⟨fit,vt l,vt r⟩,?_⟩
  rw [eq]
  exact fun i hi => (keep _).trans (d i hi)

theorem belowRoot (y tr lf H : Nat) : ∀ (t : Tr) {i j x : Nat}, j < H →
    Fits T c t i j x → Fits T (upCtx c H y tr lf) t i j x
  | .tip _, _, _, _, lt, f => by
    refine ⟨f.1,f.2.1,f.2.2.1,f.2.2.2.1,fun n hn => ?_⟩
    simpa only [upCtx,if_neg lt.ne] using f.2.2.2.2 n hn
  | .join _ _ l r, _, _, _, lt, f => by
    obtain ⟨a,b,d,e,g,left,right⟩ := f
    refine ⟨a,b,fun hi => ?_,e,g,belowRoot y tr lf H l (by omega) left,belowRoot y tr lf H r (by omega) right⟩
    simpa only [upCtx,if_neg lt.ne] using d hi

theorem fitsUp {tr' : Tr} {y tr lf : Nat} (hk : 0 < k) (f : Fits T c (.join β N tl tr') 1 k 0) :
    Fits T (upCtx c k y tr lf) (.join β N tl tr') 1 k 0 := by
  obtain ⟨a,b,_,e,g,left,right⟩ := f
  exact ⟨a,b,fun hi => absurd rfl hi,e,g,belowRoot y tr lf k tl (by omega) left,belowRoot y tr lf k tr' (by omega) right⟩

theorem htRoot {l : Nat} (hl : l < 3) : ∃ β a b, htShape l = .join β (mTop l) a b := by
  interval_cases l <;> exact ⟨_,_,_,rfl⟩

/-- The signer-specific walks are needed only on plain HT tables.
The interface includes the return path and the retry write bound. -/
def HTWalk : Prop :=
  ∀ {T U c β N k tl tr}, GJ T U c β N k tl tr → Signer.Plain c →
    T.few = false → T.tip0 ≠ 412 → SignWalk T c β N k tl tr

set_option maxHeartbeats 1500000 in
theorem msU_of (walks : HTWalk) : MsUSpecNat := by
  intro s l tree tr lf cr nds m tab heap pc hl _ _ hlf hcr ub0 up tabAt align lo high hh ends sp hvm huops hcb0 a0 a1 a2
  have hvm' : 0xfe0000 + 192 ≤ (s.getReg .x2).toNat := hvm
  have hl4 : l < 4 := by omega
  have hl7 : l < 7 := by omega
  have h3 : l ≠ 3 := by omega
  have hy : l + 1 < 4 := by omega
  have sf := sp
  unfold StackMS at sf
  have stack : StackMS s 144 := ⟨sf.1,by omega,sf.2.2⟩
  let T := msT l ((s.getReg .x2).toNat - 144) tab.toNat heap.toNat (BitVec.ofNat 64 tree) (TopE.htInputs nds)
  let U : Up := ⟨l + 1,tr,lf,cr,m.toNat⟩
  let c := upCtx (htCtx l tree nds) (htHeight l) (l + 1) tr lf
  have plain : Signer.Plain c := fun _ _ _ => rfl
  have few : T.few = false := by
    change (tN l 0 2 == 127) = false
    rw [(TopE.hdr_ht l hl4).1]; rfl
  have retry : T.tip0 ≠ 412 := fun h => h3 ((TopE.by_tip l hl7).1.mp h)
  obtain ⟨ok,P⟩ := TopE.ht_pre hl4 tabAt align lo high (Or.inr hh) ends stack a0 a1 a2
  have facts : 4 ≤ tip0 l ∧ 0 < htHeight l ∧ 1 ≤ mTop l ∧ mTop l < 2 ^ 32 := by
    interval_cases l <;> decide
  have upok : UpOK U := by
    have := (TopE.ht_rows _ hy).2.1
    have := (numU hy).2.2.2.2.2.1
    exact ⟨⟨Nat.zero_le _,hy⟩,show lf < 4096 by omega,show cr < 2^64 by omega,up.al,up.hi⟩
  have fix : UFix U s := by
    have me : BitVec.ofNat 64 m.toNat = m := by simp
    refine ⟨ub0.hdr,ub0.tree,ub0.z0,ub0.z1,ub0.carry,ub0.row.trans me.symm,?_,up.dp,huops,hcb0⟩
    change MetaAt s (BitVec.ofNat 64 m.toNat) (l+1)
    rw [me]; exact up.row
  obtain ⟨β,tl,tr',ht⟩ := htRoot hl
  have fits : Fits T (htCtx l tree nds) (htShape l) 1 (htHeight l) 0 :=
    TopE.ht_fits hl4 ends.size
  rw [ht] at fits
  have J : GJ T U c β (mTop l) (htHeight l) tl tr' := by
    refine ⟨⟨ok,⟨P.w0.2.1,P.w0.2.2⟩,upok,?_,?_,P.hi,?_⟩,msT_lim hl7,facts.1,
      fitsUp facts.2.1 fits,fun v w => if_pos rfl,?_,retry_tight h3 (msT_layout hl7)⟩
    · change 0xfe0000 + 48 ≤ (s.getReg .x2).toNat - 144; omega
    · change (s.getReg .x2).toNat - 144 + 144 ≤ m.toNat; have := up.lo; omega
    · change 0x5000 ≤ heap.toNat; rw [hh]; decide
    · exact (flag_tab l hl7).trans (if_neg h3)
  have run := jointRun (walks J plain few retry) J plain retry facts.2.2.1 facts.2.2.2 pc P fix ub0.offers ub0.refused ub0.state
  have price := full_room (F := (s.getReg .x2).toNat - 144) (tb := tab.toNat) (hp := heap.toNat)
    (x2 := BitVec.ofNat 64 tree) (inp := TopE.htInputs nds) hl7 h3
    (show Wk.tabTr l = .join β (mTop l) tl tr' by rw [Wk.tabTr,if_pos hl4,ht])
  have le : 105506 + (fullC T tl tr' (mTop l) + 17) ≤ msCyc l + MS_CB_EXTRA + PC_NAT * mTop l := by
    change Wk.cIn + fullC T tl tr' (mTop l) + 17 + 2000000 ≤ _ at price
    unfold Wk.cIn at price
    omega
  rw [ht]
  have result := (run.mono le (fun _ _ _ _ _ h => h)).run
    (B := mTop l + (Tr.join β (mTop l) tl tr').lazyHard (fun _ => 1) (htHeight l)) (fun _ _ _ _ h => h.2.1)
  have eh : BitVec.ofNat 64 T.hp = heap := by change BitVec.ofNat 64 heap.toNat = heap; simp
  refine result.conseq (Nat.le_add_right _ _) ?_
  rintro t y cost ⟨⟨_,_,_,ret,_,res⟩,budget⟩ _
  refine ⟨ret,budget,?_⟩
  rw [eh] at res
  exact res

/-- The signer follows the ordinary HT path at all three dispatch sites.
Twin sorting is bounded by the list caps even when an offer wins early. -/
theorem htWalk : HTWalk := by
  intro T U c β N k tl tr J plain few _
  have hc := srAtU.walk few
  have ht := J.g.ok
  constructor
  · intro l r x1 x2 s P E r9 w1 w2 pc
    obtain ⟨u,n,z,nz,bd,run,rest⟩ := pickS1 hc ht J.g.tb P E r9 w1 w2 pc
    exact ⟨u,n,z,nz,by omega,run.toSteps,rest⟩
  · intro st sm n s i eq lo E L v pc
    obtain ⟨u,n',z,nz,bd,run,rest⟩ := twS hc ht J.lim J.f sm n eq lo E L v pc
    exact ⟨u,n',z,nz,by omega,run.toSteps,rest⟩
  · intro h s pc E A H
    have put := putS_all hc ht (shared_read_spec hc.toSrShared ht)
    have pair := pairS_all plain hc ht
    have nl := Z.next_spec plain hc ht put pair tl _ _ _ J.f.2.2.2.2.2.1 (by decide)
    have nr := Z.next_spec plain hc ht put pair tr _ _ _ J.f.2.2.2.2.2.2 (by decide)
    have run := Z.fill_ok hc ht put J.f nl nr (rd := 0) (es := []) (tl.cap + tr.cap) h
      (Nat.le_add_right _ _) s pc E A H
    refine run.toAmt.mono (by dsimp only [Z.cJ]; omega) ?_
    rintro u y κ m _ ⟨inv,hf,eq,cost⟩
    refine ⟨inv,hf,eq,?_⟩
    dsimp only [Z.cJ] at cost
    split at cost <;> rename_i h
    · rw [if_pos h]; exact ⟨by have := cost.1; omega, cost.2⟩
    · rw [if_neg h]; exact ⟨by have := cost.1; omega, cost.2⟩

theorem msU : MsUSpecNat := msU_of htWalk


namespace Guard

/-! ### The three F table sizes -/

section Tables

structure Table (T : Tab) (u pos : Nat) : Prop where
  hu : 4 ≤ u
  hu' : u < 7
  pos40 : pos < 2^40
  flag : T.w 0 3 = 1#64
  few : T.few = true
  tree : T.x2 = W pos
  tips : T.tip0 = 2^(u+2)
  small : 64 ≤ T.tip0 ∧ T.tip0 ≤ 256 ∧ T.tip0 % 4 = 0
  nonces : T.R = 5
  half : ∀ i, T.tip0/2 ≤ i → i < T.tip0 → T.cap i ≤ 24
  hd : ∀ d < 3, T.w (u+d) 6 = W (1280 + d*2^28)
  upper : ∀ d < u, 1 ≤ d → ∀ x < 2^d, ∀ tops ds,
    IsAsk ((ftsCtx pos tops ds).ask (u+2-d) x 0) (T.hdJ (2^d+x)) T.x2
  sits : TopE.Sits T (ftsShape u) 1

structure Staging (T : Tab) (tops : List (Node × Node)) (ds : List Nat) (s : MachineState) : Prop where
  digits : ∀ d < 2, ds.getD d 0 ≤ cap 0 d ∧ s.getMem (digitPtr d) = W (ds.getD d 0)
  pairs : ∀ i < T.tip0, NodeAt s (W (qBase i)) (tops.getD i 0).1 ∧
    NodeAt s (W (qBase i+32)) (tops.getD i 0).2

variable {T : Tab} {u pos F tb hp i j d k x : Nat} {s t : MachineState}
    {tops : List (Node × Node)} {ds : List Nat}

theorem table (hu : 4 ≤ u) (hu' : u < 7) (hpos : pos < 2^40) :
    Table (msT u F tb hp (W pos) {}) u pos := by
  obtain ⟨few,tips,hdr,_⟩ := TopE.hdr_fts u hu' hu
  have sm : 64 ≤ tip0 u ∧ tip0 u ≤ 256 ∧ tip0 u % 4 = 0 ∧ tip0 u / 2 = 2^(u+1) ∧
      tN u 0 1 = 5 ∧ tN u (u+1) 2 ≤ 24 := by interval_cases u <;> decide +kernel
  obtain ⟨lo,hi,mul,half,nonces,bound⟩ := sm
  refine ⟨hu,hu',hpos,(flag_tab u hu').trans (if_neg (by omega)),?_,rfl,tips,⟨lo,hi,mul⟩,nonces,?_,?_,?_,?_⟩
  · change (tN u 0 2 == 127) = true
    rw [few]; rfl
  · intro i h1 h2
    change tip0 u / 2 ≤ i at h1
    change i < tip0 u at h2
    have e : i.log2 = u+1 := (Nat.log2_eq_iff (by omega)).2 ⟨by omega,by omega⟩
    change capAt u i.log2 i ≤ 24
    rw [capAt,e,if_neg (by simp [shortPair]; omega)]
    exact bound
  · intro d hd
    exact (wordN u (u+d) 6).trans (congrArg W (hdr d hd))
  · intro d hd h1 x hx tops ds
    change IsAsk _ (W (2^d+x) <<< 16 + msWords.getD (msOffset u + (8*(2^d+x).log2+6)) 0) _
    rw [TopE.lg hx,wordN]
    exact TopE.merkle_ask hu hu' hpos h1 hd hx tops ds
  · have st := TopE.sits_tab (F := F) (tb := tb) (hp := hp) (w := W pos) (inp := {}) hu'
    rw [Wk.tabTr,if_neg (by omega)] at st
    exact st

theorem Staging.frame (h : Staging T tops ds s) (bd : T.tip0 ≤ 256)
    (keep : ∀ i, (0x4998 ≤ i ∧ i < 0x49a8 ∨ 0xc0000 ≤ i ∧ i < 0xc4000) →
      t.getMem (W i) = s.getMem (W i)) : Staging T tops ds t := by
  constructor
  · intro d hd
    exact ⟨(h.digits d hd).1,(keep (0x4900+(152+8*d)) (by omega)).trans (h.digits d hd).2⟩
  intro i hi
  have nd := h.pairs i hi
  simp only [NodeAt,W,ad8,qBase] at nd ⊢
  obtain ⟨⟨a,b,c⟩,d,e,f⟩ := nd
  exact ⟨⟨(keep _ (by omega)).trans a,(keep _ (by omega)).trans b,(keep _ (by omega)).trans c⟩,
    (keep _ (by omega)).trans d,(keep _ (by omega)).trans e,(keep _ (by omega)).trans f⟩

theorem pre (tab heap : Word) (hu : 4 ≤ u) (hu' : u < 7) (hp : pos < 2^40)
    (tabAt : MsTabAt s tab u) (align : tab.toNat % 8 = 0)
    (lo : (s.getReg .x2).toNat ≤ tab.toNat) (up : tab.toNat + 8 * msCount u ≤ MEMORY_BYTES)
    (hh : heap = 0xb0000#64) (sp : StackMS s 192)
    (a0 : s.getReg .x10 = tab) (a1 : s.getReg .x11 = heap) (a2 : s.getReg .x12 = W pos) :
    let T := msT u ((s.getReg .x2).toNat - 144) tab.toNat heap.toNat (W pos) {}
    TabOK T ∧ Pre T s ∧ Table T u pos := by
  have tab' : W tab.toNat = tab := by simp [W]
  have heap' : W heap.toNat = heap := by simp [W]
  have sf := sp
  unfold StackMS at sf
  have mem : MEMORY_BYTES = 2^24 := rfl
  let T := msT u ((s.getReg .x2).toNat - 144) tab.toNat heap.toNat (W pos) {}
  have tbl : Table T u pos := table hu hu' hp
  have sm : tip0 u ≤ 256 := tbl.small.2.1
  refine ⟨TopE.msT_ok hu' (by omega) (by omega) ?_ ?_,?_,tbl⟩
  · rw [hh]; change 0xb0000 % 8 = 0 ∧ 0x1060 ≤ 0xb0000 ∧ 0xb0000 + 64 * tip0 u ≤ 0x110000
    omega
  · right; rw [hh]; decide
  · refine ⟨?_,a0.trans tab'.symm,a1.trans heap'.symm,a2,
      msT_w hu' (by change MsTabAt s (W tab.toNat) u; rwa [tab']),?_,msT_head hu',?_,?_⟩
    · change _ = W ((s.getReg .x2).toNat-144+144)
      rw [Nat.sub_add_cancel (by omega)]; simp [W]
    · intro h
      exact absurd h (by rw [tbl.few]; decide)
    · change (s.getReg .x2).toNat-144+144 ≤ tab.toNat
      omega
    · intro i hi
      have := (msT_layout hu').lb i hi
      unfold clearHi
      change _ ≤ if tip0 u = 412 then _ else _
      rw [TopE.clear_end hu']
      exact this.2.2.2

theorem tipAt (tbl : Table T u pos) (ht : TabOK T) (E : Env T s)
    (stg : Staging T tops ds s) (pc : s.pc = NAT_PC_ms_htip)
    (atN : AtN T s i) (x25 : s.getReg .x25 = W j) (hj : j < T.R)
    (lo : T.tip0 ≤ i) (hi : i < 2*T.tip0) (tr lf : Nat) :
    Amt emuSignImage s (tipP (upCtx (ftsCtx pos tops ds) (u+2) 0 tr lf) 0 (i-T.tip0) j)
      322 fun t e _ m => m = ftsWeight 0 ∧ Produced T i j s t e.v e.mid ∧ e.li = 0 ∧ e.ri = 0 := by
  have lg : i.log2 = u+2 := (Nat.log2_eq_iff (by have := tbl.small; omega)).2
    ⟨tbl.tips ▸ lo,by rw [pow_succ,← tbl.tips]; omega⟩
  have header := tbl.hd 2 (by decide)
  rw [← lg] at header
  have dig := stg.digits 1 (by decide)
  have pair := stg.pairs (i-T.tip0) (by omega)
  rw [tbl.nonces] at hj
  have run := quarter_spec ht E pc tbl.few tbl.tree tbl.pos40 header atN x25 hj lo hi
    tbl.small.2.1 tbl.small.2.2 tops ds dig.1 dig.2 pair.1 pair.2
  simpa only [show ftsWeight 0 = 7 by decide,tipP,upCtx,if_neg (by omega : 0 ≠ u+2)] using run

def JoinResult (T : Tab) (i j k : Nat) (s t : MachineState) (e : PEnt) : Prop :=
  if k = 1 then Produced T i j s t e.v e.mid else PlainOut T s t e.v ∧ e.mid = 0

/-- Dispatch on the two ordinary arguments of the lazy recursion, the
height k and the local node index x. The physical node is 2^d + x. -/
theorem joinAt (tbl : Table T u pos) (ht : TabOK T) (E : Env T s)
    (stg : Staging T tops ds s) (pc : s.pc = NAT_PC_ms_hjoin)
    (atN : AtN T s i) (x25 : s.getReg .x25 = W j) (hj : j < T.cap i)
    (dd : 1 ≤ d) (dk : d+k = u+2) (hk : 1 ≤ k) (hx : x < 2^d) (idx : i = 2^d+x)
    {a b l r : Nat} (ha : s.getReg .x10 = W a) (hb : s.getReg .x11 = W b)
    (ba : a % 8 = 0 ∧ a+16 ≤ T.F) (bb : b % 8 = 0 ∧ b+16 ≤ T.F)
    (pair : s.getMem (W (T.F+128)) = linkPair l r)
    (left right : PSt)
    (guarded : k ≤ 2 → Child s a (2*i) l (left.at' l) ∧ Child s b (2*i+1) r (right.at' r))
    (plain : 3 ≤ k → Val s a (left.at' l) ∧ Val s b (right.at' r)) (tr lf : Nat) :
    Amt emuSignImage s (askP (upCtx (ftsCtx pos tops ds) (u+2) 0 tr lf) k x left right (l,r)) 292
      fun t e _ m => m = ftsWeight k ∧ JoinResult T i j k s t e ∧ e.li = l ∧ e.ri = r := by
  have eq : askP (upCtx (ftsCtx pos tops ds) (u+2) 0 tr lf) k x left right (l,r) =
      askP (ftsCtx pos tops ds) k x left right (l,r) := by
    simp only [askP,upCtx,if_neg (by omega : k ≠ u+2)]
  rw [eq]
  have lg : i.log2 = d := by rw [idx, TopE.lg hx]
  have sm := tbl.small
  have tip := tbl.tips
  rw [pow_succ,pow_succ] at tip
  by_cases one : k = 1
  · subst k
    have dd' : d = u+1 := by omega
    rw [dd'] at hx idx lg
    rw [pow_succ] at hx idx
    have lo : T.tip0/2 ≤ i := by omega
    have hi : i < T.tip0 := by omega
    obtain ⟨lft,rgt⟩ := guarded (by decide)
    have dig := stg.digits 0 (by decide)
    have run := half_spec ht E pc tbl.few tbl.tree tbl.pos40 (by rw [lg]; exact tbl.hd 1 (by decide))
      atN x25 (hj.trans_le (tbl.half _ lo hi)) lo hi sm.2.1 sm.1 sm.2.2 ha hb pair left right
      lft rgt tops ds dig.1 dig.2
    rw [show i-T.tip0/2 = x by omega] at run
    rw [show ftsWeight 1 = 6 by decide]
    exact run
  by_cases two : k = 2
  · subst k
    have dd' : d = u := by omega
    rw [dd'] at hx idx lg
    obtain ⟨lft,rgt⟩ := guarded (by decide)
    have hdr : T.w i.log2 6 = W 1280 := by rw [lg]; exact tbl.hd 0 (by decide)
    have run := owner_spec ht E pc tbl.few tbl.tree tbl.pos40 hdr atN x25 (by omega) (by omega)
      sm.2.1 sm.1 ha hb pair left right lft rgt tops ds
    rw [show i-T.tip0/4 = x by omega] at run
    exact run.mono (by decide) fun _ _ _ _ _ ⟨m,p,h,eq⟩ => ⟨m,⟨p,h⟩,eq⟩
  have lt : 2^d * 2 ≤ 2^u := by rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have nd : T.Nd i := by
    have : 2^1 ≤ 2^d := Nat.pow_le_pow_right (by decide) dd
    exact ⟨by omega,by omega⟩
  have ask := tbl.upper d (by omega) dd x hx tops ds
  rw [show 2^d+x = i from idx.symm,show u+2-d = k by omega] at ask
  obtain ⟨lft,rgt⟩ := plain (by omega)
  have run := merkle_spec ht E pc tbl.few (by omega) nd atN ha hb ba bb left right lft rgt tops ds
    (by omega : 3 ≤ k) ask
  have wt : ftsWeight k = 1 := by obtain ⟨k',rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3 ≤ k); rw [Nat.add_comm]; rfl
  simp only [wt,JoinResult,if_neg one]
  exact run.mono (by decide) fun _ _ _ _ _ ⟨m,p,h,eq⟩ => ⟨m,⟨p,h⟩,eq⟩

/-- Reserve for the guarded path, including the longer twin test. -/
private def allowance (u : Nat) : Tr → Prop
  | .tip _ => False
  | .join _ n l r => 306 * (most l + most r) + 15926 * tip0 u ≤ 18 * n

private instance decAllowance (u : Nat) (t : Tr) : Decidable (allowance u t) := by
  cases t <;> unfold allowance <;> infer_instance

private theorem reserveF (hu : 4 ≤ u) (hu' : u < 7) : allowance u (ftsShape u) := by
  interval_cases u <;> decide +kernel

def costF (T : Tab) (l r : Tr) : Nat :=
  512 * (most l + most r) + 96 * (l.cap + r.cap + 1) + 58 * mTop 4 + cWd * (SKIP_K + 1) +
    (twC T (2 * T.tip0 - 2) 2 + 16000 * T.tip0 + 58 * l.cap + 800)

private theorem chargeF (M R N D W L C : Nat)
    (base : Wk.cIn + (206 * M + 85 * R + 13900 * (SKIP_K + 1) + (W + 74 * D + 58 * L + 400)) + 15 + 2000000 ≤ C)
    (spare : 306 * M + 15926 * D ≤ 18 * N) (vm : 11 * R + 356300 * (SKIP_K + 1) + 402 ≤ MS_CB_EXTRA) :
    Wk.cIn + (512 * M + 96 * R + 58 * N + cWd * (SKIP_K + 1) + (W + 16000 * D + 58 * L + 800)) + 17 + 2000000 + 40 * 17280 ≤ C + 40 * 17280 + MS_CB_EXTRA + PC_NAT * N := by
  unfold PC_NAT; unfold cWd; linarith only [base,spare,vm]

private theorem roomAux {l r : Tr} {β : Nat} {w : Word} {inp : Inputs}
    (hu : 4 ≤ u) (hu' : u < 7) (ht : ftsShape u = .join β (mTop 4) l r) :
    Wk.cIn + costF (msT u F tb hp w inp) l r + 17 + 2000000 + 40 * 17280 ≤ msCyc u + 40 * 17280 + MS_CB_EXTRA + PC_NAT * mTop 4 := by
  have a := Wk.sum_tab hu'
  have shape : Wk.tabTr u = .join β (mTop 4) l r := by rw [Wk.tabTr, if_neg (by omega), ht]
  rw [Wk.msSum, if_neg (show u ≠ 3 by omega), shape, Wk.lazyBase] at a
  have spare := reserveF hu hu'
  rw [ht,allowance] at spare
  have e : (msT u F tb hp w inp).tip0 = tip0 u := rfl
  simp only [costF,e,Wk.twC_eq]

  have vm := vm_room hu' (show u ≠ 3 by omega)
  rw [shape,vmRoom] at vm
  exact chargeF (most l + most r) (l.cap+r.cap+1) (mTop 4) (tip0 u) (Wk.twN u) l.cap (msCyc u) a spare vm

theorem roomF {l r : Tr} {β : Nat} {w : Word} {inp : Inputs}
    (hu : 4 ≤ u) (hu' : u < 7) (ht : ftsShape u = .join β (mTop 4) l r) :
    Wk.cIn + costF (msT u F tb hp w inp) l r + 17 + 2000000 + 40 * 17280 ≤ fOwnNat := by
  have he : msCyc u = msCyc 4 := by interval_cases u <;> rfl
  have z := roomAux (F := F) (tb := tb) (hp := hp) (w := w) (inp := inp) hu hu' ht
  rw [he] at z
  unfold fOwnNat; omega

end Tables

section Entry

variable {T : Tab} {s t : MachineState} {u pos tr lf cr : Nat}
    {tops : List (Node × Node)} {ds : List Nat}

/-- Initializing a lazy tree only needs the table layout. No assumption
about the kind of hash at a tip is needed on the empty tree. -/
theorem initTree (hT : TabOK T) (bound : ∀ i, T.Nd i → T.lb i + 8 * 2 ^ T.bt i ≤ clearHi T) {s : MachineState} (z1 : Zr s 0x110000 0x130000) (z2 : Zr s srTabLo (clearHi T)) : ∀ {t : Tr} {i : Nat}, TopE.Sits T t i → 1 ≤ i →
    LazyAt T s t i 0 (PSt.init t) := by
  have nl : ∀ i, T.Nd i → NodeL T s i 0 [] := fun i hi => by
    have h0 := hT.tip0
    obtain ⟨-, l8, l0, l1⟩ := hT.lb i hi
    refine ⟨z1 _ (by unfold Tab.sa; omega) (by have := hi.2; unfold Tab.sa; omega) (by unfold Tab.sa; omega), Nat.zero_le _, le_rfl, fun j hj => absurd hj (Nat.not_lt_zero _),
      fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _), fun y hy => ⟨?_, trivial⟩⟩
    have := bound i hi
    exact z2 _ (by omega) (by omega) (by omega)
  intro t
  induction t with
  | tip r => exact fun f i1 => ⟨nl _ ⟨by have := f.1; have := hT.tip0; omega, f.2.1⟩, Nat.zero_le _, by simp⟩
  | join β n l r hl hr =>
    intro i f i1
    obtain ⟨f1, f2, -, -, -, fl, fr⟩ := f
    have h0 := hT.tip0
    refine ⟨fun h => nl i ⟨by omega, by omega⟩, z1 _ (by unfold Tab.sa; omega) (by unfold Tab.sa; omega) (by unfold Tab.sa; omega), ⟨0, [], rfl, z1 _ (by unfold Tab.sa; omega) (by unfold Tab.sa; omega)
      (by unfold Tab.sa; omega), z1 _ (by unfold Tab.sa; omega) (by unfold Tab.sa; omega) (by unfold Tab.sa; omega), trivial⟩, by simp, by simp, ?_, ?_⟩
    · rw [Z.init_es]; exact hl fl (by omega)
    · rw [Z.init_es]; exact hr fr (by omega)

def fTab (s : MachineState) (u pos : Nat) (tab heap : Word) : Tab :=
  msT u ((s.getReg .x2).toNat - 144) tab.toNat heap.toNat (W pos) {}

structure SearchReady (T : Tab) (U : Up) (u pos : Nat) (tops : List (Node × Node))
    (ds : List Nat) (s t : MachineState) : Prop where
  table : Table T u pos
  gu : GU T U
  lim : Lim T
  tight : ∀ i, i < 2 * T.tip0 → ∀ a, Own T i a → a < RETRY_END
  pre : Pre T s
  step : Stp emuSignImage NAT_PC_ms_search (SavedEntry.natIn T) 48 (.x2 :: allClob) s t
  nIn : SavedEntry.natIn T ≤ 105506
  sav : Sav T s t
  out : MemEqOutside [(T.F, T.F + 112), (0x110000, RETRY_END)] s t
  env : Env T t
  atJ : AtJ T t 1 0
  lazy : LazyAt T t (ftsShape u) 1 0 (PSt.init (ftsShape u))
  offer : UAt T U (mTop 4) SKIP_K t
  staging : Staging T tops ds t

theorem start {m tab heap : Word}
    (pc : s.pc = NAT_PC_ms_search) (hu : 4 ≤ u) (hu' : u ≤ 6) (hp : pos < 2 ^ 40)
    (hlf : lf < htN 0) (hcr : cr < htCarryT 0) (ub0 : UBFAt s tr lf cr m) (up : Up0At s m)
    (tabAt : MsTabAt s tab u) (align : tab.toNat % 8 = 0) (lo : (s.getReg .x2).toNat ≤ tab.toNat)
    (high : tab.toNat + 8 * msCount u ≤ MEMORY_BYTES) (hh : heap = 0xb0000#64)
    (digits : ∀ d < 2, ds.getD d 0 ≤ cap 0 d ∧ s.getMem (digitPtr d) = W (ds.getD d 0))
    (pairs : ∀ i < tip0 u, NodeAt s (W (0xc0000+64*i)) (tops.getD i 0).1 ∧
        NodeAt s (W (0xc0020+64*i)) (tops.getD i 0).2)
    (sp : StackMS s 192) (hvm : VM_HI + 192 ≤ (s.getReg .x2).toNat) (huops : UopsAt s) (hcb0 : s.getMem SG_CB_REGS = 0#64)
    (a0 : s.getReg .x10 = tab) (a1 : s.getReg .x11 = heap)
    (a2 : s.getReg .x12 = W pos) :
    ∃ t, SearchReady (fTab s u pos tab heap) ⟨0,tr,lf,cr,m.toNat⟩ u pos tops ds s t := by
  let T := fTab s u pos tab heap
  let U : Up := ⟨0,tr,lf,cr,m.toNat⟩
  have h7 : u < 7 := by omega
  have hvm' : 0xfe0000 + 192 ≤ (s.getReg .x2).toNat := hvm
  obtain ⟨ok,P,tbl⟩ := pre tab heap hu h7 hp tabAt align lo high hh sp a0 a1 a2
  have upok : UpOK U := by
    have := (TopE.ht_rows 0 (by decide)).2.1
    have := (numU (l := 0) (by decide)).2.2.2.2.2.1
    exact ⟨⟨Nat.zero_le _,show 0 < 4 by decide⟩,show lf < 4096 by omega,show cr < 2^64 by omega,up.al,up.hi⟩
  have fx : UFix U s := by
    have me : W m.toNat = m := by simp [W]
    refine ⟨ub0.hdr,ub0.tree,ub0.z0,ub0.z1,ub0.carry,ub0.row.trans me.symm,?_,up.dp,huops,hcb0⟩
    change MetaAt s (W m.toNat) 0
    rw [me]; exact up.row
  have g : GU T U := by
    unfold StackMS at sp
    refine ⟨ok,⟨P.w0.2.1,P.w0.2.2⟩,upok,?_,?_,P.hi,?_⟩
    · change 0xfe0000 + 48 ≤ (s.getReg .x2).toNat - 144; omega
    · change (s.getReg .x2).toNat - 144 + 144 ≤ m.toNat; have := up.lo; omega
    · change 0x5000 ≤ heap.toNat; rw [hh]; decide
  have stg : Staging T tops ds s := by
    refine ⟨digits,fun i hi => ⟨(pairs i hi).1,?_⟩⟩
    rw [show qBase i+32 = 0xc0020+64*i by unfold qBase; omega]
    exact (pairs i hi).2
  have retry : T.tip0 ≠ 412 := by have : T.tip0 ≤ 256 := tbl.small.2.1; omega
  obtain ⟨t,h,E,v8,v9,v24,S,z1,z2,out⟩ := SavedEntry.entryS natSite srAtU g.ok (pc.trans (BitVec.add_zero _).symm) P
  have cl : clearHi T = RETRY_END := if_neg retry
  rw [cl] at out
  have nIn : SavedEntry.natIn T ≤ 105506 := by unfold SavedEntry.natIn clearCount; rw [if_neg retry]; omega
  have L := initTree g.ok P.cleared z1 (by simpa only [clearHi,if_neg retry] using z2) tbl.sits le_rfl
  have A : AtJ T t 1 0 := ⟨(t.getReg .x25).toNat, ⟨⟨v8,v9⟩,v24,by simp⟩,fun e => absurd rfl e⟩
  refine ⟨t,tbl,g,msT_lim h7,retry_tight (by omega : u ≠ 3) (msT_layout h7),P,h,nIn,S,out,E,A,L,
    initOffer g fx ub0.offers ub0.refused ub0.state S out,stg.frame tbl.small.2.1 ?_⟩
  intro i hi
  have := g.ok.F
  exact out_at out (by unfold MEMORY_BYTES; omega)
    (by simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; omega)

abbrev writes (T : Tab) := (0x640000,0x740000) :: RU T

abbrev ranges (s : MachineState) (T : Tab) :=
  (0xfd9208, 0xfd9320) :: uMem ++ [(T.hp+64,T.hp+64*T.tip0),(MS_STATE,RETRY_END),(0x640000,0x740000),stk s 192]

def result (s : MachineState) (heap : Word) (u cr : Nat) : Option ((VT × VT) × BitVec 256) → Prop
  | none => s.getReg .x10 = 0#64
  | some (p,a) => s.getReg .x10 = 1#64 ∧ PairFAt s heap u p ∧
      WDigs s ((decodeHWotsTarget 0 cr a).getD []) (htL 0)

structure FinF (T : Tab) (u cr : Nat) (s t : MachineState) (y : Option ((VT × VT) × BitVec 256)) : Prop where
  pc : t.pc = ad NAT_PC_ms_search 346
  sp : t.getReg .x2 = W T.F
  regs : RegsPreserved allClob s t
  mem : MemEqOutside (writes T) s t
  res : result t (W T.hp) u cr y

theorem FinF.of {v : MachineState} {y : Option ((VT × VT) × BitVec 256)} (h : FinF T u cr t v y)
    (r : RegsPreserved allClob s t) (m : MemEqOutside (writes T) s t) : FinF T u cr s v y :=
  ⟨h.pc,h.sp,r.trans h.regs (fun _ h => h) (fun _ h => h),m.trans h.mem,h.res⟩

theorem result.keep {heap : Word} {y : Option ((VT × VT) × BitVec 256)}
    (keep : ∀ a, t.getMem a = s.getMem a) (x10 : t.getReg .x10 = s.getReg .x10)
    (h : result s heap u cr y) : result t heap u cr y := by
  have vt : ∀ {x : VT} {i : Nat}, VTAt s heap x i → VTAt t heap x i := fun {x} => by
    induction x with
    | low a n _ => intro i h; simpa only [VTAt,NodeAt,keep] using h
    | up a x y _ hx hy => intro i h; exact ⟨by simpa only [NodeAt,keep] using h.1,hx h.2.1,hy h.2.2⟩
  have mid : ∀ {x : VT} {k i : Nat}, MidAt s x k i → MidAt t x k i := fun {x} => by
    induction x with
    | low a n _ => intro k i h; simpa only [MidAt,NodeAt,keep] using h
    | up a x y _ hx hy => intro k i h; exact ⟨by simpa only [NodeAt,keep] using h.1,hx h.2.1,hy h.2.2⟩
  rcases y with _ | ⟨p,ans⟩
  · exact x10.trans h
  obtain ⟨one,pair,ds⟩ := h
  exact ⟨x10.trans one,⟨pair.fit,vt pair.left,vt pair.right,mid pair.mids.1,mid pair.mids.2⟩,
    fun i hi => (keep _).trans (ds i hi)⟩

theorem frameF {v : MachineState} (ok : TabOK T) (P : Pre T s)
    (out : MemEqOutside [(T.F, T.F+112), (0x110000, RETRY_END)] s t)
    (mem : MemEqOutside (writes T) t v) : MemEqOutside (ranges s T) s v := by
  have f := ok.F
  have sp : (s.getReg .x2).toNat = T.F + 144 := by rw [P.sp,tn f.2.2]
  apply out_sub (MemEqOutside.trans (ranges := [(T.F, T.F+112), (0x110000, RETRY_END)] ++ writes T)
    (out_sub out (fun x hx => ⟨x,List.mem_append_left _ hx,le_rfl,le_rfl⟩))
    (out_sub mem (fun x hx => ⟨x,List.mem_append_right _ hx,le_rfl,le_rfl⟩)))
  simp only [ranges,writes,RU,uMem,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false,
    or_imp,forall_and,forall_eq,exists_eq_or_imp,exists_eq_left,stk,MS_STATE,UB,ADDR_UB,sp]
  omega

theorem root (hu : 4 ≤ u) (hu' : u < 7) : ∃ β l r, ftsShape u = .join β (mTop 4) l r := by
  interval_cases u <;> exact ⟨_,_,_,rfl⟩

/-- The signer retry loop between the entry at word 48 and the common
return at word 346. The block allowance uses the guarded weights. -/
def Body : Prop :=
  ∀ {T : Tab} {u pos tr lf cr rowAddr β : Nat} {l r : Tr} {s t : MachineState}
    {tops : List (Node × Node)} {ds : List Nat},
    SearchReady T ⟨0,tr,lf,cr,rowAddr⟩ u pos tops ds s t → tr < 2 ^ 64 → T.hp = 0xb0000 →
    ftsShape u = .join β (mTop 4) l r →
    Amt emuSignImage t (fullUP (upCtx (ftsCtx pos tops ds) (u+2) 0 tr lf)
      (accU (skipOK 0) 0 cr) (.join β (mTop 4) l r) (u+2)) (costF T l r)
      fun v y _ m => FinF T u cr t v y ∧ m ≤ fCost u

theorem wrap {U : Up} {K : Nat} {op : OracleComp HashSpec (Option ((VT × VT) × BitVec 256))}
    (h : SearchReady T U u pos tops ds s t)
    (run : Amt emuSignImage t op K fun v y _ m => FinF T u cr t v y ∧ m ≤ fCost u) :
    Amt emuSignImage s op (105506 + (K + 17)) fun v y _ m =>
      Ret s v callerClob (ranges s T) ∧ m ≤ fCost u ∧ result v (W T.hp) u cr y := by
  refine Amt.steps (k1 := 105506) (K := K + 17) h.step.run.toSteps h.nIn h.nIn ?_
  rw [← bind_pure op]
  refine Amt.bind run (Nat.le_add_right _ _) ?_
  rintro v y κ m hκ ⟨fin,calls⟩
  have ht := h.gu.ok
  have f := ht.F
  have hp := ht.hp
  have ub0 : UB = 0x4900 := rfl
  have b : RETRY_END ≤ srTabHi := by decide
  have a : 0x110000 ≤ srTabHi := by decide
  have high : 0x740000 ≤ T.F := le_trans (by decide : 0x740000 ≤ 0xfe0000 + 48) h.gu.F
  have sv := h.sav.out ht fin.mem (by
    simp only [writes,RU,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; omega)
  have regs : RegsPreserved (.x2 :: allClob) s v :=
    h.step.regs.trans fin.regs (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h)
  obtain ⟨w,z,ret,g,x10,keep⟩ := SavedEntry.retS natSite ht h.pre.sp sv fin.sp regs fin.pc
  refine (Amt.steps (k1 := 17) (K := 0) z.toSteps le_rfl le_rfl (Amt.pure ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
  exact ⟨⟨ret,g,fun a ha => (keep a).trans (frameF ht h.pre h.out fin.mem a ha)⟩,
    by omega,result.keep keep x10 fin.res⟩


end Entry

section Buckets

/-! ### Reusing the lazy buckets for guarded values -/

/-- The ordinary entry carries bits 0 through 127. The full value stays
in the oracle trace. Bucket membership uses at most 20 bits. -/
def lowNode (v : Node) : Node := BitVec.ofNat 129 (v.toNat % 2^128)
def lowEnt (e : PEnt) : PEnt := {e with v := lowNode e.v}

theorem low_toNat (v : Node) : (lowNode v).toNat = v.toNat % 2^128 := by
  rw [lowNode,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem low_zero (v : Node) : nodeHiBit (lowNode v) = 0 := by
  simp only [nodeHiBit,BitVec.getLsbD,low_toNat,Nat.testBit_eq_decide_div_mod_eq]
  rw [Nat.div_eq_of_lt (by omega : v.toNat % 2^128 < 2^128)]
  rfl

theorem low_limb (v : Node) : nodeLo0 (lowNode v) = nodeLo0 v ∧ nodeLo1 (lowNode v) = nodeLo1 v := by
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [nodeLo0,nodeLo1,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,low_toNat] <;> omega

theorem low_mod (v : Node) {b : Nat} (hb : b ≤ 128) :
    (lowNode v).toNat % 2^b = v.toNat % 2^b := by
  rw [low_toNat,Nat.mod_mod_of_dvd _ (pow_dvd_pow _ hb)]

theorem get_low (es : List PEnt) (j : Nat) :
    (es.map lowEnt).getD j default = lowEnt (es.getD j default) := by
  simp only [List.getD,List.getElem?_map]
  cases es[j]? <;> rfl

theorem low_newP (X Y : List PEnt) {b : Nat} (hb : b ≤ 128) (st : Nat) :
    newP b (X.map lowEnt) (Y.map lowEnt) st = newP b X Y st := by
  unfold newP
  simp only [List.length_map,List.getElem?_map,get_low]
  split
  · cases X[st/2]? <;> simp only [Option.map,lowEnt,agree,low_mod _ hb]
  · cases Y[st/2]? <;> simp only [Option.map,lowEnt,agree,low_mod _ hb]

variable {T : Tab} {s t : MachineState} {i j k eb rd : Nat} {e : PEnt} {es : List PEnt}

structure Saved (s : MachineState) (i j : Nat) (e : PEnt) : Prop where
  bound : j < 32
  bit : s.getMem (W (slot i j + 24)) = W (nodeHiBit e.v)
  mid : NodeAt s (W (slot i j)) e.mid

theorem Saved.entry (h : Saved s i j e) (l : EntAt s eb j (lowEnt e)) : Entry s eb i j e :=
  ⟨l.1.1.trans (low_limb _).1,l.1.2.1.trans (low_limb _).2,h.bit,h.mid⟩

theorem Saved.child (h : Saved s i j e) (l : EntAt s eb j (lowEnt e)) (al : eb % 8 = 0)
    (hi : eb + 24*j + 16 ≤ 0x640000) : Child s (eb+24*j) i j e.v :=
  ⟨h.bound,by omega,hi,(h.entry l).low,(h.entry l).high,h.bit⟩

theorem low_regs (lo : s.getReg .x10 = nodeLo0 e.v) (hi : s.getReg .x11 = nodeLo1 e.v)
    (pair : s.getReg .x12 = linkPair e.li e.ri) (l : e.li < 2^16) (r : e.ri < 2^16) :
    ERegs s (lowEnt e) :=
  ⟨lo.trans (low_limb _).1.symm,hi.trans (low_limb _).2.symm,low_zero _,pair,l,r⟩

def Slots (s : MachineState) (i : Nat) (es : List PEnt) : Prop :=
  ∀ j < es.length, Saved s i j (es.getD j default)

theorem Slots.snoc (h : Slots s i es) (last : Saved s i es.length e) : Slots s i (es ++ [e]) := by
  intro j hj
  simp only [List.length_append,List.length_singleton] at hj
  by_cases lt : j < es.length
  · simpa only [List.getD,List.getElem?_append_left lt] using h j lt
  have eq : j = es.length := by omega
  subst j
  simpa [List.getD,List.getElem?_append_right] using last

theorem Saved.frame (h : Saved s i j e)
    (keep : ∀ a, slot i j ≤ a → a < slot i j+32 → t.getMem (W a) = s.getMem (W a)) :
    Saved t i j e := by
  obtain ⟨n,b,x,y,z⟩ := h
  simp only [W,ad8] at y z
  exact ⟨n,(keep _ (by omega) (by omega)).trans b,(keep _ (by omega) (by omega)).trans x,
    by rw [W,ad8]; exact (keep _ (by omega) (by omega)).trans y,
    by rw [W,ad8]; exact (keep _ (by omega) (by omega)).trans z⟩

theorem Slots.frame (h : Slots s i es) (hi : i < 512)
    (keep : ∀ a, 0x640000 ≤ a → a < 0x730000 → t.getMem (W a) = s.getMem (W a)) :
    Slots t i es := by
  intro j hj
  have b := slot_room hi (h j hj).bound
  exact (h j hj).frame fun a ha hb => keep _ (by omega) (by omega)

theorem Slots.child (h : Slots s i es) (ht : TabOK T) (hi : T.Nd i)
    (n : NodeL T s i rd (es.map lowEnt)) (hj : j < es.length) :
    Child s (T.eb i+24*j) i j (es.getD j default).v := by
  have room := n.room
  rw [List.length_map] at room
  have ents := n.ents j (by simpa using hj)
  rw [get_low] at ents
  obtain ⟨_,al,_,up⟩ := ht.eb _ hi
  exact (h j hj).child ents al (by omega)

theorem Slots.append (h : Slots s i es) (hi : i < 512) (ht : TabOK T)
    (last : Produced T i es.length s t e.v e.mid) (hj : es.length < 32) :
    Slots t i (es ++ [e]) := by
  have f := ht.F
  have b : 0x730000 ≤ srTabHi := by decide
  refine Slots.snoc ?_ ⟨hj,last.bit,last.mid⟩
  intro j lt
  have sep := slot_sep (i := i) (k := i) (show j < 32 by omega) hj (by simp [lt.ne])
  have range := slot_room hi (h j lt).bound
  apply (h j lt).frame
  intro a ha hb
  exact out_at last.mem (by unfold MEMORY_BYTES; omega)
    (by simp only [stackWord,gArea,gBuf,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; omega)

theorem upper_val (n : NodeL T s i rd (es.map lowEnt)) (hj : j < es.length)
    (hk : 2 ≤ k) (good : Good k (es.getD j default).v (es.getD j default).mid) :
    Val s (T.eb i+24*j) (es.getD j default).v := by
  have ents := n.ents j (by simpa using hj)
  rw [get_low] at ents
  rw [Good, if_neg (by omega)] at good
  exact ⟨ents.1.1.trans (low_limb _).1,ents.1.2.1.trans (low_limb _).2,merkle_hiBit_zero good⟩

/-- The append and read execute unmodified. The queue is exactly the
one requested on the full values, and no saved slot is overwritten. -/
theorem put (ht : TabOK T)
    (tight : ∀ i, i < 2 * T.tip0 → ∀ a, Own T i a → a < RETRY_END)
    {p st n : Nat} {ds : List PEnt}
    (pc : s.pc = ad NAT_PC_ms_search 63) (env : Env T s) (h1 : 1 ≤ p) (h2 : p < T.tip0)
    (atS : AtS T s (2*p+st%2) es.length) (reg : ERegs s (lowEnt e))
    (room : es.length < T.room (2*p+st%2)) (len : es.length = st/2) (len' : ds.length = (st+1)/2)
    (a : NodeL T s (2*p+st%2) es.length (es.map lowEnt))
    (b : NodeL T s (2*p+(st+1)%2) ds.length (ds.map lowEnt))
    (count : s.getMem (W (Tab.sa p)) = W n) (step : s.getMem (W (Tab.sa p+8)) = W st) :
    ∃ t m k, m ≤ 130 ∧ k ≤ 130 ∧ Steps emuSignImage s m k t ∧ t.pc = ad NAT_PC_ms_search 48 ∧
      Env T t ∧ AtS T t p n ∧ NodeL T t (2*p+st%2) (es.length+1) ((es ++ [e]).map lowEnt) ∧
      t.getMem (W (Tab.sa p+8)) = W (st+1) ∧ WaitAt T t p (st+1)
        (if st%2 = 0 then newP (T.bt (2*p)) (es ++ [e]) ds st else newP (T.bt (2*p)) ds (es ++ [e]) st) ∧
      Same T (fun x => (Own T (2*p+st%2) x ∧ ¬ (Tab.sa (2*p+st%2)+8 ≤ x ∧ x < Tab.sa (2*p+st%2)+32)) ∨
        (Tab.sa p+8 ≤ x ∧ x < Tab.sa p+32)) s t ∧ Keep T s t ∧
      ∀ x, 0x640000 ≤ x → x < 0x740000 → t.getMem (W x) = s.getMem (W x) := by
  have sp := putS_spec (Z.signCode srAtU) ht (shared_append_spec srAtU.toSrShared ht)
    (shared_read_spec srAtU.toSrShared ht)
  obtain ⟨v,m,k,hm,hk,z,pv,ev,atV,A,B,q,same,keep⟩ := sp s p st n (lowEnt e)
    (es.map lowEnt) (ds.map lowEnt) pc env h1 h2 (by simpa using atS) reg
    (by simpa using room) (by simpa using len) (by simpa using len')
    (by simpa using a) (by simpa using b) count step
  rw [List.length_map] at A
  have hb : T.bt (2*p) ≤ 128 := ((ht.bt (2*p) ⟨by omega,by omega⟩).1).trans (by decide)
  have app : es.map lowEnt ++ [lowEnt e] = (es ++ [e]).map lowEnt := by simp
  rw [app] at A
  rw [app,low_newP _ _ hb,low_newP _ _ hb] at q
  refine ⟨v,m,k,hm,hk,z.toSteps,pv,ev,atV,A,B,q,same,keep,?_⟩
  intro x lo hi
  have := ht.tip0
  have := ht.F
  have h : ¬ Own T (2*p+st%2) x := fun own =>
    absurd (tight _ (by omega) x own) (by unfold RETRY_END; omega)
  exact same _ (by unfold MEMORY_BYTES; omega) (by unfold Scr; omega)
    (by unfold Tab.sa; simp only [h,false_and,false_or]; omega)

/-- The state in the ordinary search area, before the final twin test. -/
def lowTree : PSt → PSt
  | .tip es => .tip (es.map lowEnt)
  | .join es l r st q => .join (es.map lowEnt) (lowTree l) (lowTree r) st q

theorem low_es (st : PSt) : (lowTree st).es = st.es.map lowEnt := by cases st <;> rfl

theorem low_init : ∀ t : Tr, lowTree (PSt.init t) = PSt.init t
  | .tip _ => rfl
  | .join _ _ l r => by simp only [PSt.init,lowTree,low_init l,low_init r,List.map_nil]

def Extra (s : MachineState) (i k : Nat) (es : List PEnt) : Prop :=
  if k ≤ 1 then Slots s i es else ∀ e ∈ es, nodeHiBit e.v = 0

def Extras (s : MachineState) : Nat → Nat → PSt → Prop
  | i, k, .tip es => Extra s i k es
  | i, k, .join es l r _ _ => Extra s i k es ∧ Extras s (2*i) (k-1) l ∧ Extras s (2*i+1) (k-1) r

structure Stored (T : Tab) (s : MachineState) (t : Tr) (i k rd : Nat) (st : PSt) : Prop where
  lazy : LazyAt T s t i rd (lowTree st)
  extra : Extras s i k st

theorem initExtras (s : MachineState) : ∀ (t : Tr) (i k : Nat), Extras s i k (PSt.init t)
  | .tip _, _, _ => by simp [Extras,Extra,Slots,PSt.init]
  | .join _ _ l r, i, k => by
    refine ⟨?_,initExtras s l (2*i) (k-1),initExtras s r (2*i+1) (k-1)⟩
    simp [Extra,Slots]

theorem SearchReady.stored {U : Up} {u pos : Nat} {tops : List (Node × Node)} {ds : List Nat}
    (h : SearchReady T U u pos tops ds s t) :
    Stored T t (ftsShape u) 1 (u+2) 0 (PSt.init (ftsShape u)) :=
  ⟨by rw [low_init]; exact h.lazy,initExtras ..⟩

/-- Block accounting, including all chain steps even for repeated inputs. -/
def blocks : Nat → PSt → Nat
  | k, .tip es => es.length * ftsWeight k
  | k, .join es l r _ _ => es.length * ftsWeight k + blocks (k-1) l + blocks (k-1) r

theorem blocks_le : ∀ {t : Tr} {st : PSt} (k : Nat), Even t st → blocks k st ≤ t.lazyAt ftsWeight k
  | .tip _, .tip _, k, h => Nat.mul_le_mul_right _ h
  | .join _ _ _ _, .join .., k, h => by
    obtain ⟨le,_,_,hl,hr⟩ := h
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ le) (blocks_le (k-1) hl)) (blocks_le (k-1) hr)
  | .tip _, .join .., _, h => h.elim
  | .join .., .tip _, _, h => h.elim

def belowSlot (i a : Nat) : Prop :=
  ∃ j, Sub i j ∧ j < 512 ∧ slot j 0 ≤ a ∧ a < slot j 0 + 1024

structure Progress (T : Tab) (i : Nat) (s t : MachineState) : Prop where
  env : Env T t
  keep : Keep T s t
  same : Same T (fun a => SubO T i a ∨ belowSlot i a) s t

def NextResult (T : Tab) (t : Tr) (i k : Nat) (st : PSt) (s v : MachineState)
    (y : Bool × PSt) (κ m : Nat) : Prop :=
  Progress T i s v ∧ Even t y.2 ∧ have' st ≤ have' y.2 ∧ m + blocks k st = blocks k y.2 ∧
  if y.1 = true then κ + cP ≤ 512 * (have' y.2 - have' st) ∧
    ∃ st0 e, y.2 = push e st0 ∧ st0.es.length = st.es.length ∧ st.es.length < t.cap ∧
      v.pc = ad NAT_PC_ms_search 63 ∧ AtS T v i st.es.length ∧ ERegs v (lowEnt e) ∧ EOk e st0 ∧
      Stored T v t i k st.es.length st0 ∧ Extra v i k y.2.es
  else κ ≤ 512 * (have' y.2 - have' st) + fz t ∧ v.pc = ad NAT_PC_ms_search 116 ∧
    y.2.es.length = st.es.length ∧ Stored T v t i k st.es.length y.2

variable {x y : Node} {pos u : Nat} {tops : List (Node × Node)} {ds : List Nat}

theorem Produced.same (p : Produced T i j s t x y) :
    Same T (fun a => slot i j ≤ a ∧ a < slot i j+32) s t := by
  intro a ha scr slot
  exact out_at p.mem ha.le (by
    simp only [stackWord,gArea,gBuf,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    unfold Scr at scr
    omega)

theorem Produced.keep (p : Produced T i j s t x y) (hi : i < 512) (hj : j < 32) :
    Keep T s t := by
  have sm := slot_room hi hj
  refine ⟨p.regs.mono (by decide),fun a ha => p.mem a ?_⟩
  have h1 := ha (0x1000,0x1060) (by simp)
  have h2 := ha (0x110000,srTabHi) (by simp)
  have h3 := ha (T.F+112,T.F+144) (by simp)
  simp only [stackWord,gArea,gBuf,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  dsimp only at h1 h2 h3
  omega

theorem Produced.env (p : Produced T i j s t x y) (ht : TabOK T) (E : Env T s)
    (hi : i < 512) (hj : j < 32) : Env T t := by
  have sm := slot_room hi hj
  exact Z.Env.frameP ht E (fun r hr => p.regs r (by revert r; decide))
    (fun a ha scr lim => p.same a ha scr (by omega))

theorem Produced.atS {n : Nat} (p : Produced T i j s t x y) (a : AtS T s i n) : AtS T t i n :=
  ⟨⟨(p.regs _ (by decide)).trans a.1.1,(p.regs _ (by decide)).trans a.1.2⟩,
    (p.regs _ (by decide)).trans a.2.1,(p.regs _ (by decide)).trans a.2.2⟩

theorem nextTip (tbl : Table T u pos) (ht : TabOK T)
    (tight : ∀ i, i < 2 * T.tip0 → ∀ a, Own T i a → a < RETRY_END)
    (lo : T.tip0 ≤ i) (hi : i < 2*T.tip0) (tr lf : Nat) (stg : Staging T tops ds s)
    (pc : s.pc = ad NAT_PC_ms_search 42) (E : Env T s) (a : AtN T s i)
    (st : PSt) (h : Stored T s (.tip T.R) i 0 st.es.length st) (ev : Even (.tip T.R) st) :
    Amt emuSignImage s (nextP (upCtx (ftsCtx pos tops ds) (u+2) 0 tr lf) (.tip T.R) 0 (i-T.tip0) st)
      (512 * (most (.tip T.R) - have' st) + fz (.tip T.R)) (NextResult T (.tip T.R) i 0 st s) := by
  cases st with
  | join => exact ev.elim
  | tip es =>
  have code := Z.signCode srAtU
  have sm := tbl.small
  have hi' : i < 512 := by omega
  have nd : T.Nd i := ⟨by omega,hi⟩
  have n : NodeL T s i es.length (es.map lowEnt) := h.lazy.1
  have slots : Slots s i es := h.extra
  have hl : es.length ≤ T.R := ev
  have cnt := n.cnt
  rw [List.length_map] at cnt
  obtain ⟨v,a1,p1,e1,r1,k1,m1⟩ := ask_blk code ht pc E hi a cnt
  rw [if_pos lo] at p1
  obtain ⟨w,a2,p2,e2,r2,k2,m2⟩ := tip_blk code ht p1 e1 r1 hl
  have mw : ∀ a, w.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have kw := (Keep.of_eq (T := T) k1 m1).trans (Keep.of_eq k2 m2)
  rw [nextP]
  by_cases lt : es.length < T.R
  · rw [if_pos lt]
    rw [if_neg (by omega)] at p2
    obtain ⟨z,a3,p3,l3,k3,m3⟩ := callM code 62 396 0x538000ef#32 _ rfl rfl (by decide) w p2
    have mz : ∀ a, z.getMem a = s.getMem a := fun a => (m3 a).trans (mw a)
    have ez := Env.keepZ e2 (k3.mono (by decide)) m3
    have az : AtS T z i es.length := ⟨⟨(k3 _ (by decide)).trans r2.1.1,(k3 _ (by decide)).trans r2.1.2⟩,
      (k3 _ (by decide)).trans r2.2.1,(k3 _ (by decide)).trans r2.2.2⟩
    have q := tipAt tbl ht ez (stg.frame sm.2.1 (fun _ _ => mz _)) p3 az.1 az.2.2 lt lo hi tr lf
    refine (Amt.steps (k1 := 6) (K := 322) ((a1.trans a2).trans a3).toSteps (by omega) (by omega)
      (Amt.bind q le_rfl ?_)).mono (by simp only [most,have',fz]; omega) (fun _ _ _ _ _ h => h)
    rintro t e κ m hκ ⟨rfl,p,hL,hR⟩
    have len : es.length < 32 := by rw [tbl.nonces] at lt; omega
    have same := p.same
    have full := Slots.append (slots.frame hi' (fun _ _ _ => mz _)) hi' ht p len
    have nt : NodeL T t i es.length (es.map lowEnt) := by
      apply NodeL.frameZ nd _ n
      intro a own
      have := tight i hi a own
      have := slot_room hi' len
      exact (same.own ht hi own (by unfold RETRY_END at *; omega)).trans (mz _)
    have inv : Progress T i s t := by
      refine ⟨p.env ht ez hi' len,(kw.trans (Keep.of_eq (k3.mono (by decide)) m3)).trans
        (p.keep hi' len),Same.trans (Same.of_eq mz) (same.mono ?_)⟩
      intro a ha
      exact Or.inr ⟨i,Sub.reflZ i,hi',by unfold slot at *; omega,by unfold slot at *; omega⟩
    refine Amt.pure ⟨inv,by simpa [Even] using lt,by simp [have'],?_,?_⟩
    · simp [blocks,Nat.add_mul,Nat.add_comm]
    simp only [if_true]
    refine ⟨by simp only [have',List.length_append,List.length_singleton,cP]; omega,
      .tip es,e,rfl,rfl,lt,?_,p.atS az,low_regs p.low p.high ?_ (by omega) (by omega),
      ⟨hL,hR⟩,⟨⟨nt,h.lazy.2⟩,?_⟩,full⟩
    · rw [p.pc,l3]; exact adEven natSite.pro 63
    · rw [hL,hR]; exact p.zero
    · intro j hj
      simpa only [List.getD,List.getElem?_append_left hj] using
        full j (by simp; omega)
  · rw [if_neg lt]
    rw [if_pos (by omega)] at p2
    refine (Amt.steps (k1 := 5) (K := 0) (a1.trans a2).toSteps le_rfl le_rfl (Amt.pure ?_)).mono
      (by simp only [fz]; omega) (fun _ _ _ _ _ h => h)
    refine ⟨⟨e2,kw,Same.of_eq mw⟩,ev,le_rfl,by simp,?_⟩
    simp only [Bool.false_eq_true,if_false]
    exact ⟨by simp [fz],p2,trivial,⟨⟨NodeL.frameZ nd (fun _ _ => mw _) n,h.lazy.2⟩,
      slots.frame hi' (fun _ _ _ => mw _)⟩⟩

abbrev changed (i j k a : Nat) := k = 1 ∧ slot i j ≤ a ∧ a < slot i j+32

structure JoinDone (T : Tab) (i j k : Nat) (s t : MachineState) (e : PEnt) : Prop where
  pc : t.pc = s.getReg .x1 &&& ~~~1#64
  lo : t.getReg .x10 = nodeLo0 e.v
  hi : t.getReg .x11 = nodeLo1 e.v
  post : if k = 1 then Saved t i j e else nodeHiBit e.v = 0
  regs : RegsPreserved hCl s t
  mem : ∀ a < MEMORY_BYTES, ¬ (0x1000 ≤ a ∧ a < 0x1060 ∨ T.F+120 ≤ a ∧ a < T.F+128) →
    ¬ changed i j k a → t.getMem (W a) = s.getMem (W a)
  keep : Keep T s t

theorem doneJoin (out : JoinResult T i j k s t e) (hi : i < 512) (hj : k = 1 → j < 32) :
    JoinDone T i j k s t e := by
  unfold JoinResult at out
  by_cases one : k = 1
  · rw [if_pos one] at out
    refine ⟨out.pc,out.low,out.high,by rw [if_pos one]; exact ⟨hj one,out.bit,out.mid⟩,
      out.regs,?_,out.keep hi (hj one)⟩
    intro a ha scr ch
    exact out_at out.mem ha.le (by
      simp only [stackWord,gArea,gBuf,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
      unfold changed at ch; omega)
  rw [if_neg one] at out
  have p := out.1
  refine ⟨p.pc,p.low,p.high,by rw [if_neg one]; exact p.bit,p.regs,?_,p.regs.mono (by decide),?_⟩
  · intro a ha scr _
    exact out_at p.mem ha.le (by
      simp only [stackWord,gBuf,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; omega)
  intro a ha
  have h1 := ha (0x1000,0x1060) (by simp)
  have h3 := ha (T.F+112,T.F+144) (by simp)
  dsimp only at h1 h3
  exact p.mem a (by simp only [stackWord,gBuf,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; omega)

theorem exitJoin (ht : TabOK T) (E : Env T s) (ra : s.getReg .x1 = ad NAT_PC_ms_search 598)
    (link : s.getMem (W (T.F+136)) = ad NAT_PC_ms_search 60)
    (pair : s.getMem (W (T.F+128)) = linkPair e.li e.ri)
    (l : e.li < 2^16) (r : e.ri < 2^16) (hi : i < 512)
    (p : JoinDone T i j k s t e) :
    ∃ v, Run emuSignImage t v 4 ∧ v.pc = ad NAT_PC_ms_search 63 ∧ ERegs v (lowEnt e) ∧
      RegsPreserved [.x1,.x12] t v ∧ ∀ a, v.getMem a = t.getMem a := by
  have hb := Z.signCode srAtU
  have F := ht.F
  have sm : ∀ a, T.F+128 ≤ a → a < T.F+144 → t.getMem (W a) = s.getMem (W a) := by
    intro a ha hb
    refine p.mem a (by omega) (by omega) ?_
    rintro ⟨one,lo,up⟩
    have post := p.post
    rw [if_pos one] at post
    have := slot_room hi post.bound
    omega
  have pt := p.pc
  rw [ra,adEven natSite.pro] at pt
  obtain ⟨w,⟨_,_,n,c,z⟩,pw,_,x12,g,m⟩ := shared_next_end hb.toSrShared ht t _ pt
    ((p.regs _ (by decide)).trans E.sp) ((sm _ (by omega) (by omega)).trans link)
  rw [adEven natSite.pro] at pw
  have c60 := hb.search.sub 60 1
  rw [show ((CODE_ms_search.take 101).drop 60).take 1 = (CODE_ms_search.drop 60).take 1 by decide] at c60
  have z' := symRun_safe_reloc lpB rfl c60 w pw trivial
  have eq : lpB.res.pc.eval w + (NAT_PC_ms_search + W (4*60) - 0x1000#64) = ad NAT_PC_ms_search 63 := by
    dsimp only [lpB.res,ShrincsGolfCandidate.M167_2832.Machine.Rv.E.eval]; exact bv_reloc_off _ _ _ _ rfl
  rw [eq] at z'
  refine ⟨_,⟨_,_,by simp only [lpB.res]; omega,by simp only [lpB.res]; omega,z.trans z'⟩,rfl,
    low_regs ?_ ?_ ?_ l r,?_,?_⟩
  · exact (g _ (by decide)).trans p.lo
  · exact (g _ (by decide)).trans p.hi
  · exact x12.trans ((sm _ (by omega) (by omega)).trans pair)
  · intro r hr
    exact (SymState.regsPreserved (st := lpB.res.st) (clob := []) rfl w _ r (by simp)).trans (g r hr)
  · exact m

theorem JoinDone.localMem (p : JoinDone T i j k s t e) (ht : TabOK T)
    (hi : i < 512) : ∀ a, 0x110000 ≤ a → a < 0x640000 → t.getMem (W a) = s.getMem (W a) := by
  intro a lo up
  have := ht.F
  refine p.mem a (by omega) (by omega) ?_
  rintro ⟨one,lo',_⟩
  have post := p.post
  rw [if_pos one] at post
  have := slot_room hi post.bound
  omega

theorem joinArgs {d a b : Nat} {l r : PSt} {p : Nat × Nat}
    (ht : TabOK T) (hi : T.Nd i) (h2 : i < T.tip0) (bd : T.tip0 ≤ 256)
    (mem : Same T (fun x => Tab.sa i+24 ≤ x ∧ x < Tab.sa i+32) s t)
    (L : NodeL T s (2*i) a (l.es.map lowEnt)) (R : NodeL T s (2*i+1) b (r.es.map lowEnt))
    (le : Extra s (2*i) (k-1) l.es) (re : Extra s (2*i+1) (k-1) r.es)
    (p1 : p.1 < l.es.length) (p2 : p.2 < r.es.length)
    (node : d = 2*i ∨ d = 2*i+1) :
    let j := if d = 2*i then p.1 else p.2
    let x := if d = 2*i then l.at' p.1 else r.at' p.2
    let ptr := T.eb d + 24*j
    (ptr % 8 = 0 ∧ ptr+16 ≤ T.F) ∧ (k ≤ 2 → Child t ptr d j x) ∧ (3 ≤ k → Val t ptr x) := by
  have i2 := hi.1
  have nd : T.Nd d := ⟨by omega,by omega⟩
  have aux : ∀ {es : List PEnt} {rd j : Nat}, NodeL T s d rd (es.map lowEnt) →
      Extra s d (k-1) es → j < es.length →
      let ptr := T.eb d + 24*j
      (ptr % 8 = 0 ∧ ptr+16 ≤ T.F) ∧ (k ≤ 2 → Child t ptr d j (es.getD j default).v) ∧
        (3 ≤ k → Val t ptr (es.getD j default).v) := by
    intro es rd j n ex lt
    have room := n.room
    rw [List.length_map] at room
    have ent := n.ents j (by simpa using lt)
    rw [get_low] at ent
    obtain ⟨_,al,lo,up⟩ := ht.eb _ nd
    have := ht.F
    have := ht.tip0
    have hs : Tab.sa i+32 ≤ 0x190000 := by unfold Tab.sa; omega
    have m : ∀ x, 0x190000 ≤ x → x < 0x730000 → t.getMem (W x) = s.getMem (W x) :=
      fun x lo up => mem x (by omega) (by unfold Scr; omega) (by omega)
    have x0 := (m (T.eb d+24*j) (by omega) (by omega)).trans (ent.1.1.trans (low_limb _).1)
    have x1 := (m (T.eb d+24*j+8) (by omega) (by omega)).trans (ent.1.2.1.trans (low_limb _).2)
    refine ⟨⟨by omega,by omega⟩,?_,?_⟩
    · intro small
      rw [Extra,if_pos (by omega)] at ex
      have z := ex j lt
      have bound := slot_room (i := d) (by omega) z.bound
      exact ⟨z.bound,by omega,by omega,x0,x1,(m _ (by omega) (by omega)).trans z.bit⟩
    · intro large
      rw [Extra,if_neg (by omega)] at ex
      exact ⟨x0,x1,ex _ (getD_mem lt)⟩
  rcases node with rfl | rfl
  · simpa only [if_true,PSt.at'] using aux L le p1
  · simpa only [if_neg (by omega : 2*i+1 ≠ 2*i),PSt.at'] using aux R re p2

def pairWrites (i j k a : Nat) := (Tab.sa i+24 ≤ a ∧ a < Tab.sa i+32) ∨ changed i j k a

set_option maxHeartbeats 1600000 in
theorem pairF (tbl : Table T u pos) (ht : TabOK T)
    {d x n st a b : Nat} {l r : PSt} {p : Nat × Nat} {q : List (Nat × Nat)}
    (tr lf : Nat) (stg : Staging T tops ds s)
    (pc : s.pc = ad NAT_PC_ms_search 56) (env : Env T s)
    (hi : T.Nd i) (h2 : i < T.tip0) (hat : AtS T s i n) (hn : n < T.cap i)
    (dd : 1 ≤ d) (dk : d+k = u+2) (hk : 1 ≤ k) (hx : x < 2^d) (idx : i = 2^d+x)
    (hst : s.getMem (W (Tab.sa i+8)) = W st) (hw : WaitAt T s i st (p :: q))
    (L : NodeL T s (2*i) a (l.es.map lowEnt)) (R : NodeL T s (2*i+1) b (r.es.map lowEnt))
    (le : Extra s (2*i) (k-1) l.es) (re : Extra s (2*i+1) (k-1) r.es)
    (p1 : p.1 < l.es.length) (p2 : p.2 < r.es.length)
    (hq : ∀ a ∈ q, a.1 < l.es.length ∧ a.2 < r.es.length) :
    Amt emuSignImage s (askP (upCtx (ftsCtx pos tops ds) (u+2) 0 tr lf) k x l r p) 343 fun t e _ m =>
      m = ftsWeight k ∧ t.pc = ad NAT_PC_ms_search 63 ∧ Env T t ∧ AtS T t i n ∧ ERegs t (lowEnt e) ∧
      e.li = p.1 ∧ e.ri = p.2 ∧ WaitAt T t i st q ∧ Same T (pairWrites i n k) s t ∧ Keep T s t ∧
      (if k = 1 then Saved t i n e else nodeHiBit e.v = 0) := by
  have sm := tbl.small
  have bd := sm.2.1
  have F := ht.F
  have hi' : i < 512 := by omega
  have hsa : Tab.sa i + 32 ≤ 0x190000 ∧ 0x110000 ≤ Tab.sa i := by unfold Tab.sa; omega
  have i2 := hi.1
  have nl : T.Nd (2*i) := ⟨by omega,by omega⟩
  have nr : T.Nd (2*i+1) := ⟨by omega,by omega⟩
  have cl := ht.cap _ nl
  have cr := ht.cap _ nr
  have el := ht.eb _ nl
  have er := ht.eb _ nr
  have ll := L.room
  have lr := R.room
  rw [List.length_map] at ll lr
  have code := Z.signCode srAtU
  obtain ⟨z,_,_,len,cyc,big,pz,ra,a10,a11,wait,f1,f2,g,mem,same,ez⟩ :=
    pairEnter code ht (shared_pair_spec code.toSrShared ht) (next_q code.toSrShared ht)
      pc env hi h2 hat hst hw (by omega) (by omega)
  have stgz := stg.frame (t := z) bd (fun a ha =>
    same _ (by unfold MEMORY_BYTES; omega) (by unfold Scr; omega) (by omega))
  have az : AtS T z i n := ⟨⟨(g _ (by decide)).trans hat.1.1,(g _ (by decide)).trans hat.1.2⟩,
    (g _ (by decide)).trans hat.2.1,(g _ (by decide)).trans hat.2.2⟩
  have left := joinArgs ht hi h2 bd same L R le re p1 p2 (Or.inl rfl : 2*i = 2*i ∨ 2*i = 2*i+1)
  have right := joinArgs ht hi h2 bd same L R le re p1 p2 (Or.inr rfl : 2*i+1 = 2*i ∨ 2*i+1 = 2*i+1)
  simp only [if_true,if_neg (by omega : 2*i+1 ≠ 2*i)] at left right
  have run := joinAt tbl ht ez stgz pz az.1 az.2.2 hn dd dk hk hx idx a10 a11 left.1 right.1 f1 l r
    (fun h => ⟨left.2.1 h,right.2.1 h⟩) (fun h => ⟨left.2.2 h,right.2.2 h⟩) tr lf
  have bound : k = 1 → n < 32 := by
    intro one
    have d' : d = u+1 := by omega
    rw [d'] at idx
    have tip := tbl.tips
    rw [pow_succ] at tip
    have := tbl.half i (by omega) h2
    omega
  have ke : Keep T s z := by
    refine ⟨g.mono (by decide),fun a ha => mem a ?_⟩
    have h1 := ha (0x110000,srTabHi) (by simp)
    have h2 := ha (T.F+112,T.F+144) (by simp)
    dsimp only at h1 h2
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; omega
  refine Amt.steps (k1 := 47) (K := 296) big.toSteps len cyc ?_
  rw [← bind_pure (askP _ _ _ _ _ _)]
  refine Amt.bind run (by decide) ?_
  rintro t e κ m hκ ⟨rfl,out,hL,hR⟩
  have jd := doneJoin out hi' bound
  obtain ⟨v,⟨_,_,n7,c7,z7⟩,pv,reg,g7,m7⟩ := exitJoin ht ez ra f2 (by rw [hL,hR]; exact f1)
    (by omega) (by omega) hi' jd
  have kv := (ke.trans jd.keep).trans (Keep.of_eq (g7.mono (by decide)) m7)
  have rg : ∀ r ∈ [Reg.x2,.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25], v.getReg r = s.getReg r :=
    fun r hr => (g7 _ (by revert r; decide)).trans ((jd.regs _ (by revert r; decide)).trans (g _ (by revert r; decide)))
  have eq : Same T (pairWrites i n k) s v := by
    intro a ha scr ch
    exact (m7 _).trans ((jd.mem _ ha (by unfold Scr at scr; omega) (fun h => ch (Or.inr h))).trans
      (same _ ha scr (fun h => ch (Or.inl h))))
  have loc : ∀ a, 0x110000 ≤ a → a < 0x640000 → v.getMem (W a) = z.getMem (W a) :=
    fun a lo up => (m7 _).trans (jd.localMem ht hi' _ lo up)
  refine (Amt.steps (k1 := 4) (K := 0) z7.toSteps (by omega) c7 (Amt.pure ?_)).mono
    (by omega) (fun _ _ _ _ _ h => h)
  refine ⟨by omega,pv,Z.Env.frameP ht env (fun r hr => rg r (by revert r; decide)) ?_,
    ⟨⟨(rg _ (by decide)).trans hat.1.1,(rg _ (by decide)).trans hat.1.2⟩,
      (rg _ (by decide)).trans hat.2.1,(rg _ (by decide)).trans hat.2.2⟩,
    reg,hL,hR,?_,eq,kv,?_⟩
  · intro a ha scr limit
    refine eq _ ha scr ?_
    rintro (rng | ⟨one,lo,up⟩)
    · omega
    · have := slot_room hi' (bound one); omega
  · exact wait.frameZ hq
      (fun a lo up => loc _ (by omega) (by omega)) (fun j hj => loc _ (by omega) (by omega))
      (fun j hj => loc _ (by omega) (by omega))
  · have post := jd.post
    split at post <;> rename_i h
    · rw [if_pos h]; exact post.frame (fun _ _ _ => m7 _)
    · rw [if_neg h]; exact post

end Buckets

/-! ### Preserving sibling trees and openings -/

variable {T : Tab} {s v : MachineState} {i j k rd : Nat} {es : List PEnt} {st : PSt} {t : Tr}

theorem Extra.frame (h : Extra s i k es)
    (keep : ∀ a, slot i 0 ≤ a → a < slot i 0+1024 → v.getMem (W a) = s.getMem (W a)) :
    Extra v i k es := by
  unfold Extra at *
  split at h <;> rename_i hh
  · rw [if_pos hh]
    intro j hj
    have := (h j hj).bound
    exact (h j hj).frame fun a ha hb => keep _ (by unfold slot at *; omega) (by unfold slot at *; omega)
  rw [if_neg hh]; exact h

theorem Stored.node (h : Stored T s t i k rd st) (hi : i ≠ 1) :
    NodeL T s i rd (st.es.map lowEnt) ∧ Extra s i k st.es := by
  have n := h.lazy.nodeZ hi
  rw [low_es] at n
  refine ⟨n,?_⟩
  cases st with
  | tip => exact h.extra
  | join => exact h.extra.1

theorem Stored.frame (ht : TabOK T) (bd : T.tip0 ≤ 256) :
    ∀ {t : Tr} {i rd k : Nat} {st : PSt}, TopE.Sits T t i → 1 ≤ i →
      (∀ j, Sub i j → j < 2*T.tip0 → ∀ a, Own T j a → v.getMem (W a) = s.getMem (W a)) →
      (∀ a, belowSlot i a → v.getMem (W a) = s.getMem (W a)) →
      Stored T s t i k rd st → Stored T v t i k rd st
  | .tip _, i, _, k, .tip es, f, _, hm, hs, h => by
    have hi := f.2.1
    have := f.1
    have := ht.tip0
    have ex : Extra s i k es := h.extra
    exact ⟨⟨NodeL.frameZ ⟨by omega,hi⟩ (hm i (Sub.reflZ i) hi) h.lazy.1,h.lazy.2⟩,
      ex.frame (fun a l r => hs a ⟨i,Sub.reflZ _,by omega,l,r⟩)⟩
  | .join b n tl tr, i, rd, k, .join es l r st q, f, hi, hm, hs, h => by
    obtain ⟨_,f2,_,_,_,fl,fr⟩ := f
    have g := hm i (Sub.reflZ i) (by omega)
    have hl : Stored T s tl (2*i) (k-1) (min ((st+1)/2) (lowTree l).es.length) l :=
      ⟨h.lazy.2.2.2.2.2.1,h.extra.2.1⟩
    have hr : Stored T s tr (2*i+1) (k-1) (min (st/2) (lowTree r).es.length) r :=
      ⟨h.lazy.2.2.2.2.2.2,h.extra.2.2⟩
    have sz : ∀ e < 2, ∀ a, belowSlot (2*i+e) a → v.getMem (W a) = s.getMem (W a) := by
      rintro e he a ⟨j,sj,hj,h⟩
      exact hs a ⟨j,Sub.upZ he sj,hj,h⟩
    have left := Stored.frame ht bd fl (by omega)
      (fun j hj => hm j (Sub.upZ (e := 0) (by omega) hj)) (sz 0 (by decide)) hl
    have right := Stored.frame ht bd fr (by omega)
      (fun j hj => hm j (Sub.upZ (e := 1) (by omega) hj)) (sz 1 (by decide)) hr
    have ex : Extra s i k es := h.extra.1
    obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := h.lazy
    have n6 := h6.nodeZ (by omega)
    have n7 := h7.nodeZ (by omega)
    refine ⟨⟨fun ne => (h1 ne).frameZ ⟨by omega,by omega⟩ g,
      (g _ (Or.inl ⟨by omega,by omega⟩)).trans h2,
      h3.frameZ h5 (fun a l r => g a (Or.inl ⟨by omega,by omega⟩)) ?_ ?_,h4,h5,left.lazy,right.lazy⟩,
      ex.frame (fun a l r => hs a ⟨i,Sub.reflZ _,by omega,l,r⟩),left.extra,right.extra⟩
    · exact fun j hj => hm (2*i) (Sub.upZ (e := 0) (by omega) (Sub.reflZ _)) (by omega) _
        (Or.inr ⟨⟨by omega,by omega⟩,Or.inl ⟨by omega,by have := n6.room; omega⟩⟩)
    · exact fun j hj => hm (2*i+1) (Sub.upZ (e := 1) (by omega) (Sub.reflZ _)) (by omega) _
        (Or.inr ⟨⟨by omega,by omega⟩,Or.inl ⟨by omega,by have := n7.room; omega⟩⟩)
  | .tip _, _, _, _, .join .., _, _, _, _, h => h.lazy.elim
  | .join .., _, _, _, .tip _, _, _, _, _, h => h.lazy.elim

/-- The append operation updates the node and leaves the child subtrees
in place. In particular their saved openings remain attached to them. -/
theorem Stored.afterPut (ht : TabOK T) (bd : T.tip0 ≤ 256)
    (f : TopE.Sits T t i) (hi : 2 ≤ i)
    (h : Stored T s t i k st.es.length st)
    {e : PEnt} (he : EOk e st) (hc : st.es.length < t.cap)
    (hN : NodeL T v i (st.es.length+1) ((st.es ++ [e]).map lowEnt))
    (ex : Extra s i k (st.es ++ [e]))
    (hw : ∀ a, Tab.sa i+8 ≤ a → a < Tab.sa i+32 → v.getMem (W a) = s.getMem (W a))
    (hm : ∀ j, Sub i j → j ≠ i → j < 2*T.tip0 → ∀ a, Own T j a → v.getMem (W a) = s.getMem (W a))
    (hs : ∀ a, 0x640000 ≤ a → a < 0x730000 → v.getMem (W a) = s.getMem (W a)) :
    Stored T v t i k (st.es.length+1) (push e st) := by
  have sm : i < 512 := by
    cases t with
    | tip => have := f.2.1; omega
    | join => have := f.2.1; omega
  have ex' := ex.frame (v := v) (fun a l r => hs _ (by unfold slot at *; omega) (by unfold slot at *; omega))
  cases t with
  | tip r =>
    cases st with
    | join => exact h.lazy.elim
    | tip es =>
      refine ⟨⟨hN, by simpa [PSt.es,Tr.cap] using hc,?_⟩,ex'⟩
      intro y hy
      rw [List.map_append,List.map_singleton] at hy
      rcases List.mem_append.mp hy with hy | hy
      · exact h.lazy.2.2 y hy
      rw [List.mem_singleton.mp hy]; exact he
  | join β n tl tr =>
    cases st with
    | tip => exact h.lazy.elim
    | join es l r st q =>
      obtain ⟨_,f2,_,_,_,fl,fr⟩ := f
      have sl : ∀ j, Sub (2*i) j → Sub i j ∧ j ≠ i := fun j hj =>
        ⟨Sub.upZ (e := 0) (by omega) hj,by have := hj.geZ; omega⟩
      have sr : ∀ j, Sub (2*i+1) j → Sub i j ∧ j ≠ i := fun j hj =>
        ⟨Sub.upZ (e := 1) (by omega) hj,by have := hj.geZ; omega⟩
      have lmem := fun j hj => hm j (sl j hj).1 (sl j hj).2
      have rmem := fun j hj => hm j (sr j hj).1 (sr j hj).2
      have srng : ∀ i a, belowSlot i a → v.getMem (W a) = s.getMem (W a) := by
        rintro i a ⟨j,_,hj,l,r⟩
        unfold slot at l r
        exact hs _ (by omega) (by omega)
      have hl : Stored T s tl (2*i) (k-1) (min ((st+1)/2) (lowTree l).es.length) l :=
        ⟨h.lazy.2.2.2.2.2.1,h.extra.2.1⟩
      have hr : Stored T s tr (2*i+1) (k-1) (min (st/2) (lowTree r).es.length) r :=
        ⟨h.lazy.2.2.2.2.2.2,h.extra.2.2⟩
      have left := Stored.frame ht bd fl (by omega) lmem (srng _) hl
      have right := Stored.frame ht bd fr (by omega) rmem (srng _) hr
      obtain ⟨_,h2,h3,h4,h5,h6,h7⟩ := h.lazy
      have n6 := h6.nodeZ (by omega)
      have n7 := h7.nodeZ (by omega)
      refine ⟨⟨fun _ => hN,(hw _ (by omega) (by omega)).trans h2,h3.frameZ h5 hw ?_ ?_,
        ?_,h5,left.lazy,right.lazy⟩,ex',left.extra,right.extra⟩
      · exact fun j hj => lmem _ (Sub.reflZ _) (by omega) _
          (Or.inr ⟨⟨by omega,by omega⟩,Or.inl ⟨by omega,by have := n6.room; omega⟩⟩)
      · exact fun j hj => rmem _ (Sub.reflZ _) (by omega) _
          (Or.inr ⟨⟨by omega,by omega⟩,Or.inl ⟨by omega,by have := n7.room; omega⟩⟩)
      · intro y hy
        rw [List.map_append,List.map_singleton] at hy
        rcases List.mem_append.mp hy with hy | hy
        · exact h4 y hy
        rw [List.mem_singleton.mp hy,low_es,low_es,List.length_map,List.length_map]
        exact he

theorem Progress.sibling (p : Progress T i s v) (ht : TabOK T) (bd : T.tip0 ≤ 256)
    (tight : ∀ i, i < 2 * T.tip0 → ∀ a, Own T i a → a < RETRY_END)
    (fi : 1 ≤ i) (fj : 1 ≤ j) (apart : ∀ d, Sub i d → Sub j d → False)
    (f : TopE.Sits T t j) (h : Stored T s t j k rd st) : Stored T v t j k rd st := by
  refine Stored.frame ht bd f fj ?_ ?_ h
  · intro d sj hd a own
    refine p.same.own ht hd own ?_
    rintro (sub | ⟨y,_,_,lo,_⟩)
    · exact SubO.not ht fi (fj.trans sj.geZ) hd own (fun si => apart _ si sj) sub
    · have ha := tight _ hd _ own
      unfold slot at lo
      unfold RETRY_END at ha
      omega
  · rintro a ⟨d,sj,hd,l,r⟩
    have := ht.F
    unfold slot at l r
    refine p.same a (by unfold MEMORY_BYTES; omega) (by unfold Scr; omega) ?_
    rintro (⟨y,_,hy,own⟩ | ⟨y,si,_,l',r'⟩)
    · have ha := tight _ hy _ own
      unfold RETRY_END at ha
      omega
    · unfold slot at l' r'
      have eq : d = y := by omega
      exact apart d (eq.symm ▸ si) sj

theorem Progress.staging {tops : List (Node × Node)} {ds : List Nat}
    (p : Progress T i s v) (ht : TabOK T) (bd : T.tip0 ≤ 256)
    (h : Staging T tops ds s) : Staging T tops ds v := by
  have := ht.F
  refine h.frame bd ?_
  intro a ha
  exact out_at p.keep.2 (by unfold MEMORY_BYTES; omega)
    (by simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; omega)

/-- Removing the waiting pair updates just the queue pointer and, for
a half, the fresh slot. The append will install its ordinary entry. -/
theorem Stored.afterPair (ht : TabOK T) (bd : T.tip0 ≤ 256)
    (tight : ∀ i, i < 2*T.tip0 → ∀ a, Own T i a → a < RETRY_END)
    {β n st : Nat} {tl tr : Tr} {l r : PSt} {p : Nat × Nat} {q : List (Nat × Nat)}
    {e : PEnt} (f : TopE.Sits T (.join β n tl tr) i) (hi : 2 ≤ i) (hk : 1 ≤ k)
    (h : Stored T s (.join β n tl tr) i k rd (.join es l r st (p :: q)))
    (wait : WaitAt T v i st q) (same : Same T (pairWrites i es.length k) s v)
    (post : if k = 1 then Saved v i es.length e else nodeHiBit e.v = 0) :
    Stored T v (.join β n tl tr) i k rd (.join es l r st q) ∧ Extra v i k (es ++ [e]) := by
  obtain ⟨_,f2,_,_,_,fl,fr⟩ := f
  have b : k = 1 → es.length < 32 := by intro one; rw [if_pos one] at post; exact post.bound
  have own : ∀ j, j < 2*T.tip0 → ∀ a, Own T j a → ¬ (Tab.sa i+24 ≤ a ∧ a < Tab.sa i+32) →
      v.getMem (W a) = s.getMem (W a) := by
    intro j hj a ha ne
    refine same.own ht hj ha ?_
    rintro (rng | ⟨_,lo,_⟩)
    · exact ne rng
    · have h' := tight _ hj _ ha
      unfold RETRY_END at h'; unfold slot at lo; omega
  have desc : ∀ j, i < j → j < 2*T.tip0 → ∀ a, Own T j a → v.getMem (W a) = s.getMem (W a) := by
    intro j lt hj a ha
    apply own _ hj _ ha
    intro rng
    exact lt.ne (ht.sep i j a (by omega) (by omega) (by omega) hj (Or.inl ⟨by omega,by omega⟩) ha)
  have f0 := ht.F
  have mem : ∀ j, i < j → ∀ a, belowSlot j a → v.getMem (W a) = s.getMem (W a) := by
    rintro j lt a ⟨d,sub,hd,lo,up⟩
    have := sub.geZ
    unfold slot at lo up
    refine same _ (by omega) (by unfold Scr; omega) ?_
    rintro (rng | ⟨one,x,y⟩)
    · unfold Tab.sa at rng; omega
    · have := b one; unfold slot at x y; omega
  have hl : Stored T s tl (2*i) (k-1) (min ((st+1)/2) (lowTree l).es.length) l :=
    ⟨h.lazy.2.2.2.2.2.1,h.extra.2.1⟩
  have hr : Stored T s tr (2*i+1) (k-1) (min (st/2) (lowTree r).es.length) r :=
    ⟨h.lazy.2.2.2.2.2.2,h.extra.2.2⟩
  have l' := Stored.frame ht bd fl (by omega)
    (fun j hj => desc j (by have := hj.geZ; omega)) (mem _ (by omega)) hl
  have r' := Stored.frame ht bd fr (by omega)
    (fun j hj => desc j (by have := hj.geZ; omega)) (mem _ (by omega)) hr
  have extras : Extra v i k es ∧ Extra v i k (es ++ [e]) := by
    have ex : Extra s i k es := h.extra.1
    by_cases one : k = 1
    · rw [if_pos one] at post
      simp only [Extra,if_pos (show k ≤ 1 by omega)] at ex ⊢
      have old : Slots v i es := by
        intro j lt
        apply (ex j lt).frame
        intro a lo up
        have := slot_room (i := i) (j := j) (by omega) (by have := post.bound; omega)
        refine same a (by omega) (by unfold Scr; omega) ?_
        rintro (rng | ⟨_,x,_⟩)
        · unfold Tab.sa at rng; omega
        · unfold slot at x up; omega
      exact ⟨old,old.snoc post⟩
    rw [if_neg one] at post
    simp only [Extra,if_neg (show ¬ k ≤ 1 by omega)] at ex ⊢
    refine ⟨ex,fun y hy => ?_⟩
    rcases List.mem_append.mp hy with hy | hy
    · exact ex _ hy
    rw [List.mem_singleton.mp hy]; exact post
  obtain ⟨h1,h2,_,h4,h5,_,_⟩ := h.lazy
  refine ⟨⟨⟨fun ne => NodeL.frameW ht ⟨hi,by omega⟩ (fun a ha n => own i (by omega) a ha (by omega)) (h1 ne),
    (own i (by omega) _ (Or.inl ⟨by omega,by omega⟩) (by omega)).trans h2,wait,h4,
    fun x hx => h5 _ (List.mem_cons_of_mem _ hx),l'.lazy,r'.lazy⟩,extras.1,l'.extra,r'.extra⟩,extras.2⟩


/-! ### Guarded lazy search below the offer loop -/

section Walk

variable {T : Tab} {c : Ctx} {s v : MachineState} {i j k rd x u pos : Nat} {es : List PEnt}
    {st : PSt} {t : Tr} {tops : List (Node × Node)} {ds : List Nat}

abbrev Tight (T : Tab) := ∀ i, i < 2*T.tip0 → ∀ a, Own T i a → a < RETRY_END

theorem room (f : TopE.Sits T t i) (hi : 2 ≤ i) : t.cap ≤ T.room i := by
  cases t with
  | tip => rw [Tab.room, if_neg (by have := f.1; omega)]; exact f.2.2.le
  | join => rw [Tab.room, if_pos f.2.1]; have := f.2.2.1 (by omega); simp only [Tr.cap]; omega

theorem Stored.sameMem (ht : TabOK T) (bd : T.tip0 ≤ 256) (f : TopE.Sits T t i)
    (hi : 1 ≤ i) (mem : ∀ a, v.getMem a = s.getMem a)
    (h : Stored T s t i k rd st) : Stored T v t i k rd st :=
  Stored.frame ht bd f hi (fun _ _ _ _ _ => mem _) (fun _ _ => mem _) h

theorem Progress.parent {w : MachineState} {b : Nat} (hb : b < 2)
    (p : Progress T (2*i+b) v w) (keep : Keep T s v) (mem : ∀ a, v.getMem a = s.getMem a) :
    Progress T i s w := by
  refine ⟨p.env,keep.trans p.keep,(Same.of_eq mem).trans (p.same.mono ?_)⟩
  rintro a (⟨j,hj,h⟩ | ⟨j,hj,h⟩)
  · exact Or.inl ⟨j,Sub.upZ hb hj,h⟩
  · exact Or.inr ⟨j,Sub.upZ hb hj,h⟩

theorem Progress.other (p : Progress T i s v) (ht : TabOK T) (bd : T.tip0 ≤ 256) (tight : Tight T)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hj' : j < 2*T.tip0) (h : ¬ Sub i j) :
    (∀ a, Own T j a → v.getMem (W a) = s.getMem (W a)) ∧
    (∀ a, slot j 0 ≤ a → a < slot j 0+1024 → v.getMem (W a) = s.getMem (W a)) := by
  constructor
  · intro a ha
    refine p.same.own ht hj' ha ?_
    rintro (ho | ⟨y,_,_,lo,_⟩)
    · exact SubO.not ht hi hj hj' ha h ho
    have := tight _ hj' _ ha
    unfold RETRY_END at this
    unfold slot at lo
    omega
  · intro a l r
    have := ht.F
    unfold slot at l r
    refine p.same a (by unfold MEMORY_BYTES; omega) (by unfold Scr; omega) ?_
    rintro (⟨y,_,hy,own⟩ | ⟨y,sy,_,l',r'⟩)
    · have ha := tight _ hy _ own
      unfold RETRY_END at ha
      omega
    · unfold slot at l' r'
      have eq : j = y := by omega
      exact h (eq.symm ▸ sy)

structure HalfF (T : Tab) (β n : Nat) (tl tr : Tr) (i k rd : Nat) (es : List PEnt)
    (h : HalfP) (s : MachineState) : Prop where
  stored : Stored T s (.join β n tl tr) i k rd (.join es h.l h.r h.s h.q)
  ll : h.l.es.length = (h.s + 1) / 2
  lr : h.r.es.length = h.s / 2
  el : Even tl h.l
  er : Even tr h.r

theorem HalfF.mk' {β n : Nat} {tl tr : Tr} {h : HalfP}
    (a : i ≠ 1 → NodeL T s i rd (es.map lowEnt))
    (b : s.getMem (W (Tab.sa i + 8)) = W h.s) (c : WaitAt T s i h.s h.q)
    (d : ∀ e ∈ es.map lowEnt, e.li < h.l.es.length ∧ e.ri < h.r.es.length)
    (e : ∀ p ∈ h.q, p.1 < h.l.es.length ∧ p.2 < h.r.es.length)
    (ex : Extra s i k es)
    (l : Stored T s tl (2*i) (k-1) h.l.es.length h.l)
    (r : Stored T s tr (2*i+1) (k-1) h.r.es.length h.r)
    (ll : h.l.es.length = (h.s + 1) / 2) (lr : h.r.es.length = h.s / 2)
    (el : Even tl h.l) (er : Even tr h.r) :
    HalfF T β n tl tr i k rd es h s := by
  refine ⟨⟨⟨a,b,c,?_,?_,?_,?_⟩,ex,l.extra,r.extra⟩,ll,lr,el,er⟩
  · simpa only [low_es,List.length_map] using d
  · simpa only [low_es,List.length_map] using e
  · simp only [low_es,List.length_map,← ll,min_self]; exact l.lazy
  · simp only [low_es,List.length_map,← lr,min_self]; exact r.lazy

def NextF (T : Tab) (c : Ctx) (tops : List (Node × Node)) (ds : List Nat) (t : Tr) (i k x : Nat) : Prop :=
  ∀ (s : MachineState) (st : PSt), s.pc = ad bS 42 → Env T s → AtN T s i →
    Stored T s t i k st.es.length st → Even t st → Staging T tops ds s →
    Amt emuSignImage s (nextP c t k x st) (512 * (most t - have' st) + fz t) (NextResult T t i k st s)

def FillResult (T : Tab) (β n : Nat) (tl tr : Tr) (i k rd : Nat) (es : List PEnt)
    (h : HalfP) (s v : MachineState) (y : Bool × HalfP) (κ m : Nat) : Prop :=
  Progress T i s v ∧ HalfF T β n tl tr i k rd es y.2 v ∧
  have' h.l + have' h.r ≤ have' y.2.l + have' y.2.r ∧
  m + blocks (k-1) h.l + blocks (k-1) h.r = blocks (k-1) y.2.l + blocks (k-1) y.2.r ∧
  if y.1 = true then κ ≤ 512 * (have' y.2.l + have' y.2.r - (have' h.l + have' h.r)) + 2 ∧
    v.pc = ad bS 56 ∧ y.2.q ≠ [] ∧ AtJ T v i es.length
  else κ ≤ 512 * (have' y.2.l + have' y.2.r - (have' h.l + have' h.r)) + 8 + max (fz tl) (fz tr) ∧
    v.pc = ad bS 116 ∧ y.2.q = []

def FillF (T : Tab) (c : Ctx) (tops : List (Node × Node)) (ds : List Nat)
    (β n : Nat) (tl tr : Tr) (i k x rd : Nat) (es : List PEnt) (fuel : Nat) (h : HalfP) : Prop :=
  ∀ s : MachineState, s.pc = ad bS 48 → Env T s → AtJ T s i es.length →
    HalfF T β n tl tr i k rd es h s → Staging T tops ds s →
    Amt emuSignImage s (fillP β (nextP c tl (k - 1) (2 * x)) (nextP c tr (k - 1) (2 * x + 1)) fuel h)
      (512 * (most tl + most tr - (have' h.l + have' h.r)) + 8 + max (fz tl) (fz tr))
      (FillResult T β n tl tr i k rd es h s)

set_option maxHeartbeats 3200000 in
theorem fillStep (hT : TabOK T) (bd : T.tip0 ≤ 256) (tight : Tight T) {β n : Nat} {tl tr : Tr} {i k x rd : Nat} {es : List PEnt} (hF : TopE.Sits T (.join β n tl tr) i)
    (hL : NextF T c tops ds tl (2 * i) (k - 1) (2 * x)) (hR : NextF T c tops ds tr (2 * i + 1) (k - 1) (2 * x + 1)) (fuel : Nat) (h : HalfP)
    (hIH : ∀ h' : HalfP, h'.s = h.s + 1 → FillF T c tops ds β n tl tr i k x rd es fuel h') : FillF T c tops ds β n tl tr i k x rd es (fuel + 1) h := by
  intro s hpc hE ⟨n', hA, hn'⟩ H stage
  have fit := hF
  have hx : Extra s i k es := H.stored.extra.1
  obtain ⟨z1, z2, ⟨e0', ps, w0, w1, w2, w3⟩, z4, z5, z6, z7⟩ := H.stored.lazy
  obtain ⟨i1, i2, _, f4, _, fl, fr⟩ := hF
  have hll := H.ll
  have hlr := H.lr
  have ml := Even.mostZ H.el
  have mr := Even.mostZ H.er
  have il : 2*i < 2*T.tip0 := by omega
  have ir : 2*i+1 < 2*T.tip0 := by omega
  simp only [low_es,List.length_map,← hll,← hlr,min_self] at z4 z5 z6 z7
  have zl : Stored T s tl (2*i) (k-1) h.l.es.length h.l := ⟨z6,H.stored.extra.2.1⟩
  have zr : Stored T s tr (2*i+1) (k-1) h.r.es.length h.r := ⟨z7,H.stored.extra.2.2⟩
  have rl := (zl.node (by omega)).1.room
  have rr := (zr.node (by omega)).1.room
  rw [List.length_map] at rl rr
  have cl := (hT.cap (2 * i) ⟨by omega, il⟩).2.2
  have cr := (hT.cap (2 * i + 1) ⟨by omega, ir⟩).2.2
  set B := 512 * (most tl + most tr - (have' h.l + have' h.r)) with hB
  have hh : hd1 ps < 2 ^ 64 := by
    cases ps with
    | nil => decide
    | cons j ps =>
      have := z5 _ (by rw [w0]; exact List.mem_cons_self)
      simp only [hd1]
      split_ifs at this <;> dsimp only at this <;> omega
  obtain ⟨t1, a1, p1, E1, A1, K1, M1⟩ := look_blk (Z.signCode srAtU) hT hpc hE (by omega) hA w2 hh
  cases ps with
  | cons j ps =>
    have hq : h.q ≠ [] := by rw [w0]; simp
    rw [fillP, if_pos (by simpa using hq)]
    refine (Amt.steps (k1 := 2) (K := 0) a1.toSteps le_rfl le_rfl (Amt.pure ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
    refine ⟨⟨E1, Keep.of_eq K1 M1, Same.of_eq M1⟩, ⟨Stored.sameMem hT bd fit i1 M1 H.stored,hll,hlr,H.el,H.er⟩,
      le_rfl,by dsimp only; omega,?_⟩
    simp only [if_true]
    exact ⟨by omega, by rw [p1, if_neg (by simp [hd1])], hq, n', A1, hn'⟩
  | nil =>
    have hq : h.q = [] := w0
    obtain ⟨t2, a2, p2, E2, A2, K2', M2'⟩ := down_blk (Z.signCode srAtU) hT (by rw [p1]; rfl) E1 i1 i2 A1 ((M1 _).trans z2)
    have M2 : ∀ a, t2.getMem a = s.getMem a := fun a => (M2' a).trans (M1 a)
    have K2 : Keep T s t2 := (Keep.of_eq K1 M1).trans (Keep.of_eq K2' M2')
    rw [fillP, if_neg (by simp [hq])]
    rcases Nat.mod_two_eq_zero_or_one h.s with hs | hs
    · -- left child
      have e0 : h.s % 2 = 0 := by omega
      have e1 : (h.s + 1) % 2 = 1 := by omega
      rw [e0] at A2
      simp only [e0, if_true]
      have F2 := Stored.sameMem hT bd fl (by omega) M2 zl
      have G := hL t2 h.l p2 E2 A2 F2 H.el (stage.frame bd fun _ _ => M2 _)
      refine (Amt.steps (k1 := 8) (K := B + max (fz tl) (fz tr)) (a1.trans a2).toSteps (by omega) (by omega) (Amt.bind G (by unfold B; omega) ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
      rintro u ⟨ok, l'⟩ κ m hκ ⟨I, v1, inc, v2, v3⟩
      dsimp only at v1 inc v2 v3 ⊢
      have sep := I.other hT bd tight (by omega) i1 (by omega) (fun h => by have := h.geZ; omega)
      have nI : ∀ a, Own T i a → u.getMem (W a) = s.getMem (W a) :=
        fun a ha => (sep.1 _ ha).trans (M2 _)
      have xu := hx.frame (v := u) fun a l r => (sep.2 a l r).trans (M2 _)
      have Yu := I.sibling hT bd tight (by omega) (by omega)
        (fun _ a b => Sub.neZ i1 a b) fr (Stored.sameMem hT bd fr (by omega) M2 zr)
      have Iu : Progress T i s u := Progress.parent (b := 0) (by decide) I K2 M2
      cases ok with
      | false =>
        simp only [Bool.false_eq_true, if_false] at v3 ⊢
        obtain ⟨v3, v4, v5, v6⟩ := v3
        have lz : Stored T u tl (2 * i) (k-1) l'.es.length l' := by rw [v5]; exact v6
        refine Amt.pure ⟨Iu,HalfF.mk' (fun h1 => (z1 h1).frameZ ⟨by omega,by omega⟩ nI)
          ((nI _ (Or.inl ⟨by omega,by omega⟩)).trans z2) ?_ (fun y hy => ?_) (fun y hy => ?_) xu
          lz Yu (v5.trans H.ll) H.lr v1 H.er,
          by dsimp only; omega,by dsimp only; omega,?_⟩
        · dsimp only; rw [hq]
          exact ⟨e0', [], rfl, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans w1, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans w2, trivial⟩
        · have := z4 y hy; dsimp only; rw [v5]; exact this
        · dsimp only at hy; rw [hq] at hy; exact absurd hy List.not_mem_nil
        · simp only [Bool.false_eq_true, if_false]
          exact ⟨by omega, v4, hq⟩
      | true =>
        simp only [if_true] at v3 ⊢
        obtain ⟨v3, st0, e, rfl, v5, v6, v7, v8, v9, v10, v11, ex⟩ := v3
        rw [← v5] at v8 v11 v6
        obtain ⟨n2, hn2, hn2'⟩ : ∃ n2, u.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 n2 ∧ (i ≠ 1 → n2 = es.length) := by
          by_cases h1 : i = 1
          · exact ⟨(u.getMem (BitVec.ofNat 64 (Tab.sa i))).toNat, by simp, fun h => absurd h1 h⟩
          · exact ⟨es.length, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans (by simpa using (z1 h1).cnt), fun _ => rfl⟩
        have P := put hT tight (st := h.s) (n := n2) (e := e) (es := st0.es) (ds := h.r.es) v7 I.env i1 i2
        rw [e0, e1] at P
        simp only [Nat.add_zero, if_true] at P
        obtain ⟨v, m', k', b1, b2, a3, p3, E3, A3, N3, W3, Q3, S3, K3, M3⟩ := P v8 v9 (lt_of_lt_of_le v6 (room fl (by omega))) (by omega) (by omega) (v11.node (by omega)).1 (Yu.node (by omega)).1 hn2
          ((nI _ (Or.inl ⟨by omega, by omega⟩)).trans z2)
        have sP : ∀ j, j ≠ i → j ≠ 2 * i → 1 ≤ j → j < 2 * T.tip0 → ∀ a, Own T j a → v.getMem (BitVec.ofNat 64 a) = u.getMem (BitVec.ofNat 64 a) := fun j h1 h2 h3 h4 a ho =>
          S3.own hT h4 ho (by
            rintro (⟨h5, _⟩ | h5)
            · exact h2 (hT.sep j (2 * i) a h3 h4 (by omega) (by omega) ho h5)
            · exact h1 (hT.sep j i a h3 h4 i1 (by omega) ho (Or.inl ⟨by omega, by omega⟩)))
        rw [push_es] at ex
        have Lv : Stored T v tl (2 * i) (k-1) (st0.es.length + 1) (push e st0) :=
          Stored.afterPut hT bd fl (by omega) v11 v10 v6 N3 ex (fun a h1 h2 =>
            S3.own hT (j := 2 * i) (by omega) (Or.inl ⟨by omega, h2⟩) (by
              rintro (⟨_, h5⟩ | h5)
              · exact h5 ⟨h1, h2⟩
              · unfold Tab.sa at h1 h2 h5; omega))
          (fun j h1 h2 h3 => sP j (by have := h1.geZ; omega) h2 ((by omega : 1 ≤ 2 * i).trans h1.geZ) h3)
          (fun a l r => M3 a l (by omega))
        have Yv : Stored T v tr (2 * i + 1) (k-1) h.r.es.length h.r := Stored.frame hT bd fr (by omega) (fun j h1 h2 => sP j (by have := h1.geZ; omega) (fun h3 => by
          subst h3; have h4 := h1; exact absurd h4.geZ (by omega)) ((by omega : 1 ≤ 2 * i + 1).trans h1.geZ) h2) (by
            rintro a ⟨j,_,hj,l,r⟩
            unfold slot at l r
            exact M3 a (by omega) (by omega)) Yu
        have Nv : i ≠ 1 → NodeL T v i rd (es.map lowEnt) := fun h1 => NodeL.frameW hT ⟨by omega, by omega⟩ (fun a ho hs => (S3.own hT (by omega) ho (by
            rintro (⟨h5, _⟩ | h5)
            · have := hT.sep i (2 * i) a i1 (by omega) (by omega) (by omega) ho h5; omega
            · exact hs h5)).trans (nI a ho)) (z1 h1)
        have lp : (push e st0).es.length = st0.es.length + 1 := by rw [push_es, List.length_append]; rfl
        have xv := xu.frame (v := v) (fun a l r => M3 a (by unfold slot at *; omega) (by unfold slot at *; omega))
        have Lv' : Stored T v tl (2 * i) (k-1) (push e st0).es.length (push e st0) := by
          rw [lp]; exact Lv
        have mst := Even.mostZ v1
        have Iv : Progress T i s v := ⟨E3, Iu.keep.trans K3, Iu.same.trans (S3.mono (by
          rintro a (⟨h5, _⟩ | h5)
          · exact Or.inl ⟨2 * i, Sub.upZ (e := 0) (by omega) (Sub.reflZ _), by omega, h5⟩
          · exact Or.inl ⟨i, Sub.reflZ _, by omega, Or.inl ⟨by omega, by omega⟩⟩))⟩
        have J := hIH ⟨push e st0, h.r, h.s + 1, newP β (push e st0).es h.r.es h.s⟩ rfl v p3 E3 ⟨n2, A3, hn2'⟩
          (HalfF.mk' Nv W3 (by dsimp only; rw [push_es, ← f4]; exact Q3)
            (fun y hy => by have := z4 y hy; dsimp only; rw [lp]; omega) (fun y hy => (mem_newP hy).2)
            xv Lv' Yv (by dsimp only; omega) (by dsimp only; omega) v1 H.er)
          (Iv.staging hT bd stage)
        refine (Amt.steps a3 b1 b2 (J.mono le_rfl ?_)).mono (by simp only [cP, B] at v3 ⊢; omega) (fun _ _ _ _ _ h => h)
        rintro w ⟨ok, h'⟩ κ' m2 _ ⟨j1, j2, jinc, j3, j4⟩
        dsimp only at j2 jinc j3 j4
        refine ⟨⟨j1.env, Iv.keep.trans j1.keep, Iv.same.trans j1.same⟩, j2, by dsimp only; omega, by dsimp only; omega, ?_⟩
        cases ok
        · simp only [Bool.false_eq_true, if_false] at j4 ⊢
          exact ⟨by simp only [cP] at v3; omega, j4.2⟩
        · simp only [if_true] at j4 ⊢
          exact ⟨by simp only [cP] at v3; omega, j4.2⟩
    · -- right child
      have e0 : h.s % 2 = 1 := by omega
      have e1 : (h.s + 1) % 2 = 0 := by omega
      rw [e0] at A2
      simp only [e0, one_ne_zero, if_false]
      have F2 := Stored.sameMem hT bd fr (by omega) M2 zr
      have G := hR t2 h.r p2 E2 A2 F2 H.er (stage.frame bd fun _ _ => M2 _)
      refine (Amt.steps (k1 := 8) (K := B + max (fz tl) (fz tr)) (a1.trans a2).toSteps (by omega) (by omega) (Amt.bind G (by unfold B; omega) ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
      rintro u ⟨ok, l'⟩ κ m hκ ⟨I, v1, inc, v2, v3⟩
      dsimp only at v1 inc v2 v3 ⊢
      have sep := I.other hT bd tight (by omega) i1 (by omega) (fun h => by have := h.geZ; omega)
      have nI : ∀ a, Own T i a → u.getMem (W a) = s.getMem (W a) :=
        fun a ha => (sep.1 _ ha).trans (M2 _)
      have xu := hx.frame (v := u) fun a l r => (sep.2 a l r).trans (M2 _)
      have Yu := I.sibling hT bd tight (by omega) (by omega)
        (fun _ a b => Sub.neZ i1 b a) fl (Stored.sameMem hT bd fl (by omega) M2 zl)
      have Iu : Progress T i s u := Progress.parent (b := 1) (by decide) I K2 M2
      cases ok with
      | false =>
        simp only [Bool.false_eq_true, if_false] at v3 ⊢
        obtain ⟨v3, v4, v5, v6⟩ := v3
        have lz : Stored T u tr (2 * i + 1) (k-1) l'.es.length l' := by rw [v5]; exact v6
        refine Amt.pure ⟨Iu,HalfF.mk' (fun h1 => (z1 h1).frameZ ⟨by omega,by omega⟩ nI)
          ((nI _ (Or.inl ⟨by omega,by omega⟩)).trans z2) ?_ (fun y hy => ?_) (fun y hy => ?_) xu
          Yu lz H.ll (v5.trans H.lr) H.el v1,
          by dsimp only; omega,by dsimp only; omega,?_⟩
        · dsimp only; rw [hq]
          exact ⟨e0', [], rfl, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans w1, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans w2, trivial⟩
        · have := z4 y hy; dsimp only; rw [v5]; exact this
        · dsimp only at hy; rw [hq] at hy; exact absurd hy List.not_mem_nil
        · simp only [Bool.false_eq_true, if_false]
          exact ⟨by omega, v4, hq⟩
      | true =>
        simp only [if_true] at v3 ⊢
        obtain ⟨v3, st0, e, rfl, v5, v6, v7, v8, v9, v10, v11, ex⟩ := v3
        rw [← v5] at v8 v11 v6
        obtain ⟨n2, hn2, hn2'⟩ : ∃ n2, u.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 n2 ∧ (i ≠ 1 → n2 = es.length) := by
          by_cases h1 : i = 1
          · exact ⟨(u.getMem (BitVec.ofNat 64 (Tab.sa i))).toNat, by simp, fun h => absurd h1 h⟩
          · exact ⟨es.length, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans (by simpa using (z1 h1).cnt), fun _ => rfl⟩
        have P := put hT tight (st := h.s) (n := n2) (e := e) (es := st0.es) (ds := h.l.es) v7 I.env i1 i2
        rw [e0, e1] at P
        simp only [Nat.add_zero, one_ne_zero, if_false] at P
        obtain ⟨v, m', k', b1, b2, a3, p3, E3, A3, N3, W3, Q3, S3, K3, M3⟩ := P v8 v9 (lt_of_lt_of_le v6 (room fr (by omega))) (by omega) (by omega) (v11.node (by omega)).1 (Yu.node (by omega)).1 hn2
          ((nI _ (Or.inl ⟨by omega, by omega⟩)).trans z2)
        have sP : ∀ j, j ≠ i → j ≠ 2 * i + 1 → 1 ≤ j → j < 2 * T.tip0 → ∀ a, Own T j a → v.getMem (BitVec.ofNat 64 a) = u.getMem (BitVec.ofNat 64 a) := fun j h1 h2 h3 h4 a ho =>
          S3.own hT h4 ho (by
            rintro (⟨h5, _⟩ | h5)
            · exact h2 (hT.sep j (2 * i + 1) a h3 h4 (by omega) (by omega) ho h5)
            · exact h1 (hT.sep j i a h3 h4 i1 (by omega) ho (Or.inl ⟨by omega, by omega⟩)))
        rw [push_es] at ex
        have Lv : Stored T v tr (2 * i + 1) (k-1) (st0.es.length + 1) (push e st0) :=
          Stored.afterPut hT bd fr (by omega) v11 v10 v6 N3 ex (fun a h1 h2 =>
            S3.own hT (j := 2 * i + 1) (by omega) (Or.inl ⟨by omega, h2⟩) (by
              rintro (⟨_, h5⟩ | h5)
              · exact h5 ⟨h1, h2⟩
              · unfold Tab.sa at h1 h2 h5; omega))
          (fun j h1 h2 h3 => sP j (by have := h1.geZ; omega) h2 ((by omega : 1 ≤ 2 * i + 1).trans h1.geZ) h3)
          (fun a l r => M3 a l (by omega))
        have Yv : Stored T v tl (2 * i) (k-1) h.l.es.length h.l := Stored.frame hT bd fl (by omega) (fun j h1 h2 => sP j (by have := h1.geZ; omega) (fun h3 => by
          subst h3; have h4 := h1; exact Sub.neZ i1 h4 (Sub.reflZ _)) ((by omega : 1 ≤ 2 * i).trans h1.geZ) h2) (by
            rintro a ⟨j,_,hj,l,r⟩
            unfold slot at l r
            exact M3 a (by omega) (by omega)) Yu
        have Nv : i ≠ 1 → NodeL T v i rd (es.map lowEnt) := fun h1 => NodeL.frameW hT ⟨by omega, by omega⟩ (fun a ho hs => (S3.own hT (by omega) ho (by
            rintro (⟨h5, _⟩ | h5)
            · have := hT.sep i (2 * i + 1) a i1 (by omega) (by omega) (by omega) ho h5; omega
            · exact hs h5)).trans (nI a ho)) (z1 h1)
        have lp : (push e st0).es.length = st0.es.length + 1 := by rw [push_es, List.length_append]; rfl
        have xv := xu.frame (v := v) (fun a l r => M3 a (by unfold slot at *; omega) (by unfold slot at *; omega))
        have Lv' : Stored T v tr (2 * i + 1) (k-1) (push e st0).es.length (push e st0) := by
          rw [lp]; exact Lv
        have mst := Even.mostZ v1
        have Iv : Progress T i s v := ⟨E3, Iu.keep.trans K3, Iu.same.trans (S3.mono (by
          rintro a (⟨h5, _⟩ | h5)
          · exact Or.inl ⟨2 * i + 1, Sub.upZ (e := 1) (by omega) (Sub.reflZ _), by omega, h5⟩
          · exact Or.inl ⟨i, Sub.reflZ _, by omega, Or.inl ⟨by omega, by omega⟩⟩))⟩
        have J := hIH ⟨h.l, push e st0, h.s + 1, newP β h.l.es (push e st0).es h.s⟩ rfl v p3 E3 ⟨n2, A3, hn2'⟩
          (HalfF.mk' Nv W3 (by dsimp only; rw [push_es, ← f4]; exact Q3)
            (fun y hy => by have := z4 y hy; dsimp only; rw [lp]; omega) (fun y hy => (mem_newP hy).2)
            xv Yv Lv' (by dsimp only; omega) (by dsimp only; omega) H.el v1)
          (Iv.staging hT bd stage)
        refine (Amt.steps a3 b1 b2 (J.mono le_rfl ?_)).mono (by simp only [cP, B] at v3 ⊢; omega) (fun _ _ _ _ _ h => h)
        rintro w ⟨ok, h'⟩ κ' m2 _ ⟨j1, j2, jinc, j3, j4⟩
        dsimp only at j2 jinc j3 j4
        refine ⟨⟨j1.env, Iv.keep.trans j1.keep, Iv.same.trans j1.same⟩, j2, by dsimp only; omega, by dsimp only; omega, ?_⟩
        cases ok
        · simp only [Bool.false_eq_true, if_false] at j4 ⊢
          exact ⟨by simp only [cP] at v3; omega, j4.2⟩
        · simp only [if_true] at j4 ⊢
          exact ⟨by simp only [cP] at v3; omega, j4.2⟩

theorem fillOk (hT : TabOK T) (bd : T.tip0 ≤ 256) (tight : Tight T) {β n : Nat} {tl tr : Tr} {i k x rd : Nat} {es : List PEnt} (hF : TopE.Sits T (.join β n tl tr) i)
    (hL : NextF T c tops ds tl (2 * i) (k - 1) (2 * x)) (hR : NextF T c tops ds tr (2 * i + 1) (k - 1) (2 * x + 1)) :
    ∀ (fuel : Nat) (h : HalfP), tl.cap + tr.cap ≤ fuel + h.s → FillF T c tops ds β n tl tr i k x rd es fuel h
  | 0, h, hs => by
      intro s hpc hE hA H stage
      have hcap : tl.cap = tr.cap := hF.2.2.2.2.1
      have h1 := Even.capZ H.el
      have h2 := Even.capZ H.er
      have h3 := H.ll
      have h4 := H.lr
      have e : fillP β (nextP c tl (k - 1) (2 * x)) (nextP c tr (k - 1) (2 * x + 1)) 0 h = fillP β (nextP c tl (k - 1) (2 * x)) (nextP c tr (k - 1) (2 * x + 1)) 1 h := by
        rw [fillP, fillP]
        cases hq : h.q with
        | cons p q => simp
        | nil =>
          rw [if_neg (by simp), if_pos (by omega), next_full H.el (by omega)]
          simp [← hq]
      rw [e]
      refine fillStep hT bd tight hF hL hR 0 h (fun h' hs' s' _ _ _ H' _ => ?_) s hpc hE hA H stage
      have h1 := Even.capZ H'.el
      have h2 := Even.capZ H'.er
      have h3 := H'.ll
      have h4 := H'.lr
      omega
  | fuel + 1, h, hs => fillStep hT bd tight hF hL hR fuel h fun h' hs' => fillOk hT bd tight hF hL hR fuel h' (by omega)


abbrev guarded (pos u : Nat) (tops : List (Node × Node)) (ds : List Nat) (tr lf : Nat) :=
  upCtx (ftsCtx pos tops ds) (u+2) 0 tr lf

set_option maxHeartbeats 1600000 in
theorem nextJoin (tbl : Table T u pos) (ht : TabOK T) (tight : Tight T)
    {d β n : Nat} {tl tr : Tr} (tree lf : Nat)
    (f : TopE.Sits T (.join β n tl tr) i) (hi : 2 ≤ i)
    (dd : 1 ≤ d) (dk : d+k = u+2) (hk : 1 ≤ k) (hx : x < 2^d) (idx : i = 2^d+x)
    (hL : NextF T (guarded pos u tops ds tree lf) tops ds tl (2*i) (k-1) (2*x))
    (hR : NextF T (guarded pos u tops ds tree lf) tops ds tr (2*i+1) (k-1) (2*x+1)) :
    NextF T (guarded pos u tops ds tree lf) tops ds (.join β n tl tr) i k x := by
  intro s st hpc hE hA hZ hV stage
  cases st with
  | tip => exact hZ.lazy.elim
  | join es l r hs q =>
  have code := Z.signCode srAtU
  have bd := tbl.small.2.1
  have f2 := f.2.1
  have f3 := f.2.2.1 (by omega)
  obtain ⟨v1,v2,v3,v4,v5⟩ := hV
  have hN : NodeL T s i es.length (es.map lowEnt) := hZ.lazy.1 (by omega)
  have cnt := hN.cnt
  have cap := hN.room
  rw [List.length_map] at cnt cap
  have ml := Even.mostZ v4
  have mr := Even.mostZ v5
  obtain ⟨t1,a1,p1,E1,A1,K1,M1⟩ := ask_blk code ht hpc hE (by omega) hA cnt
  rw [if_neg (by omega)] at p1
  obtain ⟨t2,⟨n2,k2,hn2,hk2,a2⟩,p2,E2,A2,K2,M2⟩ := cap_blk code ht p1 E1 ⟨hi,by omega⟩ f2 A1 cap
  have mem : ∀ a, t2.getMem a = s.getMem a := fun a => (M2 a).trans (M1 a)
  have I2 : Progress T i s t2 := ⟨E2,(Keep.of_eq K1 M1).trans (Keep.of_eq K2 M2),Same.of_eq mem⟩
  have Z2 := Stored.sameMem ht bd f (by omega) mem hZ
  rw [nextP]
  by_cases hlt : es.length < n
  · rw [if_pos hlt]
    rw [if_neg (by omega)] at p2
    have G := fillOk ht bd tight f hL hR (rd := es.length) (es := es) (tl.cap + tr.cap)
      ⟨l,r,hs,q⟩ (by omega) t2 p2 E2 ⟨_,A2,fun _ => rfl⟩ ⟨Z2,v2,v3,v4,v5⟩ (I2.staging ht bd stage)
    dsimp only at G
    refine (Amt.steps (k1 := 19) (K := 512 * (most (.join β n tl tr) - have' (.join es l r hs q)) + 8 + max (fz tl) (fz tr))
      (a1.trans a2).toSteps (by omega) (by omega) (Amt.bind G (by simp only [most,have']; omega) ?_)).mono
      (by simp only [fz]; omega) (fun _ _ _ _ _ h => h)
    rintro z ⟨ok,h⟩ κ m hκ ⟨I,H,inc,u1,u2⟩
    dsimp only at H inc u1 u2 ⊢
    have Iz : Progress T i s z := ⟨I.env,I2.keep.trans I.keep,I2.same.trans I.same⟩
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, if_false] at u2 ⊢
      refine Amt.pure ⟨Iz,⟨v1,H.ll,H.lr,H.el,H.er⟩,by simp only [have']; omega,
        by simp only [blocks]; omega,?_⟩
      simp only [Bool.false_eq_true,if_false]
      exact ⟨by simp only [fz,have'] at u2 ⊢; omega,u2.2.1,rfl,H.stored⟩
    | true =>
      simp only [if_true] at u2
      obtain ⟨u2,u3,u4,n',u5,u6⟩ := u2
      obtain rfl := u6 (by omega)
      obtain ⟨hl,hr,hs',hq⟩ := h
      cases hq with
      | nil => exact absurd rfl u4
      | cons p q' =>
      dsimp only at H inc u1 u2 ⊢
      obtain ⟨_,z2,z3,_,z5,z6,z7⟩ := H.stored.lazy
      have n6 := z6.nodeZ (by omega)
      have n7 := z7.nodeZ (by omega)
      simp only [low_es,List.length_map] at n6 n7 z5
      have zp := z5 p List.mem_cons_self
      have P := pairF tbl ht tree lf (Iz.staging ht bd stage) u3 I.env ⟨hi,by omega⟩ f2 u5
        (by omega) dd dk hk hx idx z2 z3 (l := hl) (r := hr) n6 n7
        (by have z := H.stored.extra.2.1; cases hl <;> first | exact z | exact z.1) (by have z := H.stored.extra.2.2; cases hr <;> first | exact z | exact z.1) zp.1 zp.2 (fun a ha => z5 a (List.mem_cons_of_mem _ ha))
      have ml' := Even.mostZ H.el
      have mr' := Even.mostZ H.er
      dsimp only at ml' mr'
      refine Amt.bind P (by simp only [most,have']; omega) ?_
      rintro w e κ' m' hκ' ⟨rfl,w1,w2,w3,w4,w5,w6,w7,w8,w9,saved⟩
      obtain ⟨rest,ex⟩ := Stored.afterPair ht bd tight f hi hk H.stored w7 w8 saved
      have upd : Progress T i s w := by
        refine ⟨w2,Iz.keep.trans w9,Iz.same.trans (w8.mono ?_)⟩
        rintro a (h | ⟨one,lo,up⟩)
        · exact Or.inl ⟨i,Sub.reflZ _,by omega,Or.inl ⟨by omega,by omega⟩⟩
        rw [if_pos one] at saved
        have := saved.bound
        exact Or.inr ⟨i,Sub.reflZ _,by omega,by unfold slot at *; omega,by unfold slot at *; omega⟩
      refine Amt.pure ⟨upd,⟨by simpa using hlt,H.ll,H.lr,H.el,H.er⟩,
        by simp only [have',List.length_append,List.length_singleton]; omega,
        by simp only [blocks,List.length_append,List.length_singleton,Nat.add_mul,one_mul]; omega,?_⟩
      simp only [if_true]
      exact ⟨by simp only [have',List.length_append,List.length_singleton,cP]; omega,
        .join es hl hr hs' q',e,rfl,rfl,hlt,w1,w3,w4,⟨by rw [w5]; exact zp.1,by rw [w6]; exact zp.2⟩,rest,ex⟩
  · rw [if_neg hlt]
    rw [if_pos (by omega)] at p2
    refine (Amt.steps (k1 := 19) (K := 0) (a1.trans a2).toSteps (by omega) (by omega) (Amt.pure ?_)).mono
      (by simp only [fz]; omega) (fun _ _ _ _ _ h => h)
    refine ⟨I2,⟨v1,v2,v3,v4,v5⟩,le_rfl,by simp,?_⟩
    simp only [Bool.false_eq_true,if_false]
    exact ⟨by simp only [fz]; omega,p2,trivial,Z2⟩

theorem nextSpec (tbl : Table T u pos) (ht : TabOK T) (tight : Tight T) (tree lf : Nat) :
    ∀ (t : Tr) {i d k x : Nat}, TopE.Sits T t i → 2 ≤ i → 1 ≤ d → d+k = u+2 →
      x < 2^d → i = 2^d+x → NextF T (guarded pos u tops ds tree lf) tops ds t i k x
  | .tip r,i,d,k,x,f,hi,dd,dk,hx,idx => by
    obtain ⟨lo,up,rfl⟩ := f
    have lg : i.log2 = u+2 := (Nat.log2_eq_iff (by omega)).2
      ⟨tbl.tips ▸ lo,by rw [pow_succ,← tbl.tips]; omega⟩
    rw [idx, TopE.lg hx] at lg
    have eq : x = i-T.tip0 := by rw [tbl.tips,← lg]; omega
    rw [show k = 0 by omega,eq]
    exact fun _ st pc E a h ev stage => nextTip tbl ht tight lo up tree lf stage pc E a st h ev
  | .join β n tl tr,i,d,k,x,f,hi,dd,dk,hx,idx => by
    have hk : 1 ≤ k := by
      by_contra! h
      have := f.2.1
      rw [tbl.tips,show u+2 = d by omega] at this
      omega
    exact nextJoin tbl ht tight tree lf f hi dd dk hk hx idx
      (nextSpec tbl ht tight tree lf tl (d := d+1) f.2.2.2.2.2.1 (by omega) (by omega) (by omega)
        (by rw [pow_succ]; omega) (by rw [pow_succ]; omega))
      (nextSpec tbl ht tight tree lf tr (d := d+1) f.2.2.2.2.2.2 (by omega) (by omega) (by omega)
        (by rw [pow_succ]; omega) (by rw [pow_succ]; omega))

end Walk


/-! ### The guarded offer loop -/

section Offers

variable {T : Tab} {s v : MachineState} {i j k rd x u pos β n tree lf cr rowAddr : Nat}
    {st : PSt} {t tl tr : Tr} {tops : List (Node × Node)} {ds : List Nat}

def lower (h : HalfP) : HalfP := ⟨lowTree h.l,lowTree h.r,h.s,h.q⟩

theorem evenLow : ∀ {t : Tr} {st : PSt}, Even t st → Even t (lowTree st)
  | .tip _,.tip _,h => by simpa [Even,lowTree] using h
  | .join ..,.join ..,h => by
    obtain ⟨a,b,c,l,r⟩ := h
    simp only [lowTree,Even,low_es,List.length_map]
    exact ⟨a,b,c,evenLow l,evenLow r⟩
  | .tip _,.join ..,h => h.elim
  | .join ..,.tip _,h => h.elim

theorem project {h : HalfP} (H : HalfF T β n tl tr i k 0 [] h s) :
    HalfOK T β n tl tr i 0 [] (lower h) s :=
  ⟨H.stored.lazy,by simp [lower,low_es,H.ll],by simp [lower,low_es,H.lr],evenLow H.el,evenLow H.er⟩

theorem atUpper (hk : 2 ≤ k) (ex : Extra s i k st.es) (hj : j < st.es.length) :
    (lowTree st).at' j = st.at' j := by
  rw [PSt.at',low_es,get_low,PSt.at']
  rw [Extra,if_neg (by omega)] at ex
  exact node_eq_of_parts (low_limb _).1 (low_limb _).2
    ((low_zero _).trans (ex _ (getD_mem hj)).symm)

theorem sameOffers {l r : PSt} (hk : 2 ≤ k) (el : Extra s 2 k l.es) (er : Extra s 3 k r.es)
    (c : Ctx) (A : Judge) (K : Nat) :
    ∀ q : List (Nat × Nat), (∀ p ∈ q, p.1 < l.es.length ∧ p.2 < r.es.length) → ∀ n j,
      offP c A K (lowTree l) (lowTree r) q n j = offP c A K l r q n j
  | [],_,_,_ => rfl
  | p :: q,h,n,j => by
    obtain ⟨hl,hr⟩ := h p List.mem_cons_self
    rw [offP,offP,atUpper hk el hl,atUpper hk er hr]
    exact congrArg (fun f => _ >>= f) (by
      funext a
      simp only [sameOffers hk el er c A K q (fun p hp => h p (List.mem_cons_of_mem _ hp))])

theorem Extras.keep (bd : T.tip0 ≤ 256)
    (mem : ∀ x, 0x640000 ≤ x → x < 0x730000 → v.getMem (W x) = s.getMem (W x)) :
    ∀ {i k : Nat} {t : Tr} {st : PSt}, TopE.Sits T t i → Even t st → Extras s i k st → Extras v i k st := by
  have move : ∀ {i k : Nat} {es : List PEnt}, i < 512 → Extra s i k es → Extra v i k es := by
    intro i k es hi ex
    exact ex.frame fun a l r => mem _ (by unfold slot at *; omega) (by unfold slot at *; omega)
  intro i k t st
  induction st generalizing i k t with
  | tip es =>
    cases t with
    | tip => exact fun f _ => move (by have := f.2.1; omega)
    | join => exact fun _ h => h.elim
  | join _ _ _ _ _ hl hr =>
    cases t with
    | tip => exact fun _ h => h.elim
    | join =>
      rintro ⟨_,hi,_,_,_,fl,fr⟩ ⟨_,_,_,el,er⟩ ex
      exact ⟨move (by omega) ex.1,hl fl el ex.2.1,hr fr er ex.2.2⟩

theorem postOffer (ht : TabOK T) (heap : T.hp = 0xb0000)
    (out : MemEqOutside (u1R T) s v) :
    ∀ a, (0x4998 ≤ a ∧ a < 0x49a8 ∨ 0xc0000 ≤ a ∧ a < 0xc4000 ∨ 0x640000 ≤ a ∧ a < 0x730000) →
      v.getMem (W a) = s.getMem (W a) := by
  have := ht.F
  intro a ha
  exact out_at out (by unfold MEMORY_BYTES; omega)
    (by simp only [u1R,heap,UB,Tab.sa,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; omega)

theorem ru {v : MachineState} (mem : MemEqOutside (RU T) s v) :
    MemEqOutside (writes T) s v := out_sub mem (fun r hr => ⟨r,List.mem_cons_of_mem _ hr,le_rfl,le_rfl⟩)

theorem Progress.writesF (ht : TabOK T) (tight : Tight T) (I : Progress T 1 s v) :
    MemEqOutside (writes T) s v := by
  intro a ha
  have h := ha (0x110000, RETRY_END) (by simp [writes,RU])
  by_cases mid : RETRY_END ≤ a.toNat ∧ a.toNat < srTabHi
  · have m : srTabHi ≤ MEMORY_BYTES := by decide
    have e := I.same a.toNat (by omega) (by
      have f := ht.F
      have z : 0x1060 ≤ RETRY_END := by decide
      unfold Scr; omega) (by
        rintro (⟨i,_,hi,own⟩ | ⟨i,_,hi,lo,up⟩)
        · exact (Nat.not_lt.mpr mid.1) (tight i hi _ own)
        have := ha (0x640000,0x740000) (by simp [writes])
        unfold slot at lo up
        dsimp only at this
        omega)
    simpa using e
  apply I.keep.2
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ha _ (by simp [writes,RU])
  · dsimp only at h ⊢; omega
  · exact ha _ (by simp [writes,RU])
theorem fzLayout (hT : TabOK T) : ∀ {t : Tr} {i : Nat}, TopE.Sits T t i → 1 ≤ i → fz t + 27 * i.log2 ≤ 276
  | .tip _, i, hF, hi => by
      have h0 := hT.tip0.2
      have h1 := hF.2.1
      have : i.log2 < 11 := (Nat.log2_lt (by omega)).mpr (by omega)
      simp only [fz]; omega
  | .join _ _ l r, i, hF, hi => by
      have h1 := fzLayout hT hF.2.2.2.2.2.1 (by omega)
      have h2 := fzLayout hT hF.2.2.2.2.2.2 (by omega)
      rw [show 2 * i = 2 * i + 0 from rfl, log2_kid hi (by omega)] at h1
      rw [log2_kid hi (by omega)] at h2
      simp only [fz]; omega

/-- Only the accepted offer traverses the lists for twins and picks. -/
def Accept : Prop :=
  ∀ {T : Tab} {u pos β cr tree lf rowAddr : Nat} {tl tr : Tr}
    {s : MachineState} {h : HalfP} {p : Nat × Nat} {a : BitVec 256} {wd : List Nat},
    Table T u pos → GU T ⟨0,tree,lf,cr,rowAddr⟩ → Lim T → Tight T → T.hp = 0xb0000 →
    ftsShape u = .join β (mTop 4) tl tr →
    s.pc = ad bS 69 → Flg T s → s.getReg .x9 = W T.tb →
    HalfF T β (mTop 4) tl tr 1 (u+2) 0 [] h s →
    Valid (u+1) tl h.l → Valid (u+1) tr h.r → p ∈ h.q → ub s 144 = 1#64 →
    gm s (T.hp + 88) = W p.1 → gm s (T.hp + 120) = W p.2 →
    decodeHWotsTarget 0 cr a = some wd → WDigs s wd (htL 0) →
    ∃ v n' k', n' ≤ k' ∧ k' ≤ 2 + twC T (2*T.tip0-2) 2 + 16000*T.tip0 ∧
      Steps emuSignImage s n' k' v ∧ FinF T u cr s v
        (if h.l.twins || h.r.twins then none else some ((h.l.pick p.1,h.r.pick p.2),a))

def retryCost (T : Tab) (tl tr : Tr) (h : HalfP) (f n j : Nat) : Nat :=
  512 * (most tl + most tr - (have' h.l + have' h.r)) + 96 * f + 58 * n + cWd * (j+1) +
    (twC T (2*T.tip0-2) 2 + 16000*T.tip0 + 58*tl.cap + 800)

theorem restoreHalf (bd : T.tip0 ≤ 256) {h : HalfP}
    (f : TopE.Sits T (.join β n tl tr) 1) (H : HalfF T β n tl tr 1 k 0 [] h s)
    (mem : ∀ a, 0x640000 ≤ a → a < 0x730000 → v.getMem (W a) = s.getMem (W a))
    (q : List (Nat × Nat))
    (la : LazyAt T v (.join β n tl tr) 1 0 (.join [] (lowTree h.l) (lowTree h.r) h.s q)) :
    HalfF T β n tl tr 1 k 0 [] {h with q := q} v := by
  obtain ⟨_,_,_,_,_,fl,fr⟩ := f
  refine ⟨⟨la,?_,Extras.keep bd mem fl H.el H.stored.extra.2.1,
    Extras.keep bd mem fr H.er H.stored.extra.2.2⟩,H.ll,H.lr,H.el,H.er⟩
  simp [Extra,Slots]

theorem offerLoop (hu : 4 ≤ u) (g : GU T ⟨0,tree,lf,cr,rowAddr⟩) (f : TopE.Sits T (.join β n tl tr) 1)
    (bd : T.tip0 ≤ 256) (heap : T.hp = 0xb0000)
    {h : HalfP} {N j : Nat} (pc : s.pc = NAT_PC_u1_offers) (E : Env T s) (A : AtJ T s 1 0)
    (H : HalfF T β n tl tr 1 (u+2) 0 [] h s) (ne : h.q ≠ []) (hs : Staging T tops ds s)
    (U : UAt T ⟨0,tree,lf,cr,rowAddr⟩ N j s) (h1 : 1 ≤ N) (h2 : N < 2^32) (hj : j < 2^32)
    (pos : Nat) :
    Amt emuSignImage s (offP (guarded pos u tops ds tree lf) (accU (skipOK 0) 0 cr) (u+2) h.l h.r h.q N j)
      (72 + 58*h.q.length + cWd*(j+1)) fun t r κ m =>
      MemEqOutside (u1R T) s t ∧ t.getReg .x2 = W T.F ∧ m ≤ N ∧
      match r with
      | .inr (n',j') => RegsPreserved allClob s t ∧ t.pc = ad bS 48 ∧ Env T t ∧ AtJ T t 1 0 ∧
          HalfF T β n tl tr 1 (u+2) 0 [] { h with q := [] } t ∧ Staging T tops ds t ∧
          UAt T ⟨0,tree,lf,cr,rowAddr⟩ n' j' t ∧ 1 ≤ n' ∧ n' + m = N ∧ m = h.q.length ∧ j' ≤ j ∧
          κ ≤ 72 + 58 * m + cWd * (j - j')
      | .inl none => RegsPreserved uFailClob s t ∧ t.pc = ufP ∧ κ ≤ 72 + 58 * m + cWd * (j + 1)
      | .inl (some (p,a)) => RegsPreserved allClob s t ∧ t.pc = ad bS 69 ∧ Env T t ∧ p ∈ h.q ∧
          HalfF T β n tl tr 1 (u+2) 0 [] h t ∧ ub t 144 = 1#64 ∧
          t.getMem (W (T.F + 104)) = W T.tb ∧ t.getReg .x9 = W T.tb ∧
          t.getMem (W (T.hp + 88)) = W p.1 ∧ t.getMem (W (T.hp + 120)) = W p.2 ∧
          (∃ wd, decodeHWotsTarget 0 cr a = some wd ∧ skipOK 0 wd = true ∧ WDigs t wd (htL 0)) ∧
          κ ≤ 72 + 58*m + cWd*(j+1) := by
  have P := project H
  have S := u1Spec s T _ (guarded pos u tops ds tree lf) β n (u+2) N j tl tr (lower h) pc
    g.ok g.tu f g.up g.F g.F2 g.tb g.hp (fun _ _ => if_pos rfl) E A P ne U h1 h2 hj
  have q := H.stored.lazy.2.2.2.2.1
  simp only [low_es,List.length_map] at q
  have exL := H.stored.extra.2.1
  have exR := H.stored.extra.2.2
  have el : Extra s 2 (u+1) h.l.es := by cases eq : h.l <;> rw [eq] at exL <;> first | exact exL | exact exL.1
  have er : Extra s 3 (u+1) h.r.es := by cases eq : h.r <;> rw [eq] at exR <;> first | exact exR | exact exR.1
  have ku : 2 ≤ u+1 := by omega
  rw [← sameOffers ku el er _ _ _ h.q q]
  refine S.mono le_rfl ?_
  rintro t y κ m _ ⟨a2,a3,a4,rest⟩
  have mem := postOffer g.ok heap a2
  have move := restoreHalf bd f H (v := t) (fun a l r => mem a (by omega))
  refine ⟨a2,a3,a4,?_⟩
  rcases y with (_ | ⟨p,a⟩) | ⟨n',j'⟩
  · exact rest
  · exact ⟨rest.1,rest.2.1,rest.2.2.1,rest.2.2.2.1,move h.q rest.2.2.2.2.1,rest.2.2.2.2.2⟩
  · exact ⟨rest.1,rest.2.1,rest.2.2.1,rest.2.2.2.1,move [] rest.2.2.2.2.1.lazy,
      hs.frame bd (fun a ha => mem a (by omega)),rest.2.2.2.2.2⟩

set_option maxHeartbeats 1400000 in
theorem retry (accept : Accept) (tbl : Table T u pos) (g : GU T ⟨0,tree,lf,cr,rowAddr⟩)
    (lim : Lim T) (tight : Tight T) (heap : T.hp = 0xb0000)
    (shape : ftsShape u = .join β (mTop 4) tl tr) :
    ∀ (f n j : Nat) (h : HalfP) (s : MachineState), s.pc = ad bS 48 → Env T s → AtJ T s 1 0 →
    HalfF T β (mTop 4) tl tr 1 (u+2) 0 [] h s → h.q = [] → Staging T tops ds s →
    UAt T ⟨0,tree,lf,cr,rowAddr⟩ n j s → Valid (u+1) tl h.l → Valid (u+1) tr h.r →
    1 ≤ n → n < 2^32 → j < 2^32 → tl.cap + tr.cap < f + h.s →
    Amt emuSignImage s (tryP (guarded pos u tops ds tree lf) (accU (skipOK 0) 0 cr) β tl tr (u+2) f n j h)
      (retryCost T tl tr h f n j) fun v y _ m => FinF T u cr s v y ∧
        m + blocks (u+1) h.l + blocks (u+1) h.r ≤ tl.lazyAt ftsWeight (u+1) + tr.lazyAt ftsWeight (u+1) + n
  | 0,_,_,_,_,_,_,_,H,_,_,_,_,_,_,_,_,hf => by
    have := H.ll; have := H.lr; have := Even.capZ H.el; have := Even.capZ H.er; omega
  | f+1,n,j,h,s,hpc,E,A,H,hq,stg,init,wl,wr,n1,n2,j2,hf => by
    have g1 := g.nums
    have g3 := g.F
    have g4 := tbl.small
    have hT := g.ok
    have hB : UB = 0x4900 := rfl
    have fit := tbl.sits
    rw [shape] at fit
    have fc := fit.2.2.2.2.1
    have fl := fit.2.2.2.2.2.1
    have fr := fit.2.2.2.2.2.2
    have zl := fzLayout hT fl (by decide)
    have zr := fzLayout hT fr (by decide)
    have t1 := Even.mostZ H.el
    have t2 := Even.mostZ H.er
    let c := guarded pos u tops ds tree lf
    have nl : NextF T c tops ds tl 2 (u+1) 0 :=
      nextSpec tbl hT tight tree lf tl (d := 1) fl (by decide) le_rfl (by omega) (by decide) rfl
    have nr : NextF T c tops ds tr 3 (u+1) 1 :=
      nextSpec tbl hT tight tree lf tr (d := 1) fr (by decide) le_rfl (by omega) (by decide) rfl
    have G := fillOk hT g4.2.1 tight fit (k := u+2) (x := 0) nl nr (rd := 0) (es := [])
      (tl.cap + tr.cap) h (by omega) s hpc E A H stg
    have plain : Finishes c := up (finishes pos tops ds) _ _ _ _
    have I1 := fill_valid (b := β) (next_valid c plain tl (u+1) 0) (next_valid c plain tr (u+1) 1)
      (tl.cap+tr.cap) h h ⟨wl,wr,le_rfl,le_rfl,by simp [hq]⟩
    have I3 := fill_advance (β := β) (nl := nextP c tl (u+1) 0)
      (nr := nextP c tr (u+1) 1) (tl.cap+tr.cap) h
    rw [tryP]
    unfold retryCost
    generalize hX : cWd * (j+1) = X
    refine Amt.bind (Top.Amt.inv (Top.Amt.inv G I1) I3) (by omega) ?_
    rintro s1 ⟨ok,h'⟩ κ m hκ ⟨⟨⟨I,H',inc,c1,res⟩,i1⟩,i3⟩
    dsimp only at H' inc c1 res i1 i3 ⊢
    rw [show u+2-1 = u+1 by omega] at c1
    have t1' := Even.mostZ H'.el
    have t2' := Even.mostZ H'.er
    have lbd := blocks_le (u+1) H'.el
    have rbd := blocks_le (u+1) H'.er
    have R1 := I.keep.1
    have O1 := I.writesF hT tight
    have k1 : ∀ x, (0x1060 ≤ x ∧ x < 0x110000 ∨ 0xfd0000 ≤ x ∧ x < 0xfd9208 ∨ T.F ≤ x ∧ x < T.F+112 ∨ T.F+144 ≤ x ∧ x < 2^24) →
        gm s1 x = gm s x := by
      intro x hx
      have := hT.F
      exact out_at I.keep.2 (by unfold MEMORY_BYTES; omega)
        (by simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; omega)
    have u1 : UAt T ⟨0,tree,lf,cr,rowAddr⟩ n j s1 := ⟨fixK g (fun x hx => k1 x (by omega)) init.fix,
      (k1 _ (by omega)).trans init.n,(k1 _ (by omega)).trans init.j,(k1 _ (by omega)).trans init.w,
      (k1 _ (by omega)).trans init.tb⟩
    cases ok with
    | false =>
      simp only [Bool.false_eq_true,if_false] at res ⊢
      obtain ⟨c2,p1,-⟩ := res
      refine (exhausted hT ⟨I.env,u1.tb,tbl.flag⟩ p1 h').mono (by omega) ?_
      rintro v _ _ _ _ ⟨rfl,m1,ret,_,rfl,_⟩
      exact ⟨(⟨m1.pc,(m1.env g I.env).sp,m1.all,ru (mv_RU m1.mem),ret⟩ :
        FinF T u cr s1 v none).of R1 O1,by omega⟩
    | true =>
      simp only [if_true] at res ⊢
      obtain ⟨c2,p1,q0,A1⟩ := res
      have ql : h'.q.length ≤ tl.cap := wait_len H'.stored.lazy.2.2.1 fun p hp => by
        have hq' := i1.q p hp; have := Even.capZ H'.el; have := Even.capZ H'.er; omega
      have hs' := i3.2 hq q0
      obtain ⟨p,q,hpq⟩ := List.exists_cons_of_ne_nil q0
      obtain ⟨s2,mm,kk,b1,b2,b3,p2,E2,A2,R2,M2⟩ := foundU g tbl.flag p1 I.env A1 H'.stored.lazy.2.1
        (hpq ▸ H'.stored.lazy.2.2.1)
      have H2 : HalfF T β (mTop 4) tl tr 1 (u+2) 0 [] h' s2 :=
        ⟨Stored.sameMem hT g4.2.1 fit le_rfl M2 H'.stored,H'.ll,H'.lr,H'.el,H'.er⟩
      have u2 : UAt T ⟨0,tree,lf,cr,rowAddr⟩ n j s2 := ⟨fixK g (fun x _ => M2 _) u1.fix,
        (M2 _).trans u1.n,(M2 _).trans u1.j,(M2 _).trans u1.w,(M2 _).trans u1.tb⟩
      have S := offerLoop tbl.hu g fit g4.2.1 heap p2 E2 A2 H2 q0
        ((I.staging hT g4.2.1 stg).frame g4.2.1 (fun _ _ => M2 _)) u2 n1 n2 j2 pos
      rw [hX] at S
      refine Amt.go (Q := fun v y m' => FinF T u cr s v y ∧ m + m' + blocks (u+1) h.l + blocks (u+1) h.r ≤
        tl.lazyAt ftsWeight (u+1) + tr.lazyAt ftsWeight (u+1) + n)
        (k1 := 17) b3 b1 b2 (by omega) (Amt.bind S (by omega) ?_)
      rintro s3 y κ3 m3 hκ3 ⟨o3,sp3,n3,res⟩
      have O3 : MemEqOutside (writes T) s s3 :=
        (O1.trans fun a _ => M2 a).trans (ru (u1_RU (by omega) o3))
      rcases y with (_ | ⟨p',a⟩) | ⟨n',j'⟩
      · have R3 : RegsPreserved allClob s s3 :=
          (R1.trans R2 (fun _ h => h) (fun _ h => h)).trans (res.1.mono (by decide)) (fun _ h => h) (fun _ h => h)
        obtain ⟨v,pv,ret,q,r,mem⟩ := fail_run s3 res.2.1
        have F : FinF T u cr s3 v none :=
          ⟨pv,(r _ (by decide)).trans sp3,r.mono (by decide),fun a _ => mem a,ret⟩
        exact (Amt.steps (k1 := 2) (K := 0) q le_rfl le_rfl (Amt.pure ⟨F.of R3 O3,by omega⟩)).mono
          (by have := res.2.2; omega) fun _ _ _ _ _ h => h
      · obtain ⟨r3,p3,E3,hp,la3,w3,tb3,e93,i1',i2',⟨wd,d1,-,d3⟩,c3⟩ := res
        have R3 : RegsPreserved allClob s s3 :=
          (R1.trans R2 (fun _ h => h) (fun _ h => h)).trans r3 (fun _ h => h) (fun _ h => h)
        obtain ⟨v,n',k',z1,z2,z3,z4⟩ := accept tbl g lim tight heap shape p3 ⟨E3,tb3,tbl.flag⟩
          e93 la3 i1.l i1.r hp w3 i1' i2' d1 d3
        exact (Amt.steps (k1 := k') (K := 0) z3 z1 le_rfl (Amt.pure ⟨z4.of R3 O3,by omega⟩)).mono
          (by omega) fun _ _ _ _ _ h => h
      · obtain ⟨r3,p3,E3,A3,H3,stage3,u3,n1',nn,mq,jj,c3⟩ := res
        have R3 : RegsPreserved allClob s s3 :=
          (R1.trans R2 (fun _ h => h) (fun _ h => h)).trans r3 (fun _ h => h) (fun _ h => h)
        have S3 := retry accept tbl g lim tight heap shape f n' j' { h' with q := [] } s3 p3 E3 A3 H3
          rfl stage3 u3 i1.l i1.r n1' (by omega) (by omega) (by dsimp only; omega)
        unfold retryCost at S3
        have bj : cWd * (j'+1) + cWd * (j-j') = X := by rw [← hX,← mul_add]; congr 1; omega
        dsimp only at S3 ⊢
        generalize cWd * (j'+1) = X1 at bj S3
        generalize cWd * (j-j') = X2 at bj c3
        refine S3.mono (by omega) fun v y κ' m' _ ⟨F,x⟩ => ⟨F.of R3 O3,by omega⟩

theorem bodyOf (accept : Accept) : Body := by
  intro T u pos tree lf cr rowAddr β tl tr s t tops ds ready _ heap shape
  have good : Valid (u+2) (ftsShape u) (PSt.init (ftsShape u)) := init_shape _ _ _ _
  have mem := ready.stored
  rw [shape] at good mem
  have H : HalfF T β (mTop 4) tl tr 1 (u+2) 0 [] ⟨PSt.init tl,PSt.init tr,0,[]⟩ t :=
    ⟨mem,by simp [Z.init_es],by simp [Z.init_es],even_init tl,even_init tr⟩
  have run := retry accept ready.table ready.gu ready.lim ready.tight heap shape (tl.cap+tr.cap+1)
    (mTop 4) SKIP_K _ t ready.step.pc ready.env ready.atJ H rfl ready.staging ready.offer
    good.2.2.1 good.2.2.2 (by decide) (by decide) (by decide) (by dsimp only; omega)
  rw [fullUP]
  refine run.mono (by simp only [retryCost,have_init,costF,Nat.add_zero,Nat.sub_zero]; exact le_rfl)
    fun _ _ _ _ _ h => ⟨h.1,?_⟩
  rw [fCost,shape,Tr.lazyHard,show u+2-1 = u+1 by omega]
  have := h.2
  omega

end Offers

/-! ### Pairwise comparison for the two guarded levels -/

namespace Scan
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

abbrev pc (n : Nat) := ad sgFew n
abbrev area (eb m : Nat) := [(eb,eb+24*m)]
abbrev loopRegs := [Reg.x5,.x11,.x14,.x17]
variable {s v w : MachineState} {eb i j k m : Nat}

structure Geo (eb i m : Nat) : Prop where
  al : eb % 8 = 0
  hi : eb + 24*m ≤ 0x640000
  node : i < 512
  len : m ≤ 24

/-- After a first match the flag is sticky. On the clean path there
have been no writes, so the low links are still available for picking. -/
structure Check (s t : MachineState) (P : Prop) : Prop where
  iff : t.getReg .x17 = 0#64 ↔ s.getReg .x17 = 0#64 ∧ P
  same : t.getReg .x17 = 0#64 → ∀ a, t.getMem a = s.getMem a

theorem Check.trans {P Q : Prop} (a : Check s v P) (b : Check v w Q) : Check s w (P ∧ Q) :=
  ⟨by rw [b.iff,a.iff,and_assoc],fun h x => (b.same h x).trans (a.same (b.iff.mp h).1 x)⟩

theorem Check.imp {P Q : Prop} (a : Check s v P) (b : P ↔ Q) : Check s v Q :=
  ⟨a.iff.trans (and_congr_right (fun _ => b)),a.same⟩

def Match (s : MachineState) : Prop :=
  s.getMem (s.getReg .x14) = s.getReg .x28 ∧
  s.getMem (s.getReg .x14+8#64) = s.getReg .x29 ∧
  s.getMem (s.getReg .x11+24#64) = s.getReg .x30

shrincs_block b130 := symRun {} ((sgFewCode.drop 130).take 2) 0x3120#64 2
shrincs_block b132 := symRun {} ((sgFewCode.drop 132).take 2) 0x3128#64 2
shrincs_block b134 := symRun {} ((sgFewCode.drop 134).take 7) 0x3130#64 7
shrincs_block b141 := symRun {} ((sgFewCode.drop 141).take 2) 0x314c#64 2
shrincs_block b143 := symRun {} ((sgFewCode.drop 143).take 4) 0x3154#64 4
shrincs_block b147 := symRun {} ((sgFewCode.drop 147).take 2) 0x3164#64 2
shrincs_block b149 := symRun {} ((sgFewCode.drop 149).take 2) 0x316c#64 2
shrincs_block b151 := symRun {} ((sgFewCode.drop 151).take 2) 0x3174#64 2
shrincs_block b153 := symRun { noAlias := true } ((sgFewCode.drop 153).take 7) 0x317c#64 7
shrincs_block b160 := symRun {} ((sgFewCode.drop 160).take 3) 0x3198#64 3
shrincs_block b163 := symRun {} ((sgFewCode.drop 163).take 3) 0x31a4#64 3
shrincs_block b166 := symRun {} ((sgFewCode.drop 166).take 1) 0x31b0#64 1
shrincs_block b167 := symRun {} ((sgFewCode.drop 167).take 1) 0x31b4#64 1

theorem Geo.entry (g : Geo eb i m) {j : Nat} (hj : j < m) :
    Ok (W (eb+24*j)) ∧ Ok (W (eb+24*j) + 8#64) ∧ Ok (W (eb+24*j) + 16#64) ∧
    Ok (W (slot i j) + 24#64) := by
  obtain ⟨a,b,c,d⟩ := g
  simp only [W,ad8,slot]
  refine ⟨Sr.ok ?_ ?_,Sr.ok ?_ ?_,Sr.ok ?_ ?_,Sr.ok ?_ ?_⟩ <;> (try unfold MEMORY_BYTES) <;> omega

theorem test (g : Geo eb i m) (hj : j < m) (hk : k < m) (lt : j < k)
    (p : s.pc = pc 147) (x11 : s.getReg .x11 = W (slot i k))
    (x13 : s.getReg .x13 = W (eb+24*j)) (x14 : s.getReg .x14 = W (eb+24*k)) :
    ∃ t n, n ≤ 13 ∧ Stp emuSignImage sgFew n 160 [.x5,.x17] s t ∧
      MemEqOutside (area eb m) s t ∧ Check s t (¬ Match s) := by
  obtain ⟨o1,o2,o3,o4⟩ := g.entry hk
  have o5 := (g.entry hj).2.2.1
  rw [← x14] at o1 o2 o3
  rw [← x11] at o4
  rw [← x13] at o5
  have a := symRun_safe_sound b147 (CodeAt.sub codeAt_few 147 2 (by decide)) s p (by
    simp only [Result.obligsSafe,b147.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BitVec.add_zero]; exact o1)
  let t := b147.res.toState s
  have p1 : t.pc = if s.getMem (s.getReg .x14) = s.getReg .x28 then pc 149 else pc 160 := by
    simp [t,Result.toState_pc,b147.res,E.eval,CmpOp.eval,pc,ad]
    rfl
  by_cases a1 : s.getMem (s.getReg .x14) = s.getReg .x28
  case neg =>
    exact ⟨t,2,by decide,⟨a,by rw [p1,if_neg a1],by intro r hr; cases r <;> first | rfl | simp at hr⟩,
      fun _ _ => rfl,⟨by simp [Match,a1]; rfl,fun _ _ => rfl⟩⟩
  rw [if_pos a1] at p1
  have b := symRun_safe_sound b149 (CodeAt.sub codeAt_few 149 2 (by decide)) t p1 (by
    simp only [Result.obligsSafe,b149.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval]; exact o2)
  let u := b149.res.toState t
  have p2 : u.pc = if s.getMem (s.getReg .x14+8#64) = s.getReg .x29 then pc 151 else pc 160 := by
    simp [u,Result.toState_pc,b149.res,E.eval,CmpOp.eval,pc,ad]
    rfl
  by_cases a2 : s.getMem (s.getReg .x14+8#64) = s.getReg .x29
  case neg =>
    exact ⟨u,4,by decide,⟨a.trans b,by rw [p2,if_neg a2],by intro r hr; cases r <;> first | rfl | simp at hr⟩,
      fun _ _ => rfl,⟨by simp [Match,a2]; rfl,fun _ _ => rfl⟩⟩
  rw [if_pos a2] at p2
  have c := symRun_safe_sound b151 (CodeAt.sub codeAt_few 151 2 (by decide)) u p2 (by
    simp only [Result.obligsSafe,b151.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval]; exact o4)
  let v := b151.res.toState u
  have p3 : v.pc = if s.getMem (s.getReg .x11+24#64) = s.getReg .x30 then pc 153 else pc 160 := by
    simp [v,Result.toState_pc,b151.res,E.eval,CmpOp.eval,pc,ad]
    rfl
  by_cases a3 : s.getMem (s.getReg .x11+24#64) = s.getReg .x30
  case neg =>
    exact ⟨v,6,by decide,⟨(a.trans b).trans c,by rw [p3,if_neg a3],by intro r hr; cases r <;> first | rfl | simp at hr⟩,
      fun _ _ => rfl,⟨by simp [Match,a3]; rfl,fun _ _ => rfl⟩⟩
  rw [if_pos a3] at p3
  have d := symRun_safe_sound b153 (CodeAt.sub codeAt_few 153 7 (by decide)) v p3 (by
    simp only [Result.obligsSafe,b153.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval]
    refine ⟨?_,o3,o5⟩
    change s.getReg .x14 + 16#64 ≠ s.getReg .x13 + 16#64
    have := g.hi
    rw [x14,x13,W,ad8,ad8]
    exact ofN_ne (by omega) (by omega) (by omega))
  have e : (b153.res.toState v).getReg .x17 = 1#64 := rfl
  refine ⟨_,13,le_rfl,⟨((a.trans b).trans c).trans d,rfl,?_⟩,?_,⟨?_,fun h => absurd (e.symm.trans h) (by decide)⟩⟩
  · intro r hr; cases r <;> first | rfl | simp at hr
  · intro z hz
    have ne := hz (eb,eb+24*m) (by simp [area])
    dsimp only at ne
    have := g.hi
    have v14 : v.getReg .x14 = W (eb+24*k) := x14
    have v13 : v.getReg .x13 = W (eb+24*j) := x13
    have n1 : z ≠ W (eb+24*k+16) := by intro h; rw [h,tn (by unfold MEMORY_BYTES; omega)] at ne; omega
    have n2 : z ≠ W (eb+24*j+16) := by intro h; rw [h,tn (by unfold MEMORY_BYTES; omega)] at ne; omega
    simp only [Result.toState_getMem,b153.res,memEval,Addr.eval,E.eval,v14,v13,W,ad8,if_neg n1,if_neg n2]
    rfl
  · rw [e]; simp [Match,a1,a2,a3]

theorem bump (g : Geo eb i m) (hk : k < m) (p : s.pc = pc 160)
    (x11 : s.getReg .x11 = W (slot i k)) (x12 : s.getReg .x12 = W (slot i m))
    (x14 : s.getReg .x14 = W (eb+24*k)) :
    ∃ t, Steps emuSignImage s 3 3 t ∧ t.pc = (if k+1 < m then pc 147 else pc 163) ∧
      t.getReg .x11 = W (slot i (k+1)) ∧ t.getReg .x14 = W (eb+24*(k+1)) ∧
      RegsPreserved [.x11,.x14] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨_,_,hi,hm⟩ := g
  have add : s.getReg .x11 + 32#64 = W (slot i (k+1)) := by
    rw [x11,W,ad8]; congr 1
  have lt : (s.getReg .x11 + 32#64).ult (s.getReg .x12) = true ↔ k+1 < m := by
    rw [add,x12,BitVec.ult,tn (by unfold slot MEMORY_BYTES; omega),tn (by unfold slot MEMORY_BYTES; omega),
      decide_eq_true_eq]
    unfold slot; omega
  refine ⟨_,symRun_sound b160 (CodeAt.sub codeAt_few 160 3 (by decide)) s p trivial,
    ?_,?_,?_,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · simp only [Result.toState_pc,b160.res,E.eval,BinOp.eval,CmpOp.eval,lt]
    rfl
  · exact add
  · change s.getReg .x14 + 24#64 = _
    rw [x14,W,ad8]; congr 1

variable {es : List PEnt}

def NoPair (es : List PEnt) (j k : Nat) :=
  ∀ y, k ≤ y → y < es.length → (es.getD y default).v ≠ (es.getD j default).v

def Unique (es : List PEnt) (j : Nat) :=
  ∀ x, j ≤ x → x < es.length → NoPair es x (x+1)

structure Read (s : MachineState) (eb i : Nat) (es : List PEnt) : Prop where
  entries : s.getReg .x17 = 0#64 → ∀ y < es.length, Entry s eb i y (es.getD y default)

theorem Read.keep (a : Read s eb i es) (same : ∀ a, v.getMem a = s.getMem a)
    (flag : v.getReg .x17 = 0#64 → s.getReg .x17 = 0#64) : Read v eb i es := by
  constructor
  intro h y hy
  obtain ⟨l,r,b,p,q,z⟩ := a.entries (flag h) y hy
  exact ⟨(same _).trans l,(same _).trans r,(same _).trans b,
    (same _).trans p,(same _).trans q,(same _).trans z⟩

structure Inner (s : MachineState) (eb i j k : Nat) (es : List PEnt) extends Read s eb i es where
  ptr : s.getReg .x13 = W (eb+24*j)
  pos : s.getReg .x10 = W (slot i j)
  stop : s.getReg .x12 = W (slot i es.length)
  cur : s.getReg .x11 = W (slot i k)
  other : s.getReg .x14 = W (eb+24*k)
  val : s.getReg .x17 = 0#64 →
    s.getReg .x28 = s.getMem (W (eb+24*j)) ∧
    s.getReg .x29 = s.getMem (W (eb+24*j+8)) ∧
    s.getReg .x30 = s.getMem (W (slot i j+24))

theorem one (g : Geo eb i es.length) (h : Inner s eb i j k es)
    (lt : j < k) (hk : k < es.length) (p : s.pc = pc 147) :
    ∃ t n, n ≤ 16 ∧ Steps emuSignImage s n n t ∧ t.pc = (if k+1 < es.length then pc 147 else pc 163) ∧
      Inner t eb i j (k+1) es ∧ RegsPreserved loopRegs s t ∧ MemEqOutside (area eb es.length) s t ∧
      Check s t ((es.getD k default).v ≠ (es.getD j default).v) := by
  obtain ⟨v,n,hn,a,out,ch⟩ := test g (by omega : j < es.length) hk lt p h.cur h.ptr h.other
  obtain ⟨t,b,pt,x11,x14,r,m⟩ := bump g hk a.pc ((a.keep .x11).trans h.cur) ((a.keep .x12).trans h.stop)
    ((a.keep .x14).trans h.other)
  have regs : RegsPreserved loopRegs s t := a.regs.trans r (by decide) (by decide)
  have flag : t.getReg .x17 = 0#64 ↔ s.getReg .x17 = 0#64 ∧ ¬ Match s := by
    rw [r _ (by decide),ch.iff]
  have keep : ∀ z, t.getReg .x17 = 0#64 → t.getMem z = s.getMem z := fun z hz =>
    (m z).trans (ch.same ((r _ (by decide)).symm.trans hz) z)
  have rd : Read t eb i es := by
    constructor
    intro ht
    exact (h.toRead.keep (fun z => keep z ht) (fun _ => (flag.mp ht).1)).entries ht
  refine ⟨t,_,by omega,a.run.toSteps.trans b,pt,⟨rd,(regs _ (by decide)).trans h.ptr,
    (regs _ (by decide)).trans h.pos,(regs _ (by decide)).trans h.stop,x11,x14,?_⟩,regs,
    fun z hz => (m z).trans (out z hz),⟨flag.trans (and_congr_right ?_),fun h z => keep z h⟩⟩
  · intro ht
    rw [regs .x28 (by decide),regs .x29 (by decide),regs .x30 (by decide),keep _ ht,keep _ ht,keep _ ht]
    exact h.val (flag.mp ht).1
  · intro hs
    obtain ⟨a,b,c⟩ := h.val hs
    rw [Match,h.other,h.cur,a,b,c,W,ad8,ad8]
    exact not_congr (twin_iff (h.entries hs k hk) (h.entries hs j (by omega)))

theorem inner (g : Geo eb i es.length) : ∀ (n : Nat) {s : MachineState} {j k : Nat},
    k+n+1 = es.length → j < k → Inner s eb i j k es → s.pc = pc 147 →
    ∃ t c, c ≤ 16*(n+1) ∧ Steps emuSignImage s c c t ∧ t.pc = pc 163 ∧
      Inner t eb i j es.length es ∧ RegsPreserved loopRegs s t ∧ MemEqOutside (area eb es.length) s t ∧
      Check s t (NoPair es j k)
  | 0,s,j,k,h,lt,H,p => by
    obtain ⟨t,c,hc,r,q,I,R,M,C⟩ := one g H lt (by omega) p
    rw [if_neg (by omega)] at q
    rw [show k+1 = es.length by omega] at I
    refine ⟨t,c,hc,r,q,I,R,M,C.imp ⟨fun ne y lo hi => ?_,fun f => f k le_rfl (by omega)⟩⟩
    rwa [show y = k by omega]
  | n+1,s,j,k,h,lt,H,p => by
    obtain ⟨t,c,hc,r,q,I,R,M,C⟩ := one g H lt (by omega) p
    rw [if_pos (by omega)] at q
    obtain ⟨v,d,hd,r',q',I',R',M',C'⟩ := inner g n (by omega) (by omega) I q
    refine ⟨v,_,by omega,r.trans r',q',I',R.trans R' (fun _ h => h) (fun _ h => h),M.trans M',
      (C.trans C').imp ⟨?_,fun f => ⟨f k le_rfl (by omega),fun y l r => f y (by omega) r⟩⟩⟩
    rintro ⟨ne,f⟩ y l r
    by_cases eq : y = k
    · rwa [eq]
    exact f y (by omega) r

structure Outer (s : MachineState) (eb i j : Nat) (es : List PEnt) extends Read s eb i es where
  ptr : s.getReg .x13 = W (eb+24*j)
  pos : s.getReg .x10 = W (slot i j)
  stop : s.getReg .x12 = W (slot i es.length)

theorem first (g : Geo eb i es.length) (hj : j ≤ es.length) (H : Outer s eb i j es)
    (p : s.pc = pc 141) :
    ∃ t, Steps emuSignImage s 2 2 t ∧ t.pc = (if j+1 < es.length then pc 143 else pc 166) ∧
      t.getReg .x11 = W (slot i (j+1)) ∧ RegsPreserved [.x11] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hi := g.node
  have hm := g.len
  have add : s.getReg .x10 + 32#64 = W (slot i (j+1)) := by rw [H.pos,W,ad8]; congr 1
  have lt : (s.getReg .x10 + 32#64).ult (s.getReg .x12) = true ↔ j+1 < es.length := by
    rw [add,H.stop,BitVec.ult,tn (by unfold slot MEMORY_BYTES; omega),tn (by unfold slot MEMORY_BYTES; omega),
      decide_eq_true_eq]
    unfold slot; omega
  refine ⟨_,symRun_sound b141 (CodeAt.sub codeAt_few 141 2 (by decide)) s p trivial,
    ?_,add,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  simp only [Result.toState_pc,b141.res,E.eval,BinOp.eval,CmpOp.eval,Bool.not_eq_true',Bool.eq_false_iff,lt,ite_not]
  rfl

theorem outerStep (g : Geo eb i es.length) (hj : j+1 < es.length) (H : Outer s eb i j es)
    (p : s.pc = pc 141) :
    ∃ t c, c ≤ 9+16*(es.length-(j+1)) ∧ Steps emuSignImage s c c t ∧ t.pc = pc 141 ∧
      Outer t eb i (j+1) es ∧ RegsPreserved leafClob s t ∧ MemEqOutside (area eb es.length) s t ∧
      Check s t (NoPair es j (j+1)) := by
  obtain ⟨v,a,q,x,r,m⟩ := first g (by omega) H p
  rw [if_pos hj] at q
  have ptr := (r _ (by decide)).trans H.ptr
  have pos := (r _ (by decide)).trans H.pos
  have z := g.entry (by omega : j < es.length)
  have b := symRun_sound b143 (CodeAt.sub codeAt_few 143 4 (by decide)) v q (by
    simp only [Result.obligs,b143.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr,pos,BitVec.add_zero]
    exact ⟨safeAccessValid_accessValid z.2.2.2,safeAccessValid_accessValid z.2.1,safeAccessValid_accessValid z.1⟩)
  let w := b143.res.toState v
  have pw : w.pc = pc 147 := rfl
  have rw' : RegsPreserved [.x11,.x14,.x28,.x29,.x30] s w :=
    r.trans (SymState.regsPreserved (clob := [.x14,.x28,.x29,.x30]) (st := b143.res.st) rfl v _) (by decide) (by decide)
  have fw : w.getReg .x17 = s.getReg .x17 := rw' _ (by decide)
  have mw : ∀ a, w.getMem a = s.getMem a := m
  have I : Inner w eb i j (j+1) es := by
    refine ⟨H.toRead.keep mw (fun h => fw.symm.trans h),ptr,pos,(rw' _ (by decide)).trans H.stop,x,?_,?_⟩
    · change v.getReg .x13 + 24#64 = _
      rw [ptr,W,ad8]; congr 1
    intro _
    simp only [w,Result.toState_getReg,Result.toState_getMem,b143.res,E.eval,memEval,
      RegFile.get,ptr,pos,W,ad8,BinOp.eval]
    exact ⟨trivial,trivial,trivial⟩
  obtain ⟨t,c,hc,run,pt,J,rt,mt,ct⟩ := inner g (es.length-(j+2)) (by omega) (by omega) I pw
  have d := symRun_sound b163 (CodeAt.sub codeAt_few 163 3 (by decide)) t pt trivial
  have rd : RegsPreserved [.x10,.x13] t (b163.res.toState t) := SymState.regsPreserved rfl t _
  have x13 : t.getReg .x13 + 24#64 = W (eb+24*(j+1)) := by rw [J.ptr,W,ad8]; congr 1
  have x10 : t.getReg .x10 + 32#64 = W (slot i (j+1)) := by rw [J.pos,W,ad8]; congr 1
  refine ⟨_,6+c+3,by omega,((a.trans b).trans run).trans d,rfl,
    ⟨J.toRead.keep (fun _ => rfl) (fun h => h),x13,x10,J.stop⟩,
    (rw'.trans (c := leafClob) rt (by decide) (by decide)).trans rd (fun _ h => h) (by decide),
    fun z hz => (mt z hz).trans (mw z),⟨?_,?_⟩⟩
  · rw [← fw]; exact ct.iff
  · exact fun h z => (ct.same h z).trans (mw z)

theorem outer (g : Geo eb i es.length) : ∀ (n : Nat) {s : MachineState} {j : Nat},
    j+n = es.length → Outer s eb i j es → s.pc = pc 141 →
    ∃ t c, c ≤ 2+9*n+8*n*(n-1) ∧ Steps emuSignImage s c c t ∧ t.pc = pc 166 ∧
      RegsPreserved leafClob s t ∧ MemEqOutside (area eb es.length) s t ∧ Check s t (Unique es j) := by
  intro n
  induction n with
  | zero =>
    intro s j h H p
    obtain ⟨t,a,q,_,r,m⟩ := first g (by omega) H p
    rw [if_neg (by omega)] at q
    exact ⟨_,2,by decide,a,q,r.mono (by decide),fun a _ => m a,
      ⟨by rw [r _ (by decide),and_iff_left (show Unique es j from fun x l u => by omega)],fun _ => m⟩⟩
  | succ n ih =>
    intro s j h H p
    by_cases hn : n = 0
    · obtain ⟨t,a,q,_,r,m⟩ := first g (by omega) H p
      rw [if_neg (by omega)] at q
      have uniq : Unique es j := fun x l u y a b => by omega
      exact ⟨_,2,by omega,a,q,r.mono (by decide),fun a _ => m a,
        ⟨by rw [r _ (by decide),and_iff_left uniq],fun _ => m⟩⟩
    obtain ⟨t,c,hc,r,q,I,R,M,C⟩ := outerStep g (by omega) H p
    obtain ⟨v,d,hd,r',q',R',M',C'⟩ := ih (by omega) I q
    have bill : 8*(n+1)*(n+1-1) = 8*n*(n-1)+16*n := by
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel]; ring
    refine ⟨v,_,by omega,r.trans r',q',R.trans R' (fun _ h => h) (fun _ h => h),M.trans M',
      (C.trans C').imp ⟨?_,fun f => ⟨f j le_rfl (by omega),fun y l r => f y (by omega) r⟩⟩⟩
    rintro ⟨ne,f⟩ y l r
    by_cases eq : y = j
    · rwa [eq]
    exact f y (by omega) r

theorem unique_iff (es : List PEnt) : Unique es 0 ↔ (es.map PEnt.v).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem]
  simp only [List.length_map,List.getElem_map]
  constructor
  · intro h x y hx hy lt eq
    apply h x (by omega) hx y lt hy
    simpa [List.getD,hx,hy] using eq.symm
  · intro h x _ hx y lt hy eq
    exact h x y hx hy lt (by simpa [List.getD,hx,hy] using eq.symm)

theorem run (g : Geo eb i es.length) (data : Read s eb i es) (p : s.pc = pc 134)
    (x8 : s.getReg .x8 = W i) (x13 : s.getReg .x13 = W eb)
    (x25 : s.getReg .x25 = W es.length) (zero : s.getReg .x17 = 0#64) :
    ∃ t c, c ≤ 4642 ∧ Steps emuSignImage s c c t ∧ Ret s t leafClob (area eb es.length) ∧
      (t.getReg .x17 = 0#64 ↔ (es.map PEnt.v).Nodup) ∧
      (t.getReg .x17 = 0#64 → ∀ a, t.getMem a = s.getMem a) := by
  have a := symRun_sound b134 (CodeAt.sub codeAt_few 134 7 (by decide)) s p trivial
  let v := b134.res.toState s
  have rv : RegsPreserved leafClob s v := SymState.regsPreserved rfl s _
  have mv : ∀ a, v.getMem a = s.getMem a := fun _ => rfl
  have sc : ∀ a n : Nat, W a <<< n = W (a*2^n) := by
    intro a n
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.mod_mul_mod]
  have x10 : v.getReg .x10 = W (slot i 0) := by
    change (s.getReg .x8 <<< 10) + 0x640000#64 = _
    rw [x8,sc,ad8]; apply congrArg W; unfold slot; omega
  have x12 : v.getReg .x12 = W (slot i es.length) := by
    change (s.getReg .x8 <<< 10) + 0x640000#64 + (s.getReg .x25 <<< 5) = _
    rw [x8,x25,sc,sc,ad8,ad8]; apply congrArg W; unfold slot; omega
  have O : Outer v eb i 0 es := ⟨data.keep mv (fun h => h),x13,x10,x12⟩
  obtain ⟨t,c,hc,r,q,R,M,C⟩ := outer g es.length (by omega) O rfl
  have z := symRun_sound b166 (CodeAt.sub codeAt_few 166 1 (by decide)) t q trivial
  have price := Nat.mul_le_mul (Nat.mul_le_mul_left 8 g.len) (Nat.sub_le_sub_right g.len 1)
  have := g.len
  have reg := rv.trans (c := leafClob) R (fun _ h => h) (fun _ h => h)
  refine ⟨_,7+c+1,by omega,(a.trans r).trans z,⟨?_,?_,fun x hx => (M x hx).trans (mv x)⟩,
    ?_,fun h x => (C.same h x).trans (mv x)⟩
  · simp only [Result.toState_pc,b166.res,E.eval,BinOp.eval,reg .x1 (by decide)]
    rfl
  · exact reg.trans (SymState.regsPreserved (clob := []) (st := b166.res.st) rfl t _) (fun _ h => h) (by decide)
  · change t.getReg .x17 = 0#64 ↔ _
    rw [C.iff,unique_iff,show v.getReg .x17 = 0#64 from zero,and_iff_right rfl]

variable {T : Tab} {u pos : Nat}

abbrev arrays := [(MS_SA,MS_HN),(MS_SB,0x5b8000)]
abbrev twArea (T : Tab) := (T.F+120,T.F+128) :: arrays

/-- On the clean path the sorter preserves all aligned entry words. -/
def Stable (s t : MachineState) := ∀ a, a % 8 = 0 →
    (0x110000 ≤ a ∧ a < 0x130000 ∨ 0x190000 ≤ a ∧ a < 0x58c000 ∨
      0x640000 ≤ a ∧ a < 0x730000) → gm t a = gm s a

theorem Stable.trans (h : Stable s v) (g : Stable v w) : Stable s w :=
  fun a ha r => (g a ha r).trans (h a ha r)
theorem stableEq (h : ∀ a, v.getMem a = s.getMem a) : Stable s v := fun _ _ _ => h _

theorem stableSave (ht : TabOK T) (h : MemEqOutside [(T.F+120,T.F+128)] s v) : Stable s v := by
  intro a ha r
  have := ht.F
  exact out_at h (by unfold MEMORY_BYTES; omega) (by simp; omega)

structure ListAt (T : Tab) (s : MachineState) (i : Nat) (es : List PEnt) : Prop where
  nd : T.Nd i
  cnt : gm s (Tab.sa i) = W es.length
  small : es.length ≤ cc T i
  room : es.length ≤ T.room i
  vals : EntsAt s (T.eb i) (es.map lowEnt)
  plain : i < T.tip0/2 → ∀ e ∈ es, nodeHiBit e.v = 0
  slots : T.tip0/2 ≤ i → Slots s i es
  /-- SRCH: the twin field is 0 or 1 (our native sort is `Compact.CODE_sort`, which needs it). -/
  us : ∀ j < es.length, fld 48 s (T.eb i) j ≤ 1

theorem ListAt.ent (h : ListAt T s i es) (hj : j < es.length) :
    EntAt s (T.eb i) j (lowEnt (es.getD j default)) := by
  rw [← get_low]; exact h.vals j (by simpa)

theorem ListAt.move (h : ListAt T s i es) (ht : TabOK T) (bd : T.tip0 ≤ 256)
    (keep : Stable s v) : ListAt T v i es := by
  have hi := h.nd.2
  obtain ⟨al,lo,up⟩ := (ht.eb _ h.nd).2
  have len := h.room
  refine ⟨h.nd,(keep _ (by unfold Tab.sa; omega) (by unfold Tab.sa; omega)).trans h.cnt,h.small,h.room,
    ?_,h.plain,?_,?_⟩
  · intro j hj
    obtain ⟨⟨a,b,c⟩,d,e⟩ := h.vals j hj
    rw [List.length_map] at hj
    refine ⟨⟨(keep _ (by omega) (by omega)).trans a,(keep _ (by omega) (by omega)).trans b,c⟩,?_,e⟩
    unfold lw
    have e := keep (T.eb i+24*j+16) (by omega) (by omega)
    unfold gm at e; rw [e]; exact d
  intro hg j hj
  obtain ⟨n,b,x,y,z⟩ := h.slots hg j hj
  simp only [W,ad8] at y z ⊢
  unfold slot at *
  exact ⟨n,(keep _ (by unfold slot; omega) (by unfold slot; omega)).trans b,(keep _ (by unfold slot; omega) (by unfold slot; omega)).trans x,
    by rw [ad8]; exact (keep _ (by unfold slot; omega) (by unfold slot; omega)).trans y,
    by rw [ad8]; exact (keep _ (by unfold slot; omega) (by unfold slot; omega)).trans z⟩
  intro j hj
  have e := keep (T.eb i+24*j+16) (by omega) (by omega)
  unfold fld lw
  unfold gm at e; rw [e]; exact h.us j hj

theorem ListAt.entries (h : ListAt T s i es) (hi : i < T.tip0/2) : EntsAt s (T.eb i) es := by
  intro j hj
  obtain ⟨⟨x,y,_⟩,z⟩ := h.ent hj
  exact ⟨⟨x.trans (low_limb _).1,y.trans (low_limb _).2,h.plain hi _ (getD_mem hj)⟩,z⟩

open Classical in
/-- SRCH: SR's `sortBoth` (private there): 898's sort or our compact one. -/
theorem sortBothU {image : Image} {b : Word} (hc : SortBody image b) {s : MachineState} {a c eb m : Nat} (g : Sr.Geo a c eb m) (hpc : s.pc = b) (r25 : s.getReg .x25 = BitVec.ofNat 64 m)
    (r10 : s.getReg .x10 = BitVec.ofNat 64 a) (r11 : s.getReg .x11 = BitVec.ofNat 64 c) (r13 : s.getReg .x13 = BitVec.ofNat 64 eb) (r17 : s.getReg .x17 = 0#64)
    (flag : ∀ j < m, (s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16))).toNat / 2^48 % 256 < 2) :
    ∃ t k, k ≤ Nat.clog 2 m * (16 * m + 21) + 36 * m + 3 ∧ SafeSteps image s k k t ∧
      t.getReg .x17 = (if ∃ j < m, Dup (keyAt s eb) m j then 1#64 else 0#64) ∧
      (∀ j < m, t.getMem (BitVec.ofNat 64 (eb + 24 * j)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j)) ∧
        t.getMem (BitVec.ofNat 64 (eb + 24 * j + 8)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j + 8)) ∧
        t.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) ||| if Dup (keyAt s eb) m j then tbit else 0#64) ∧
      Ret s t leafClob [(a, a + 8 * m), (c, c + 8 * m), (eb, eb + 24 * m)] := by
  rcases hc with hc | hc
  · exact Sr.sort_spec hc g hpc r25 r10 r11 r13 r17
  obtain ⟨t, k, hk, hr, hx, he, hret⟩ := Compact.sort_spec hc g hpc r25 r10 r11 r13 r17
  refine ⟨t, k, hk, hr, hx, fun j hj => ?_, hret⟩
  obtain ⟨h0, h1, h2⟩ := he j hj
  refine ⟨h0, h1, ?_⟩
  rw [h2]
  by_cases hd : Dup (keyAt s eb) m j
  · rw [if_pos hd, if_pos hd]
    exact Compact.setTbit_eq_or_tbit _ (flag j hj)
  · rw [if_neg hd, if_neg hd, BitVec.or_zero]

theorem sorted (ht : TabOK T) (lim : Lim T) (h : ListAt T s i es) (hi : i < T.tip0/2)
    (p : s.pc = ad (ad bS 495) 6)
    (x10 : s.getReg .x10 = W MS_SA) (x11 : s.getReg .x11 = W MS_SB)
    (x13 : s.getReg .x13 = W (T.eb i)) (x17 : s.getReg .x17 = 0#64)
    (x25 : s.getReg .x25 = W es.length) :
    ∃ t c, c ≤ srtC (cc T i) ∧ Steps emuSignImage s c c t ∧
      Ret s t leafClob ((T.eb i,T.eb i+24*es.length)::arrays) ∧
      (t.getReg .x17 = 0#64 ↔ (es.map PEnt.v).Nodup) ∧ (t.getReg .x17 = 0#64 → Stable s t) := by
  classical
  have cs : SortBody emuSignImage (ad (ad bS 495) 6) := srAtU.sort
  have size := h.small.trans (cc_le ht lim h.nd).2
  have hl := h.room
  obtain ⟨al,lo,up⟩ := (ht.eb _ h.nd).2
  obtain ⟨t,c,hc,r,t17,tE,tp,tr,tm⟩ := sortBothU cs (s := s)
    (sort_geo ht h.nd h.room size).1 p x25 x10 x11 x13 x17 (fun j hj => by
      have := h.us j hj
      unfold fld lw at this
      omega)
  have iff : t.getReg .x17 = 0#64 ↔ (es.map PEnt.v).Nodup := by
    rw [t17,nodup_iff]
    split_ifs with d
    · obtain ⟨j,hj,y⟩ := d
      exact iff_of_false (by decide) (fun f => f j hj ((dup_iff (h.entries hi) hj).mp y))
    · exact iff_of_true rfl fun j hj tj => d ⟨j,hj,(dup_iff (h.entries hi) hj).mpr tj⟩
  have := srtC_mono h.small
  unfold srtC at this ⊢
  have hi' := h.room
  obtain ⟨al,lo,up⟩ := (ht.eb _ h.nd).2
  refine ⟨t,c,by omega,r.toSteps,⟨tp,tr,?_⟩,iff,?_⟩
  · apply out_sub tm
    simp only [arrays,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,exists_eq_or_imp,exists_eq_left,MS_SA,MS_SB,MS_HN]
    omega
  intro z a ha rg
  by_cases mid : T.eb i ≤ a ∧ a < T.eb i+24*es.length
  · let j := (a-T.eb i)/24
    have hj : j < es.length := by unfold j; omega
    obtain ⟨l,r,w⟩ := tE j hj
    rw [if_neg (fun d => (nodup_iff es).mp (iff.mp z) j hj ((dup_iff (h.entries hi) hj).mp d)),
      BitVec.or_zero] at w
    have cases' : a = T.eb i+24*j ∨ a = T.eb i+24*j+8 ∨ a = T.eb i+24*j+16 := by unfold j; omega
    rcases cases' with eq | eq | eq <;> rw [eq] <;> assumption
  exact out_at tm (by unfold MEMORY_BYTES; omega)
    (by simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,MS_SA,MS_SB]; omega)

shrincs_block jump498 := symRun {} ((sgTwins.drop 3).take 1) 0x1b40#64 1
shrincs_block restore := symRun {} ((sgTwins.drop 2).take 1) 0x1b3c#64 1
shrincs_block setup := symRun {} ((sgTwins.drop 4).take 2) 0x1b44#64 2

theorem dispatch (hi : i < 512) {tips : Nat} (ht : tips ≤ 256)
    (p : s.pc = ad (ad bS 495) 2) (sp : Ok (s.getReg .x2 + 120#64))
    (flag : s.getReg .x23 = 127#64) (x8 : s.getReg .x8 = W i) (x20 : s.getReg .x20 = W tips) :
    ∃ t, Steps emuSignImage s 6 6 t ∧ t.pc = (if i < tips/2 then pc 167 else pc 134) ∧
      t.getReg .x1 = s.getMem (s.getReg .x2+120#64) ∧ t.getReg .x17 = 0#64 ∧
      RegsPreserved [.x1,.x5,.x17] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have a := symRun_sound restore (CodeAt.sub srAtU.twins 2 1 (by decide)) s p (by
    simp only [Result.obligs,restore.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]; exact safeAccessValid_accessValid sp)
  let t := restore.res.toState s
  have b := symRun_sound jump498 (CodeAt.sub srAtU.twins 3 1 (by decide)) t rfl trivial
  let v := jump498.res.toState t
  have c := symRun_sound b130 (CodeAt.sub codeAt_few 130 2 (by decide)) v rfl trivial
  let w := b130.res.toState v
  have pw : w.pc = pc 132 := by
    have := show v.getReg .x23 = 127#64 from flag
    simp only [w,Result.toState_pc,b130.res,E.eval,CmpOp.eval,this]; rfl
  have d := symRun_sound b132 (CodeAt.sub codeAt_few 132 2 (by decide)) w pw trivial
  refine ⟨_,((a.trans b).trans c).trans d,?_,rfl,rfl,?_,fun _ => rfl⟩
  · have x : w.getReg .x8 = W i := x8
    have y : w.getReg .x20 = W tips := x20
    simp only [Result.toState_pc,b132.res,E.eval,BinOp.eval,CmpOp.eval,x,y,BitVec.ult,
      BitVec.toNat_ushiftRight,BitVec.reduceToNat,Nat.reduceMod,Nat.shiftRight_eq_div_pow,W,
      bv_ofNat_toNat_of_lt (show i < 2^64 by omega),
      bv_ofNat_toNat_of_lt (show tips < 2^64 by omega),decide_eq_true_eq]
    rfl
  · intro r hr; cases r <;> first | rfl | simp at hr

theorem checked (tbl : Table T u pos) (ht : TabOK T) (lim : Lim T) (h : ListAt T s i es)
    (p : s.pc = if i < T.tip0/2 then pc 167 else pc 134)
    (x8 : s.getReg .x8 = W i) (x13 : s.getReg .x13 = W (T.eb i)) (x17 : s.getReg .x17 = 0#64)
    (x25 : s.getReg .x25 = W es.length) :
    ∃ t c, c ≤ srtC (cc T i)+4642 ∧ Steps emuSignImage s c c t ∧
      Ret s t leafClob ((T.eb i,T.eb i+24*es.length)::arrays) ∧
      (t.getReg .x17 = 0#64 ↔ (es.map PEnt.v).Nodup) ∧ (t.getReg .x17 = 0#64 → Stable s t) := by
  split at p <;> rename_i cond
  · have a := symRun_sound b167 (CodeAt.sub codeAt_few 167 1 (by decide)) s p trivial
    let v := b167.res.toState s
    have b := symRun_sound setup (CodeAt.sub srAtU.twins 4 2 (by decide)) v rfl trivial
    let w := setup.res.toState v
    have regs : RegsPreserved [.x10,.x11] s w := by intro r hr; cases r <;> first | rfl | simp at hr
    have mem : ∀ a, w.getMem a = s.getMem a := fun _ => rfl
    obtain ⟨t,c,hc,r,ret,iff,mem'⟩ := sorted ht lim (h.move ht tbl.small.2.1 (stableEq mem)) cond rfl
      rfl rfl x13 x17 x25
    exact ⟨t,3+c,by omega,(a.trans b).trans r,⟨ret.1,regs.trans ret.2.1 (by decide) (fun _ h => h),
      fun z hz => (ret.2.2 z hz).trans (mem z)⟩,iff,fun z => (stableEq mem).trans (mem' z)⟩
  have cap : es.length ≤ 24 := by
    have x := h.small
    unfold cc at x
    split at x <;> rename_i hi
    · exact x.trans (tbl.half _ (by omega) hi)
    rw [tbl.nonces] at x; omega
  have hi := h.nd.2
  have bd := tbl.small
  obtain ⟨al,lo,up⟩ := (ht.eb _ h.nd).2
  have room := h.room
  have data : Read s (T.eb i) i es := ⟨fun _ j hj => (h.slots (by omega) j hj).entry (h.ent hj)⟩
  obtain ⟨t,c,hc,r,ret,iff,mem⟩ := run ⟨al,by omega,by omega,cap⟩ data p x8 x13 x25 x17
  exact ⟨_,_,by omega,r,⟨ret.1,ret.2.1,out_sub ret.2.2 (fun z hz =>
    ⟨z,(by simp [area] at hz; simp [arrays,hz]),le_rfl,le_rfl⟩)⟩,
    iff,fun z => stableEq (mem z)⟩

theorem call (tbl : Table T u pos) (h : TabOK T) (lim : Lim T) (l : ListAt T s i es)
    (e : Env T s) (hA : AtN T s i) (hpc : s.pc = ad bS 495) (r25 : s.getReg .x25 = W es.length) :
    ∃ t n k, n ≤ k ∧ k ≤ srtC (cc T i)+4658 ∧ Steps emuSignImage s n k t ∧
      Ret s t leafClob (RetryWr T) ∧ (t.getReg .x17 = 0#64 ↔ (es.map PEnt.v).Nodup) ∧
      (t.getReg .x17 = 0#64 → Stable s t) := by
  have hi := l.nd
  have start : CodeAt emuSignImage (ad bS 495) (CODE_ms_twins.take 3) := by
    have H := CodeAt.sub srAtU.twins 0 3 (by decide)
    rw [Nat.mul_zero,BitVec.add_zero] at H; exact H
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hSA : MS_SA = 0x146000 := rfl
  have hSB : MS_SB = 0x58c000 := rfl
  have hHN : MS_HN = 0x172000 := rfl
  obtain ⟨F8, F0, F1⟩ := h.F
  obtain ⟨-, e8, e0, e1⟩ := h.eb i hi
  -- save ra
  have r0 := symRun_reloc tw0 rfl (CodeAt.sub start 0 1 (by decide)) s (hpc.trans (BitVec.add_zero _).symm)
    (by simp only [Result.obligs, tw0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]; rw [e.sp]; exact (ad8 T.F 120).symm ▸ ok (by omega) (by omega))
  have p0 : tw0.res.pc.eval s + (ad bS 495 + BitVec.ofNat 64 (4 * 0) - 0x1000#64) = ad (ad bS 495) 1 := by dsimp only [tw0.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  rw [p0] at r0
  have g0 : RegsPreserved [] s (tw0.res.st.toState s (ad (ad bS 495) 1)) := SymState.regsPreserved rfl s _
  have m0 : ∀ a, (tw0.res.st.toState s (ad (ad bS 495) 1)).getMem a = if a = BitVec.ofNat 64 (T.F + 120) then s.getReg .x1 else s.getMem a := fun a => by
    rw [← ad8, ← e.sp]; rfl
  have q0 : (tw0.res.st.toState s (ad (ad bS 495) 1)).pc = ad (ad bS 495) 1 := rfl
  generalize tw0.res.st.toState s (ad (ad bS 495) 1) = s0 at *
  have o0 : MemEqOutside [(T.F + 120, T.F + 128)] s s0 := memOut m0 (by omega) (by omega)
  -- ms_base
  obtain ⟨s1, r1, q1, ra1, g1, m1⟩ := callS (i := 1) start rfl rfl s0 q0
  have k1 : ∀ r, r ≠ .x1 → s1.getReg r = s.getReg r := fun r hr => (g1 r (by simpa using hr)).trans (g0 r (by simp))
  have o1 : MemEqOutside [(T.F + 120, T.F + 128)] s s1 := fun a ha => (m1 a).trans (o0 a ha)
  have e1' : ∀ k < 8, s1.getMem (BitVec.ofNat 64 (T.row i + 8 * k)) = T.w i.log2 k := fun k hk => by
    have h1 := log2_lt h hi
    have h2 := h.tb
    have h3 := (h.tbo (T.row i + 8 * k) (by unfold Tab.row; omega) (by unfold Tab.row; omega)).1
    unfold Scr at h3
    rw [o1 _ (fun r hr => by rw [List.mem_singleton.mp hr, tn (by unfold Tab.row; omega)]; dsimp only; omega)]
    exact rowW h e hi hk
  have q1' : s1.pc = ad bS 361 := by
    rw [q1]; unfold ad; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  obtain ⟨s2, r2, x13, q2, g2, m2⟩ := sharedBase srAtU.toSrShared h hi (e1' 0 (by omega)) (e1' 1 (by omega)) ⟨(k1 _ (by decide)).trans hA.1, (k1 _ (by decide)).trans hA.2⟩ q1'
  rw [ra1, adEven start] at q2
  have k2 : ∀ r ∉ [Reg.x1, .x5, .x6, .x13], s2.getReg r = s.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (g2 r (by simp [hr])).trans (k1 r hr.1)
  have o2 : MemEqOutside [(T.F + 120, T.F + 128)] s s2 := fun a ha => (m2 a).trans (o1 a ha)
  have l2 : s2.getMem (s2.getReg .x2 + 120#64) = s.getReg .x1 := by rw [k2 _ (by decide), e.sp]; exact (congrArg s2.getMem (ad8 T.F 120)).trans (by rw [m2, m1, m0, if_pos rfl])
  -- restore ra, set the registers of the sort
  have bd := tbl.small.2.1
  have up := hi.2
  obtain ⟨s3,r3,q3,x1,x17,g3,m3⟩ := dispatch (by omega : i < 512) bd q2
    (by rw [k2 _ (by decide),e.sp]; exact (ad8 T.F 120).symm ▸ Sr.ok (by omega) (by omega))
    ((k2 _ (by decide)).trans (e.s7.trans (by rw [tbl.few]; rfl)))
    ((k2 _ (by decide)).trans hA.1) ((k2 _ (by decide)).trans e.s4)
  rw [l2] at x1
  have o3 : MemEqOutside [(T.F+120,T.F+128)] s s3 := fun a ha => (m3 a).trans (o2 a ha)
  have st := stableSave h o3
  obtain ⟨t,c,hc,r4,⟨tp,tr,tm⟩,iff,mem⟩ := checked tbl h lim (l.move h bd st) q3
    ((g3 _ (by decide)).trans ((k2 _ (by decide)).trans hA.1)) ((g3 _ (by decide)).trans x13) x17
    ((g3 _ (by decide)).trans ((k2 _ (by decide)).trans r25))
  refine ⟨t,_,_,?_,?_,(((r0.trans r1.toSteps).trans r2.toSteps).trans r3).trans r4,
    ⟨by rw [tp,x1],?_,?_⟩,iff,fun z => st.trans (mem z)⟩
  · simp only [tw0.res]; omega
  · simp only [tw0.res]; omega
  · intro r hr
    rw [tr r hr]
    by_cases c : r = .x1
    · rw [c,x1]
    simp only [leafClob,List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
    rw [g3 r (by simp [hr,c]),k2 r (by simp [hr,c])]
  · have x := l.room
    have : RETRY_END = 0x610000 := rfl
    exact (out_sub o3 (by simp [RetryWr])).trans
      (out_sub tm (by
        simp only [arrays,RetryWr,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
          exists_eq_or_imp,exists_eq_left]; omega))

end Scan

namespace Scan
variable {T : Tab} {u pos i j k rd : Nat} {s v : MachineState} {t : Tr} {st : PSt} {es : List PEnt}

theorem depth (tbl : Table T u pos) (hi : 1 ≤ i) (hk : i.log2 + k = u+2) :
    (i < T.tip0/2 ↔ 1 < k) ∧ (i < T.tip0 ↔ 0 < k) := by
  rw [tbl.tips, show 2^(u+2)/2 = 2^(u+1) by rw [pow_succ]; omega,
    ← Nat.log2_lt (by omega : i ≠ 0), ← Nat.log2_lt (by omega : i ≠ 0)]
  omega

theorem here (tbl : Table T u pos) (f : TopE.Sits T t i) (hi : 1 ≤ i) (hk : i.log2 + k = u+2)
    (l : Stored T s t i k rd st) (ev : Even t st) (ne : i ≠ 1) : ListAt T s i st.es := by
  obtain ⟨n,x⟩ := l.node ne
  have cap := Even.capZ ev
  have a : T.Nd i ∧ t.cap = cc T i := by
    cases t with
    | tip => obtain ⟨a,b,c⟩ := f; exact ⟨⟨by omega,b⟩,by simp [Tr.cap,cc,if_neg (by omega : ¬ i < T.tip0),c]⟩
    | join => have b := f.2.1; exact ⟨⟨by omega,by omega⟩,by simp [Tr.cap,cc,b,f.2.2.1 ne]⟩
  have := (depth tbl hi hk).1
  refine ⟨a.1,by simpa using n.cnt,cap.trans_eq a.2,by simpa using n.room,n.ents,?_,?_,?_⟩
  · intro h; rwa [Extra,if_neg (by omega)] at x
  · intro h; rwa [Extra,if_pos (by omega)] at x
  · intro j hj
    rcases n.us j (by simpa using hj) with h | ⟨h, _⟩ <;> omega

theorem lists (tbl : Table T u pos) : ∀ {t : Tr} {st : PSt} {i k rd j : Nat} {es : List PEnt},
    TopE.Sits T t i → 1 ≤ i → i.log2 + k = u+2 → Stored T s t i k rd st → Even t st →
    AtE st i j es → j ≠ 1 → ListAt T s j es
  | .tip _, .tip _, _, _, _, _, _, f, hi, hk, l, ev, h, ne => by
    obtain ⟨rfl,rfl⟩ := h; exact here tbl f hi hk l ev ne
  | .join .., .join .., i,k,rd,j,es,f,hi,hk,l,ev,h,ne => by
    rcases h with ⟨rfl,rfl⟩ | h | h
    · exact here tbl f hi hk l ev ne
    · have := (depth tbl hi hk).2.mp f.2.1
      exact lists tbl f.2.2.2.2.2.1 (by omega)
        (by rw [show 2*i = 2*i+0 from rfl,log2_kid hi (by omega)]; omega)
        ⟨l.lazy.2.2.2.2.2.1,l.extra.2.1⟩ ev.2.2.2.1 h ne
    · have := (depth tbl hi hk).2.mp f.2.1
      exact lists tbl f.2.2.2.2.2.2 (by omega)
        (by rw [log2_kid hi (by omega)]; omega)
        ⟨l.lazy.2.2.2.2.2.2,l.extra.2.2⟩ ev.2.2.2.2 h ne
  | .tip _, .join .., _,_,_,_,_,_,_,_,_,e,_,_ => e.elim
  | .join .., .tip _, _,_,_,_,_,_,_,_,_,e,_,_ => e.elim

theorem existsAt : ∀ {t : Tr} {st : PSt} {i j : Nat}, TopE.Sits T t i → Even t st →
    Sub i j → j < 2*T.tip0 → ∃ es, AtE st i j es
  | .tip _, .tip es, i, j, f, _, ⟨k, hk⟩, hj => by
    refine ⟨es, ?_, rfl⟩
    cases k with
    | zero => simpa using hk
    | succ k =>
      have h1 := Nat.div_mul_le_self j (2 ^ (k + 1))
      have h2 : 2 ≤ 2 ^ (k + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := k); omega
      rw [hk] at h1
      have := Nat.mul_le_mul_left i h2
      have := f.1
      omega
  | .join .., .join es l r _ _, i, j, f, la, ⟨k, hk⟩, hj => by
    obtain ⟨f1, f2, -, -, -, fl, fr⟩ := f
    obtain ⟨-, -, -, ll, lr⟩ := la
    cases k with
    | zero => exact ⟨es, .inl ⟨by simpa using hk, rfl⟩⟩
    | succ k =>
      rw [pow_succ, ← Nat.div_div_eq_div_mul] at hk
      rcases Nat.mod_two_eq_zero_or_one (j / 2 ^ k) with h | h
      · obtain ⟨e, he⟩ := existsAt fl ll ⟨k, by omega⟩ hj; exact ⟨e, .inr (.inl he)⟩
      · obtain ⟨e, he⟩ := existsAt fr lr ⟨k, by omega⟩ hj; exact ⟨e, .inr (.inr he)⟩
  | .tip _, .join .., _, _, _, l, _, _ => l.elim
  | .join .., .tip _, _, _, _, l, _, _ => l.elim

theorem subtree : ∀ {st : PSt} {i j : Nat} {es : List PEnt}, AtE st i j es → Sub i j
  | .tip _, _,_,_,⟨rfl,_⟩ => Sub.reflZ _
  | .join .., i,j,_,h => by
    rcases h with ⟨rfl,-⟩|h|h
    · exact Sub.reflZ _
    · exact Sub.upZ (e:=0) (by decide) (subtree h)
    · exact Sub.upZ (e:=1) (by decide) (subtree h)

theorem unique : ∀ {st : PSt} {i j : Nat} {es fs : List PEnt}, 1 ≤ i →
    AtE st i j es → AtE st i j fs → es = fs
  | .tip _,_,_,_,_,_,h,g => h.2.trans g.2.symm
  | .join ..,i,j,_,_,hi,h,g => by
    rcases h with ⟨rfl,rfl⟩|h|h <;> rcases g with ⟨h',rfl⟩|g|g
    · rfl
    · have := (subtree g).geZ; omega
    · have := (subtree g).geZ; omega
    · have := (subtree h).geZ; omega
    · exact unique (by omega) h g
    · exact (Sub.neZ hi (subtree h) (subtree g)).elim
    · have := (subtree h).geZ; omega
    · exact (Sub.neZ hi (subtree g) (subtree h)).elim
    · exact unique (by omega) h g

structure Rows (T : Tab) (s : MachineState) (st : PSt) : Prop where
  ex : ∀ i, T.Nd i → ∃ es, AtE st 1 i es
  row : ∀ i es, AtE st 1 i es → i ≠ 1 → ListAt T s i es

theorem Rows.move (l : Rows T s st) (tbl : Table T u pos) (h : TabOK T) (m : Stable s v) :
    Rows T v st := ⟨l.ex,fun i es a b => (l.row i es a b).move h tbl.small.2.1 m⟩

open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

/-- SRCH: the shared slices of words 39..100 (SR's `tR`, `tV`, ...) on our native search. -/
theorem code : SearchAt emuSignImage bS (CODE_ms_search.take 101) := srAtU.search.cut62
/-- SRCH: words 0..100 as one list (calls and alignment). -/
theorem codeF : CodeAt emuSignImage bS SavedEntry.natTop := natSite.top

theorem row (tbl : Table T u pos) (hT : TabOK T) (hL : Lim T) (E : Env T s)
    (l : ListAt T s i es) (hA : AtN T s i) (hpc : s.pc = ad bS 74) :
    ∃ v n' k', n' ≤ k' ∧ k' ≤ srtC (cc T i) + 5 + 4658 ∧ Steps emuSignImage s n' k' v ∧
      Env T v ∧ RegsPreserved twCl s v ∧ MemEqOutside (RetryWr T) s v ∧
      v.getReg .x8 = s.getReg .x8 ∧ v.getReg .x9 = s.getReg .x9 ∧ v.getReg .x27 = s.getReg .x27 ∧
      (v.pc = ad bS 79 ∧ Stable s v ∧ (es.map PEnt.v).Nodup ∨
       v.pc = ad bS 116 ∧ ¬ (es.map PEnt.v).Nodup) := by
  have nd := l.nd
  classical
  obtain ⟨t8, t512⟩ := hT.tip0
  obtain ⟨F8, F0, F1⟩ := hT.F
  have i2 := nd.1
  have i3 := nd.2
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have sh : s.getReg .x22 + s.getReg .x8 <<< 5 = BitVec.ofNat 64 (Tab.sa i) := by
    rw [E.s6, hA.1]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Tab.sa]
    omega
  obtain ⟨s1, h1, e25, m1⟩ := tR code s hpc (by rw [sh]; exact Sr.ok (by unfold Tab.sa; omega) (by unfold Tab.sa; omega) (Or.inl (by unfold Tab.sa; omega)))
  rw [sh] at e25
  have e25 := e25.trans l.cnt
  obtain ⟨s2, r2, q2, ra2, g2, m2⟩ := callS (i := 77) codeF rfl rfl s1 h1.pc
  have q2' : s2.pc = ad bS 495 := by rw [q2]; unfold ad; rw [BitVec.add_assoc]; rfl
  have k2 : ∀ r ∉ [Reg.x1, .x5, .x25], s2.getReg r = s.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [g2 r (by simp [hr]), h1.regs r (by simp [hr])]
  have mm : ∀ a, s2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have E2 : Env T s2 := Env.out (rs := []) E hT (fun r hr => k2 r (by revert r; decide)) (fun a _ => mm a) (by simp) (by simp)

  obtain ⟨u,n',k',nk,kk,r3,⟨pu,ru,ou⟩,iff,clean⟩ := call tbl hT hL
    (l.move hT tbl.small.2.1 (stableEq mm)) E2
    ⟨(k2 _ (by decide)).trans hA.1,(k2 _ (by decide)).trans hA.2⟩ q2' ((g2 _ (by decide)).trans e25)
  rw [ra2, adEven codeF] at pu
  have oW : MemEqOutside (RetryWr T) s u := fun a ha => (ou a ha).trans (mm a)
  have ku : ∀ r ∉ twCl, u.getReg r = s.getReg r := fun r hr => by
    rw [ru r (fun h => hr (tw_sub.1 r h)), k2 r (fun h => hr (tw_sub.2 r h))]
  have keep : ∀ r ∈ [Reg.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x27], u.getReg r = s.getReg r := fun r hr => by
    rw [ru r (by revert r; decide), k2 r (by revert r; decide)]
  have tb := hT.tbo
  have Eu : Env T u := Env.out E hT (fun r hr => keep r (by revert r; decide)) (twWr_sub oW)
    (by
      have h1 := hT.tb
      have a1 := tb T.tb le_rfl (by omega)
      have a2 := tb (T.tb + 64 * T.extra + 127) (by omega) (by omega)
      have a3 := tb (max T.tb 0x1000)
      have a4 := tb (max T.tb (T.F + 112))
      have a5 := tb (max T.tb 0x110000)
      unfold Scr at a1 a2 a3 a4 a5
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      omega)
    (by have := hT.hp; have := hT.hpo; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega)
  obtain ⟨v, h4, m4⟩ := tR2 code u pu
  have kv : ∀ r, v.getReg r = u.getReg r := fun r => h4.regs r (by simp)
  refine ⟨v, 3 + (1 + (n' + 1)), 3 + (1 + (k' + 1)), by omega, by omega, h1.run.toSteps.trans (r2.toSteps.trans (r3.trans h4.run.toSteps)), Env.out (rs := []) Eu hT (fun r _ => kv r) (fun a _ => m4 a) (by simp) (by simp),

    fun r hr => (kv r).trans (ku r hr),fun a ha => (m4 a).trans (oW a ha),
    (kv _).trans (keep _ (by simp)), (kv _).trans (keep _ (by simp)), (kv _).trans (keep _ (by simp)), ?_⟩
  have pv := h4.pc
  by_cases z : u.getReg .x17 = 0#64
  · rw [if_pos z] at pv
    exact .inl ⟨pv,((stableEq mm).trans (clean z)).trans (stableEq m4),iff.mp z⟩
  · rw [if_neg z] at pv
    exact .inr ⟨pv,fun h => z (iff.mpr h)⟩

theorem step (tbl : Table T u pos) (hT : TabOK T) (hL : Lim T)
    (i2 : 2 ≤ i) (i3 : i < 2 * T.tip0) (E : Env T s) (la : Rows T s st) (L : Lvl T s i) (hpc : s.pc = ad bS 71) :
    ∃ u n' k', n' ≤ k' ∧ k' ≤ srtC (cc T i) + 11 + 4658 ∧ Steps emuSignImage s n' k' u ∧ Env T u ∧ RegsPreserved twCl s u ∧ MemEqOutside (RetryWr T) s u ∧
      (u.pc = ad bS (if i + 1 < 2 * T.tip0 then 71 else 82) ∧ Lvl T u (i + 1) ∧ Stable s u ∧ (∀ es, AtE st 1 i es → (es.map PEnt.v).Nodup) ∨ u.pc = ad bS 116 ∧ ∃ es, AtE st 1 i es ∧ ¬ (es.map PEnt.v).Nodup) := by
  have h0 := hT.tip0
  obtain ⟨s1, k1, hk1, h1, A1, e27, m1⟩ := lvlS (p := 71) (fun s h => tV code s h) (fun s h => tV2 code s h) hpc L i2 (by omega)
  have E1 : Env T s1 := Env.out (rs := []) E hT (fun r hr => h1.regs r (by revert r; decide)) (fun a _ => m1 a) (by simp) (by simp)

  obtain ⟨es,he⟩ := la.ex i ⟨i2,i3⟩
  have l := la.row i es he (by omega)
  obtain ⟨u,n',k',nk,kk,r2,E2,g2,o2,x8,x9,x27,res⟩ :=
    row tbl hT hL E1 (l.move hT tbl.small.2.1 (stableEq m1)) A1 h1.pc
  have g : RegsPreserved twCl s u := (h1.regs).trans g2 (by decide) (by decide)
  have o : MemEqOutside (twWr T) s u := fun a ha => (o2 a ha).trans (m1 a)
  rcases res with ⟨pu, stbl, nd⟩ | ⟨pu, tw⟩
  · obtain ⟨v, h3, e8, m3⟩ := Top.tN code u pu
    have u8 : u.getReg .x8 = BitVec.ofNat 64 i := x8.trans A1.1
    obtain ⟨c1, c2⟩ := endC hT E2 i3 u8
    refine ⟨v, k1 + (n' + 3), k1 + (k' + 3), by omega, by omega, h1.run.toSteps.trans (r2.trans h3.run.toSteps), Env.out (rs := []) E2 hT (fun r hr => h3.regs r (by revert r; decide)) (fun a _ => m3 a) (by simp) (by simp),

      g.trans h3.regs (by decide) (by decide),fun a ha => (m3 a).trans (o a ha),
      .inl ⟨?_,⟨e8.trans c2,?_,?_⟩,((stableEq m1).trans stbl).trans (stableEq m3),
        fun es' he' => by rw [unique (by decide) he' he]; exact nd⟩⟩
    · rw [h3.pc]
      by_cases c : i + 1 < 2 * T.tip0
      · rw [if_pos c, if_pos (c1.2 c)]
      · rw [if_neg c, if_neg fun h => c (c1.1 h)]
    · rw [h3.keep .x9, x9, A1.2, Nat.add_sub_cancel]; rfl
    · rw [h3.keep .x27, x27, e27, Nat.add_sub_cancel]
  · exact ⟨u, k1 + n', k1 + k', by omega, by omega, h1.run.toSteps.trans r2, E2, g, o, .inr ⟨pu, es, he, tw⟩⟩

theorem sweep (tbl : Table T u pos) (hT : TabOK T) (hL : Lim T) {st : PSt} :
    ∀ (N : Nat) {s : MachineState} {i : Nat},
    i + (N + 1) = 2 * T.tip0 → 2 ≤ i → Env T s → Rows T s st → Lvl T s i → s.pc = ad bS 71 →
    ∃ u n' k', n' ≤ k' ∧ k' ≤ twC T (N + 1) i + 4658 * (N + 1) ∧ Steps emuSignImage s n' k' u ∧ Env T u ∧ RegsPreserved twCl s u ∧ MemEqOutside (RetryWr T) s u ∧
      (u.pc = ad bS 82 ∧ Stable s u ∧ (∀ j, i ≤ j → j < 2 * T.tip0 → ∀ es, AtE st 1 j es → (es.map PEnt.v).Nodup) ∨ u.pc = ad bS 116 ∧ ∃ j es, j ≠ 1 ∧ AtE st 1 j es ∧ ¬ (es.map PEnt.v).Nodup) := by
  intro N
  induction N with
  | zero =>
    intro s i hN i2 E la L hpc
    obtain ⟨u, n', k', h1, h2, h3, h4, h6, h7, h8⟩ := step tbl hT hL i2 (by omega) E la L hpc
    refine ⟨u, n', k', h1, by simpa [twC] using h2, h3, h4, h6, h7, ?_⟩
    rcases h8 with ⟨p, -, m, d⟩ | ⟨p, es, d⟩
    · rw [if_neg (by omega)] at p
      refine .inl ⟨p, m, fun j j1 j2 => ?_⟩
      obtain rfl : j = i := by omega
      exact d
    · exact .inr ⟨p, i, es, by omega, d⟩
  | succ N ih =>
    intro s i hN i2 E la L hpc
    obtain ⟨u, n', k', h1, h2, h3, h4, h6, h7, h8⟩ := step tbl hT hL i2 (by omega) E la L hpc
    rcases h8 with ⟨p, L', m, d⟩ | ⟨p, es, d⟩
    · rw [if_pos (by omega)] at p
      obtain ⟨v, n2, k2, a1, a2, a3, a4, a6, a7, a8⟩ := ih (by omega) (by omega) h4 (la.move tbl hT m) L' p
      refine ⟨v, n' + n2, k' + k2, by omega, by rw [twC, Nat.mul_succ 4658 (N+1)]; omega, h3.trans a3, a4, h6.trans a6 (by simp) (by simp), h7.trans a7, ?_⟩
      rcases a8 with ⟨q, m', d'⟩ | h
      · refine .inl ⟨q, m.trans m', fun j j1 j2 => ?_⟩
        rcases Nat.eq_or_lt_of_le j1 with rfl | l
        · exact d
        · exact d' j l j2
      · exact .inr h
    · exact ⟨u, n', k', h1, by rw [twC, Nat.mul_succ 4658 (N+1)]; exact h2.trans (Nat.add_le_add (Nat.le_add_right _ _) (Nat.le_add_left _ _)), h3, h4, h6, h7, .inr ⟨p, i, es, by omega, d⟩⟩

theorem check (tbl : Table T u pos) (hT : TabOK T) (hL : Lim T)
    {l r : PSt} {st : Nat} {q : List (Nat × Nat)} (hpc : s.pc = ad bS 69)
    (E : Env T s) (e9 : s.getReg .x9 = W T.tb) (la : Rows T s (.join [] l r st q)) :
    ∃ v n' k', n' ≤ k' ∧ k' ≤ 2 + twC T (2*T.tip0-2) 2 + 9316*T.tip0 ∧
      Steps emuSignImage s n' k' v ∧ Env T v ∧ RegsPreserved allClob s v ∧ MemEqOutside (RetryWr T) s v ∧
      (v.pc = ad bS 82 ∧ Stable s v ∧ (l.twins || r.twins) = false ∨
       v.pc = ad bS 116 ∧ (l.twins || r.twins) = true) := by
  have h4 := tbl.small
  obtain ⟨s1, h1, a8, a27, m1⟩ := signF2 srAtU.search s hpc
  have E1 : Env T s1 := Env.out (rs := []) E hT (fun q hq => h1.regs q (by revert q; decide)) (fun a _ => m1 a) (by simp) (by simp)
  obtain ⟨u, n', k', b1, b2, b3, E2, g2, o2, res⟩ := sweep tbl hT hL (2 * T.tip0 - 3) (i := 2) (by omega) le_rfl E1 (la.move tbl hT (stableEq m1)) ⟨a8, (h1.keep .x9).trans e9, a27⟩ h1.pc
  rw [show 2 * T.tip0 - 3 + 1 = 2 * T.tip0 - 2 by omega] at b2
  have tw : (l.twins || r.twins) = false ↔ ∀ j es, AtE (.join [] l r st q) 1 j es → j ≠ 1 → (es.map PEnt.v).Nodup := by
    rw [Bool.or_eq_false_iff, twins_iff l 2, twins_iff r 3]
    constructor
    · rintro ⟨x1, x2⟩ j es (⟨rfl, -⟩ | h | h) j1
      exacts [absurd rfl j1, x1 j es h, x2 j es h]
    · refine fun x => ⟨fun j es h => x j es (.inr (.inl h)) ?_, fun j es h => x j es (.inr (.inr h)) ?_⟩
      · have := (subtree h).geZ; omega
      · have := (subtree h).geZ; omega
  refine ⟨u, _, _, by omega, by omega, h1.run.toSteps.trans b3, E2, h1.regs.trans g2 (by decide) (by decide), fun a ha => (o2 a ha).trans (m1 a), ?_⟩
  rcases res with ⟨pu, m, nd⟩ | ⟨pu, j, es, j1, hj, nd⟩
  · exact .inl ⟨pu, (stableEq m1).trans m, tw.2 fun j es hj j1 => by obtain ⟨x1, x2⟩ := (la.row j es hj j1).nd; exact nd j (by omega) x2 es hj⟩
  · refine .inr ⟨pu, ?_⟩
    by_contra h
    exact nd (tw.1 (by simpa using h) j es hj j1)
end Scan

namespace Select

open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

variable {T : Tab} {u pos i j k rd x y x1 x2 : Nat} {s v : MachineState}
    {t tl tr : Tr} {st l r : PSt} {es : List PEnt} {e : PEnt}

theorem locate : ∀ {k : Nat} {t : Tr} {st : PSt} {i x j y : Nat} {e : PEnt},
    Valid k t st → x < st.es.length → Sel st i x j y e →
    ∃ es, AtE st i j es ∧ y < es.length ∧ e = es.getD y default
  | 0, .tip _, .tip es, _, _, _, _, _, _, hx, h => by obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨es, ⟨rfl, rfl⟩, hx, rfl⟩
  | k+1, .join .., .join es _ _ _ _, _, _, _, _, _, w, hx, h => by
    obtain ⟨-, a, b⟩ := w.1 _ (getD_mem hx)
    rcases h with ⟨rfl, rfl, rfl⟩ | h | h
    · exact ⟨es, .inl ⟨rfl, rfl⟩, hx, rfl⟩
    · obtain ⟨e, h1, h2⟩ := locate w.2.2.1 a h; exact ⟨e, .inr (.inl h1), h2⟩
    · obtain ⟨e, h1, h2⟩ := locate w.2.2.2 b h; exact ⟨e, .inr (.inr h1), h2⟩
  | 0, .join .., _, _,_,_,_,_, h, _, _ => h.elim
  | 0, .tip _, .join .., _,_,_,_,_, h, _, _ => h.elim
  | _+1, .tip _, _, _,_,_,_,_, h, _, _ => h.elim
  | _+1, .join .., .tip _, _,_,_,_,_, h, _, _ => h.elim

theorem choose : ∀ {st : PSt} {i j : Nat} {es : List PEnt} (x : Nat),
    AtE st i j es → ∃ y e, Sel st i x j y e
  | .tip _,_,_,_,x,h => ⟨x,_,h.1,rfl,rfl⟩
  | .join es l r _ _,i,j,_,x,h => by
    rcases h with ⟨rfl,-⟩|h|h
    · exact ⟨x,_,.inl ⟨rfl,rfl,rfl⟩⟩
    · obtain ⟨y,e,d⟩ := choose (es.getD x default).li h
      exact ⟨y,e,.inr (.inl d)⟩
    · obtain ⟨y,e,d⟩ := choose (es.getD x default).ri h
      exact ⟨y,e,.inr (.inr d)⟩

abbrev tree (l r : PSt) := PSt.join [] l r 0 []

structure Source (T : Tab) (u : Nat) (tl tr : Tr) (l r : PSt) (x1 x2 : Nat) (s : MachineState) : Prop where
  wl : Valid (u+1) tl l
  wr : Valid (u+1) tr r
  h1 : x1 < l.es.length
  h2 : x2 < r.es.length
  rows : Scan.Rows T s (tree l r)

theorem Source.ex (p : Source T u tl tr l r x1 x2 s) (nd : T.Nd i) :
    ∃ y e, Sel2 l r x1 x2 i y e := by
  obtain ⟨es,h⟩ := p.rows.ex i nd
  rcases h with ⟨rfl,-⟩|h|h
  · have := nd.1; omega
  · obtain ⟨y,e,d⟩ := choose x1 h; exact ⟨y,e,.inl d⟩
  · obtain ⟨y,e,d⟩ := choose x2 h; exact ⟨y,e,.inr d⟩

theorem Source.info (p : Source T u tl tr l r x1 x2 s) (h : Sel2 l r x1 x2 i y e) :
    ∃ es, AtE (tree l r) 1 i es ∧ Scan.ListAt T s i es ∧ y < es.length ∧ e = es.getD y default := by
  rcases h with h | h
  · obtain ⟨es,a,hy,rfl⟩ := locate p.wl p.h1 h
    have := (Scan.subtree a).geZ
    exact ⟨es,.inr (.inl a),p.rows.row i es (.inr (.inl a)) (by omega),hy,rfl⟩
  · obtain ⟨es,a,hy,rfl⟩ := locate p.wr p.h2 h
    have := (Scan.subtree a).geZ
    exact ⟨es,.inr (.inr a),p.rows.row i es (.inr (.inr a)) (by omega),hy,rfl⟩

theorem Source.at (p : Source T u tl tr l r x1 x2 s) (h : Sel2 l r x1 x2 i y e) :
    T.Nd i ∧ EntAt s (T.eb i) y (lowEnt e) ∧ y < T.room i ∧
    (i < T.tip0/2 → nodeHiBit e.v = 0) ∧ (T.tip0/2 ≤ i → y < 32 ∧ Entry s (T.eb i) i y e) := by
  obtain ⟨es,_,a,hy,rfl⟩ := p.info h
  exact ⟨a.nd,a.ent hy,hy.trans_le a.room,fun lo => a.plain lo _ (getD_mem hy),
    fun hi => ⟨(a.slots hi y hy).bound,(a.slots hi y hy).entry (a.ent hy)⟩⟩

theorem Source.move (p : Source T u tl tr l r x1 x2 s) (tbl : Table T u pos)
    (ht : TabOK T) (m : Scan.Stable s v) : Source T u tl tr l r x1 x2 v :=
  ⟨p.wl,p.wr,p.h1,p.h2,p.rows.move tbl ht m⟩

structure Inv (T : Tab) (l r : PSt) (x1 x2 : Nat) (s : MachineState) (i : Nat) : Prop extends
    PInv T l r x1 x2 s i where
  mid : ∀ j y e, Sel2 l r x1 x2 j y e → j < i → T.tip0/2 ≤ j → NodeAt s (W (opening j)) e.mid
theorem runP1 (s : MachineState) (hpc : s.pc = ad bS 89) (h0 : Ok ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) (h1 : Ok ((s.getReg .x13 + (s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) <<< 1 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) <<< 3))) (h2 : Ok ((s.getReg .x13 + (s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) <<< 1 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) <<< 3) + 8#64)) (h3 : Ok ((s.getReg .x13 + (s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) <<< 1 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) <<< 3) + 16#64)) :
    ∃ t, Stp emuSignImage bS 10 99 [.x5, .x7, .x14, .x15, .x16, .x28, .x31] s t ∧
      t.getReg .x31 = (s.getReg .x19 + s.getReg .x8 <<< 5) ∧
      t.getReg .x14 = s.getMem (s.getReg .x13 + (s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) <<< 1 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) <<< 3) ∧
      t.getReg .x15 = s.getMem ((s.getReg .x13 + (s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) <<< 1 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) <<< 3) + 8#64) ∧
      t.getReg .x16 = s.getMem ((s.getReg .x13 + (s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) <<< 1 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) <<< 3) + 16#64) ∧
      t.getReg .x7 = s.getMem (s.getReg .x19 + s.getReg .x8 <<< 5 + 24#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kP1 rfl (Scan.code.sub 89 10) s hpc (by simp only [Result.obligsSafe, kP1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h3, h2, h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kP1.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl


theorem low (s : MachineState) (hpc : s.pc = ad bS 99) (h0 : Ok (s.getReg .x31))
    (h1 : Ok (s.getReg .x31 + 8#64)) :
    ∃ t, Stp emuSignImage bS 2 101 [] s t ∧
      ∀ a, t.getMem a = if a = s.getReg .x31 + 8#64 then s.getReg .x15 else
        if a = s.getReg .x31 then s.getReg .x14 else s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kP2 rfl (Scan.code.sub 99 2) s hpc (by
    simp only [Result.obligsSafe, kP2.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]
    exact ⟨h1,h0⟩),?_,SymState.regsPreserved rfl s _⟩,fun a => by
      simp only [SymState.toState_getMem,kP2.res,memEval,Addr.eval,E.eval,BitVec.add_zero]⟩
  rw [SymState.toState_pc]; dsimp only [kP2.res,E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem branch (s : MachineState) (hpc : s.pc = ad bS 102) :
    ∃ t, Stp emuSignImage bS 1 (if (s.getReg .x8).toNat < (s.getReg .x20).toNat then 103 else 111)
      [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kP2end rfl (show CodeAt emuSignImage (ad bS 102) (Top.bS 102 1) by
    have h := srAtU.search.sub 102 1; rwa [show (sgSearch.drop 102).take 1 = Top.bS 102 1 by decide] at h) s hpc trivial,?_,SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kP2end.res,E.eval]; exact pcF (by sr_c) rfl rfl

theorem runP3 (s : MachineState) (hpc : s.pc = ad bS 103) (h0 : Ok (s.getReg .x19 + s.getReg .x8 <<< 6 + 24#64)) (h1 : Ok (s.getReg .x19 + s.getReg .x8 <<< 6 + 56#64)) :
    ∃ t, Stp emuSignImage bS 8 111 [.x5, .x6] s t ∧
      ∀ a, t.getMem a = if a = s.getReg .x19 + s.getReg .x8 <<< 6 + 56#64 then (s.getReg .x16 <<< 32) >>> 48 else if a = s.getReg .x19 + s.getReg .x8 <<< 6 + 24#64 then (s.getReg .x16 <<< 48) >>> 48 else s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kP3 rfl (show CodeAt emuSignImage (ad bS 103) (Top.bS 103 8) by
    have h := srAtU.search.sub 103 8; rwa [show (sgSearch.drop 103).take 8 = Top.bS 103 8 by decide] at h) s hpc (by simp only [Result.obligsSafe, kP3.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]; exact ⟨h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    fun a => by simp only [SymState.toState_getMem, kP3.res, memEval, Addr.eval, E.eval]; rfl⟩
  rw [SymState.toState_pc]; dsimp only [kP3.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem runPN (s : MachineState) (hpc : s.pc = ad bS 111) :
    ∃ t, Stp emuSignImage bS 3 (if (s.getReg .x8 + 1#64).toNat < (s.getReg .x20 <<< 1).toNat then 85 else 114) [.x5, .x8] s t ∧
      t.getReg .x8 = s.getReg .x8 + 1#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kPN rfl (show CodeAt emuSignImage (ad bS 111) (Top.bS 111 3) by
    have h := srAtU.search.sub 111 3; rwa [show (sgSearch.drop 111).take 3 = Top.bS 111 3 by decide] at h) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kPN.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem runPE (s : MachineState) (hpc : s.pc = ad bS 114) :
    ∃ t, Stp emuSignImage bS 2 346 [.x10] s t ∧
      t.getReg .x10 = 1#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kPE rfl (show CodeAt emuSignImage (ad bS 114) (Top.bS 114 2) by
    have h := srAtU.search.sub 114 2; rwa [show (sgSearch.drop 114).take 2 = Top.bS 114 2 by decide] at h) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kPE.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

abbrev area (T : Tab) := (0x730000,0x740000) :: pkW T

theorem store (tbl : Table T u pos) (ht : TabOK T) (E : Env T s) (nd : T.Nd i)
    (pc : s.pc = ad bS 99) (a : s.getReg .x31 = W (T.hp+32*i))
    (x7 : s.getReg .x7 = W y) (x8 : s.getReg .x8 = W i)
    (x14 : s.getReg .x14 = nodeLo0 e.v) (x15 : s.getReg .x15 = nodeLo1 e.v)
    (z : i < T.tip0/2 → nodeHiBit e.v = 0)
    (en : T.tip0/2 ≤ i → y < 32 ∧ Entry s (T.eb i) i y e) :
    ∃ t k, k ≤ 24 ∧ Stp emuSignImage bS k
      (if (s.getReg .x8).toNat < (s.getReg .x20).toNat then 103 else 111) pickRegs s t ∧
      MemEqOutside ((opening i,opening i+24)::pkW T) s t ∧
      (T.tip0/2 ≤ i → NodeAt t (W (opening i)) e.mid) ∧
      ∀ b < 0x110000, b % 8 = 0 → gm t b = if b = T.hp+32*i+16 then W (nodeHiBit e.v) else
        if b = T.hp+32*i+8 then nodeLo1 e.v else if b = T.hp+32*i then nodeLo0 e.v else gm s b := by
  have hp := ht.hp
  have hm : MEMORY_BYTES = 2^24 := rfl
  have bd := tbl.small
  obtain ⟨il,ih⟩ := nd
  obtain ⟨t,st,mt⟩ := low s pc (by rw [a]; exact Sr.ok (by omega) (by omega))
    (by rw [a,ad8]; exact Sr.ok (by omega) (by omega))
  rw [a,ad8,x14,x15] at mt
  have out : MemEqOutside (pkW T) s t := out_of (ws := [T.hp+32*i+8,T.hp+32*i])
    (fun b hb => by rw [mt,if_neg (hb _ (by simp)),if_neg (hb _ (by simp))])
    (by simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,exists_eq_left]; omega)
  have et : T.tip0/2 ≤ i → y < 32 ∧ Entry t (T.eb i) i y e := by
    intro hi
    obtain ⟨hy,a,b,c,d,f,g⟩ := en hi
    have := (ht.eb i ⟨il,ih⟩).2
    have := slot_room (by omega : i < 512) hy
    have keep : ∀ b, 0x110000 ≤ b → b ≤ MEMORY_BYTES → gm t b = gm s b :=
      fun b h k => out_at out k (by simp; omega)
    rw [ad8] at f g
    exact ⟨hy, (keep _ (by omega) (by omega)).trans a,(keep _ (by omega) (by omega)).trans b,
      (keep _ (by omega) (by omega)).trans c,(keep _ (by omega) (by omega)).trans d,
      by rw [ad8]; exact (keep _ (by omega) (by omega)).trans f,
      by rw [ad8]; exact (keep _ (by omega) (by omega)).trans g⟩
  obtain ⟨v,sv,mv,mid,ov⟩ := pickRun st.pc (by rw [st.keep .x23,E.s7,tbl.few]; rfl)
    (by omega) bd.2.1 (by omega) (by omega) ((st.keep .x7).trans x7)
    ((st.keep .x8).trans x8) ((st.keep .x20).trans E.s4) ((st.keep .x31).trans a) et
  obtain ⟨w,sw,mw⟩ := branch v sv.pc
  rw [sv.keep .x8,sv.keep .x20,st.keep .x8,st.keep .x20] at sw
  refine ⟨w,_,?_,(st.trans sv pickRegs).trans sw pickRegs,?_,?_,?_⟩
  · split <;> decide
  · intro b hb
    rw [mw,out_sub ov ?_ b hb,out b (fun r hr => hb r (.tail _ hr))]
    simp only [pkW,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,exists_eq_or_imp,exists_eq_left]
    omega
  · intro h; unfold NodeAt; simp only [mw]; exact mid h
  intro b hb al
  unfold gm; rw [mw]
  split_ifs with h
  · rw [h,mv]; split <;> first | rfl | rw [z (by omega)]
  all_goals
    have b1 := out_at ov (a:=b) (by omega) (by simp [opening]; omega)
    unfold gm at b1
    rw [b1,mt]
    have q : ∀ z, z < 0x110000 → ((W b = W z) = (b = z)) := fun z hz => by
      rw [eq_iff_iff]; exact ⟨fun h => by have := congrArg BitVec.toNat h; rwa [tn (by omega), tn (by omega)] at this, fun h => by rw [h]⟩
    simp only [W] at *
    simp only [q _ (by omega : T.hp+32*i+8 < 0x110000),q _ (by omega : T.hp+32*i < 0x110000)]
    split_ifs; rfl

theorem update (hT : TabOK T) (P : Source T u tl tr l r x1 x2 s)
    (I : Inv T l r x1 x2 s i) (hy : Sel2 l r x1 x2 i y e)
    (mid : T.tip0/2 ≤ i → NodeAt v (W (opening i)) e.mid)
    (old : ∀ j < i, ∀ b, opening j ≤ b → b < opening j+24 → gm v b = gm s b)
    (rd : ∀ a < 0x110000, a % 8 = 0 → gm v a = if i < T.tip0 ∧ a = T.hp + 64 * i + 56 then BitVec.ofNat 64 e.ri else if i < T.tip0 ∧ a = T.hp + 64 * i + 24 then BitVec.ofNat 64 e.li else
      if a = T.hp + 32 * i + 16 then W (nodeHiBit e.v) else if a = T.hp + 32 * i + 8 then nodeLo1 e.v else if a = T.hp + 32 * i then nodeLo0 e.v else gm s a) :
    Inv T l r x1 x2 v (i+1) := by
  have hp := hT.hp
  have hM : MEMORY_BYTES = 2^24 := rfl
  have nd := (P.at hy).1
  have i2 := nd.1
  have i3 := nd.2
  have yr := (P.at hy).2.2.1
  have uq : ∀ y' e', Sel2 l r x1 x2 i y' e' → e' = e := fun y' e' h' => by
    have yr' := (P.at h').2.2.1
    have yy : y' = y := by
      have q := congrArg BitVec.toNat ((I.ix i y' e' h' (by omega)).symm.trans (I.ix i y e hy (by omega)))
      have := (hT.cap i nd).2.2
      rwa [tn (by omega), tn (by omega)] at q
    subst yy

    obtain ⟨es,h,_,_,rfl⟩ := P.info hy
    obtain ⟨fs,g,_,_,rfl⟩ := P.info h'
    rw [Scan.unique (by decide) g h]
  refine ⟨⟨fun j y' e' hj lt => ?_,fun j y' e' hj lt => ?_⟩,fun j y' e' hj lt low => ?_⟩
  · have ndj := (P.at hj).1
    by_cases ji : j / 2 = i
    · -- a child of `i`
      have par : ∃ y0 e0, Sel2 l r x1 x2 i y0 e0 ∧ y' = if j % 2 = 0 then e0.li else e0.ri := by
        rcases hj with h | h
        · rcases Sel.up h with ⟨rfl, -⟩ | ⟨y0, e0, h1, h2⟩
          · omega
          · exact ⟨y0, e0, .inl (ji ▸ h1), h2⟩
        · rcases Sel.up h with ⟨rfl, -⟩ | ⟨y0, e0, h1, h2⟩
          · omega
          · exact ⟨y0, e0, .inr (ji ▸ h1), h2⟩
      obtain ⟨y0, e0, h1, rfl⟩ := par
      rw [uq _ _ h1]
      have ndj2 := ndj.2
      rw [rd _ (by omega) (by omega)]
      rcases Nat.mod_two_eq_zero_or_one j with hm | hm
      · rw [if_neg (by omega), if_pos (by omega), if_pos hm]
      · rw [if_pos (by omega), if_neg (by omega)]
    · have ndj2 := ndj.2
      rw [rd _ (by omega) (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact I.ix j y' e' hj (by omega)
  · have ndj := (P.at hj).1
    have ndj2 := ndj.2
    by_cases ji : j = i
    · subst ji
      rw [uq _ _ hj]
      refine ⟨?_, ?_, ?_⟩
      · refine (rd _ (by omega) (by omega)).trans ?_
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
      · rw [ad8]; refine (rd _ (by omega) (by omega)).trans ?_
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
      · rw [ad8]; refine (rd _ (by omega) (by omega)).trans ?_
        rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
    · obtain ⟨n0, n1, n2⟩ := I.nv j y' e' hj (by omega)
      rw [ad8] at n1 n2
      refine ⟨?_, ?_, ?_⟩
      · refine (rd _ (by omega) (by omega)).trans ?_
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact n0
      · rw [ad8]; refine (rd _ (by omega) (by omega)).trans ?_
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact n1
      · rw [ad8]; refine (rd _ (by omega) (by omega)).trans ?_
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact n2

  · by_cases ji : j = i
    · subst j; rw [uq _ _ hj]; exact mid low
    obtain ⟨a,b,c⟩ := I.mid j y' e' hj (by omega) low
    rw [ad8] at b c
    have eq := old j (by omega)
    exact ⟨(eq _ le_rfl (by omega)).trans a,by rw [ad8]; exact (eq _ (by omega) (by omega)).trans b,
      by rw [ad8]; exact (eq _ (by omega) (by omega)).trans c⟩

set_option maxHeartbeats 1200000 in
theorem round (tbl : Table T u pos) (hT : TabOK T) (hb : T.F + 144 ≤ T.tb)
    (P : Source T u tl tr l r x1 x2 s) (i2 : 2 ≤ i) (i3 : i < 2*T.tip0)
    (E : Env T s) (L : Lvl T s i) (I : Inv T l r x1 x2 s i) (hpc : s.pc = ad bS 85) :
    ∃ v n' k', n' ≤ k' ∧ k' ≤ 60 ∧ Steps emuSignImage s n' k' v ∧ Env T v ∧ Source T u tl tr l r x1 x2 v ∧ Inv T l r x1 x2 v (i + 1) ∧ Lvl T v (i + 1) ∧ RegsPreserved pkCl s v ∧ MemEqOutside (area T) s v ∧
      v.pc = ad bS (if i + 1 < 2 * T.tip0 then 85 else 114) := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have h0 := hT.tip0
  have hF := hT.F
  have stageSep := hT.stageSep
  obtain ⟨hp8, hp1⟩ := hT.hp

  have bd := tbl.small
  obtain ⟨y,e,hy⟩ := P.ex ⟨i2,i3⟩
  obtain ⟨nd,en,yr,z,ent⟩ := P.at hy
  obtain ⟨b8, b0, b1⟩ := (hT.eb i nd).2
  -- the row
  obtain ⟨s1, k1, hk1, h1, A1, e27, m1⟩ := lvlS (p := 85) (fun s h => tPV Scan.code s h) (fun s h => tPV2 Scan.code s h) hpc L i2 (by omega)
  have E1 : Env T s1 := Env.out (rs := []) E hT (fun r hr => h1.regs r (by revert r; decide)) (fun a _ => m1 a) (by simp) (by simp)
  -- the list
  obtain ⟨s2, r2, q2, ra2, g2, m2⟩ := callS (i := 88) Scan.codeF rfl rfl s1 h1.pc
  have q2' : s2.pc = ad bS 361 := by rw [q2]; unfold ad; rw [BitVec.add_assoc]; rfl
  have E2 : Env T s2 := Env.out (rs := []) E1 hT (fun r hr => g2 r (by revert r; decide)) (fun a _ => m2 a) (by simp) (by simp)
  obtain ⟨s3, r3, e13, q3, g3, m3⟩ := sharedBase srAtU.toSrShared hT nd (rowW hT E2 nd (by decide)) (rowW hT E2 nd (by decide)) ⟨(g2 _ (by decide)).trans A1.1, (g2 _ (by decide)).trans A1.2⟩ q2'
  rw [ra2, adEven Scan.codeF] at q3
  have mm : ∀ a, s3.getMem a = s.getMem a := fun a => (m3 a).trans ((m2 a).trans (m1 a))
  have k3 : ∀ q ∈ [Reg.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x27], s3.getReg q = s1.getReg q := fun q hq => by rw [g3 q (by revert q; decide), g2 q (by revert q; decide)]
  have E3 : Env T s3 := Env.out (rs := []) E1 hT (fun q hq => k3 q (by revert q; decide)) (fun a _ => (m3 a).trans (m2 a)) (by simp) (by simp)
  have r8 : s3.getReg .x8 = BitVec.ofNat 64 i := (k3 _ (by simp)).trans A1.1
  have ah : s3.getReg .x19 + s3.getReg .x8 <<< 5 = BitVec.ofNat 64 (T.hp + 32 * i) := by rw [E3.s3, r8]; exact aSh _ _ 5
  have ah' : s3.getReg .x19 + s3.getReg .x8 <<< 6 = BitVec.ofNat 64 (T.hp + 64 * i) := by rw [E3.s3, r8]; exact aSh _ _ 6
  have wy : s3.getMem (s3.getReg .x19 + s3.getReg .x8 <<< 5 + 24#64) = BitVec.ofNat 64 y := by rw [ah, ad8, mm]; exact I.ix i y e hy (by omega)
  have ae : s3.getReg .x13 + (s3.getMem (s3.getReg .x19 + s3.getReg .x8 <<< 5 + 24#64) <<< 1 + s3.getMem (s3.getReg .x19 + s3.getReg .x8 <<< 5 + 24#64)) <<< 3 = BitVec.ofNat 64 (T.eb i + 24 * y) := by
    rw [wy, e13, a24]
  obtain ⟨s4, h4, e31, e14, e15, e16, e7, m4⟩ := runP1 s3 q3 (by rw [ah, ad8]; exact Sr.ok (by omega) (by omega)) (by rw [ae]; exact Sr.ok (by omega) (by omega)) (by rw [ae, ad8]; exact Sr.ok (by omega) (by omega))
    (by rw [ae, ad8]; exact Sr.ok (by omega) (by omega))
  rw [ah] at e31
  rw [ae] at e14
  rw [ae, ad8] at e15 e16
  obtain ⟨⟨v0, v1, v2⟩, v3, v4, v5⟩ := en
  rw [mm, v0] at e14
  rw [mm, v1] at e15
  rw [mm] at e16
  have r58 : s4.getReg .x8 = BitVec.ofNat 64 i := (h4.keep .x8).trans r8
  have r520 : s4.getReg .x20 = BitVec.ofNat 64 T.tip0 := (h4.keep .x20).trans E3.s4
  have c5 : (s4.getReg .x8).toNat < (s4.getReg .x20).toNat ↔ i < T.tip0 := by rw [r58, r520, tn (by omega), tn (by omega)]
  have E4 : Env T s4 := Env.out (rs := []) E3 hT (fun q hq => h4.regs q (by revert q; decide)) (fun a _ => m4 a) (by simp) (by simp)
  obtain ⟨li, ri⟩ := li_of v3 v4 v5

  rw [wy] at e7
  have en4 := ((P.move tbl hT ((Scan.stableEq mm).trans (Scan.stableEq m4))).at hy).2.2.2.2
  obtain ⟨s5,k5,hk5,h5,o5,mid,m5⟩ := store tbl hT E4 nd h4.pc e31 e7 r58
    (e14.trans (low_limb _).1) (e15.trans (low_limb _).2) z en4
  -- both ends of the round
  obtain ⟨s6, k6, hk6, h6, o6, m6⟩ : ∃ s6 k6, k6 ≤ 8 ∧ Stp emuSignImage bS k6 111 [.x5, .x6] s5 s6 ∧ MemEqOutside (pkW T) s5 s6 ∧ ∀ a ≤ MEMORY_BYTES, gm s6 a = if i < T.tip0 ∧ a = T.hp + 64 * i + 56 then BitVec.ofNat 64 e.ri
      else if i < T.tip0 ∧ a = T.hp + 64 * i + 24 then BitVec.ofNat 64 e.li else gm s5 a := by
    by_cases ct : i < T.tip0
    · rw [if_pos (c5.2 ct)] at h5
      have k19 : s5.getReg .x19 = s3.getReg .x19 := (h5.keep .x19).trans (h4.keep .x19)
      have k8 : s5.getReg .x8 = s3.getReg .x8 := (h5.keep .x8).trans (h4.keep .x8)
      obtain ⟨s6, h6, m6⟩ := runP3 s5 h5.pc (by rw [k19, k8, ah', ad8]; exact Sr.ok (by omega) (by omega)) (by rw [k19, k8, ah', ad8]; exact Sr.ok (by omega) (by omega))
      rw [k19, k8, ah', ad8, ad8, (h5.keep .x16), e16, li, ri] at m6
      refine ⟨s6, 8, le_rfl, h6, out_of (ws := [T.hp + 64 * i + 56, T.hp + 64 * i + 24]) (fun a ha => ?_) ?_, fun a ha => ?_⟩
      · rw [m6, if_neg (ha _ (by simp)), if_neg (ha _ (by simp))]
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_left]; omega
      change s6.getMem _ = _
      rw [m6]
      simp only [ct, true_and]
      congr 1
      · rw [eq_iff_iff]; exact ⟨fun h => by have := congrArg BitVec.toNat h; rwa [tn ha, tn (by omega)] at this, fun h => by rw [h]⟩
      · congr 1
        rw [eq_iff_iff]; exact ⟨fun h => by have := congrArg BitVec.toNat h; rwa [tn ha, tn (by omega)] at this, fun h => by rw [h]⟩
    · rw [if_neg fun h => ct (c5.1 h)] at h5
      exact ⟨s5, 0, by decide, ⟨SafeSteps.refl _, h5.pc, fun _ _ => rfl⟩, fun _ _ => rfl, fun a _ => by simp [ct]⟩
  obtain ⟨s7, h7, e8, m7⟩ := runPN s6 h6.pc

  have keep : MemEqOutside ((opening i,opening i+24)::pkW T) s s7 :=
    fun a ha => (m7 a).trans ((o6 a (fun r hr => ha r (.tail _ hr))).trans
      ((o5 a ha).trans ((m4 a).trans (mm a))))
  have o7 : MemEqOutside (area T) s s7 := out_sub keep (by
    simp only [area,pkW,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,exists_eq_or_imp,exists_eq_left,opening]
    omega)
  have g7 : RegsPreserved [.x5, .x6, .x7, .x8, .x14, .x15, .x16, .x28, .x31] s3 s7 := (((h4.trans h5 [.x5, .x6, .x7, .x8, .x14, .x15, .x16, .x28, .x31]).trans h6 [.x5, .x6, .x7, .x8, .x14, .x15, .x16, .x28, .x31]).trans h7
    [.x5, .x6, .x7, .x8, .x14, .x15, .x16, .x28, .x31]).regs
  have g13 : RegsPreserved pkCl s s3 := ((h1.regs.trans g2 (c := pkCl) (by decide) (by decide)).trans g3 (c := pkCl) (by decide) (by decide))
  have E7 : Env T s7 := Env.out E hT (fun q hq => by rw [g7 q (by revert q; decide), g13 q (by revert q; decide)]) o7
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega)
  have r68 : s6.getReg .x8 = BitVec.ofNat 64 i := by rw [h6.keep .x8, h5.keep .x8, r58]
  have E6 : s6.getReg .x20 = BitVec.ofNat 64 T.tip0 := by rw [h6.keep .x20, h5.keep .x20, r520]
  have c7 : (s6.getReg .x8 + 1#64).toNat < (s6.getReg .x20 <<< 1).toNat ↔ i + 1 < 2 * T.tip0 := by
    rw [r68, E6, BitVec.toNat_shiftLeft, ad8 i 1, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega

  have stable : Scan.Stable s s7 := fun a _ h => out_at o7 (by omega) (by simp [area,pkW]; omega)
  have old : ∀ j < i, ∀ b, opening j ≤ b → b < opening j+24 → gm s7 b = gm s b := by
    intro j hj b l r
    unfold opening at l r
    exact out_at keep (by omega) (by simp [opening,pkW]; omega)
  have mv : T.tip0/2 ≤ i → NodeAt s7 (W (opening i)) e.mid := by
    intro h
    obtain ⟨a,b,c⟩ := mid h
    have eq : ∀ z, opening i ≤ z → z < opening i+24 → gm s7 z = gm s5 z := by
      intro z l r
      unfold opening at l r
      exact (m7 _).trans (out_at o6 (by omega) (by simp; omega))
    rw [ad8] at b c
    exact ⟨(eq _ le_rfl (by omega)).trans a,by rw [ad8]; exact (eq _ (by omega) (by omega)).trans b,
      by rw [ad8]; exact (eq _ (by omega) (by omega)).trans c⟩
  refine ⟨s7, k1 + (1 + (5 + (10 + (k5 + (k6 + 3))))), k1 + (1 + (8 + (10 + (k5 + (k6 + 3))))), by omega, by omega, (h1.run.trans (r2.trans (r3.trans (h4.run.trans (h5.run.trans (h6.run.trans h7.run)))))).toSteps, E7,

    P.move tbl hT stable,update hT P I hy mv old ?_,⟨?_,?_,?_⟩,g13.trans g7 (by decide) (by decide),o7,?_⟩
  · intro a ha al
    have q := m5 a ha al
    simp only [gm,m4,mm] at q
    have w := m6 a (by omega)
    simp only [gm] at w ⊢
    rw [m7,w,q]
  · rw [e8, r68]; exact ad8 _ _
  · rw [g7 _ (by decide), k3 _ (by simp), A1.2, Nat.add_sub_cancel]; rfl
  · rw [g7 _ (by decide), k3 _ (by simp), e27, Nat.add_sub_cancel]
  · rw [h7.pc]
    by_cases c : i + 1 < 2 * T.tip0
    · rw [if_pos c, if_pos (c7.2 c)]
    · rw [if_neg c, if_neg fun h => c (c7.1 h)]

theorem mids (tbl : Table T u pos) :
    ∀ {k : Nat} {t : Tr} {st : PSt} {i x : Nat}, Valid k t st → 1 ≤ i → i.log2 + k = u+2 →
      (∀ j y e, Sel st i x j y e → T.tip0/2 ≤ j → NodeAt s (W (opening j)) e.mid) →
      MidAt s (st.pick x) k i
  | 0, .tip _, .tip _, i,x,_,hi,hk,h => by
    have := (Scan.depth tbl hi hk).1
    exact h i x _ ⟨rfl,rfl,rfl⟩ (by omega)
  | k+1, .join .., .join .., i,x,v,hi,hk,h => by
    refine ⟨fun hk' => h i x _ (.inl ⟨rfl,rfl,rfl⟩) ?_,?_,?_⟩
    · have := (Scan.depth tbl hi hk).1; omega
    · exact mids tbl v.2.2.1 (by omega) (by rw [show 2*i = 2*i+0 from rfl,log2_kid hi (by omega)]; omega)
        fun j y e hj => h j y e (.inr (.inl hj))
    · exact mids tbl v.2.2.2 (by omega) (by rw [log2_kid hi (by omega)]; omega)
        fun j y e hj => h j y e (.inr (.inr hj))
  | 0, .join .., _, _,_, h, _,_,_ => h.elim
  | 0, .tip _, .join .., _,_, h, _,_,_ => h.elim
  | _+1, .tip _, _, _,_, h, _,_,_ => h.elim
  | _+1, .join .., .tip _, _,_, h, _,_,_ => h.elim

theorem loop (tbl : Table T u pos) (hT : TabOK T) (hb : T.F + 144 ≤ T.tb)
    {tl tr : Tr} {l r : PSt} {x1 x2 : Nat} : ∀ (N : Nat) {s : MachineState} {i : Nat},
    i + (N + 1) = 2 * T.tip0 → 2 ≤ i →
    Source T u tl tr l r x1 x2 s → Env T s → Lvl T s i → Inv T l r x1 x2 s i → s.pc = ad bS 85 →
    ∃ w n' k', n' ≤ k' ∧ k' ≤ 60 * (N + 1) ∧ Steps emuSignImage s n' k' w ∧ Env T w ∧ Inv T l r x1 x2 w (2 * T.tip0) ∧ Source T u tl tr l r x1 x2 w ∧ RegsPreserved pkCl s w ∧ MemEqOutside (area T) s w ∧ w.pc = ad bS 114 := by
  intro N
  induction N with
  | zero =>
    intro s i hN i2 P E L I hpc
    obtain ⟨w, n', k', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := round tbl hT hb P i2 (by omega) E L I hpc
    rw [if_neg (by omega)] at h10
    rw [show i + 1 = 2 * T.tip0 by omega] at h6
    exact ⟨w, n', k', h1, by omega, h3, h4, h6, h5, h8, h9, h10⟩
  | succ N ih =>
    intro s i hN i2 P E L I hpc
    obtain ⟨w, n', k', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := round tbl hT hb P i2 (by omega) E L I hpc
    rw [if_pos (by omega)] at h10
    obtain ⟨v, n2, k2, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := ih (by omega) (by omega) h5 h4 h7 h6 h10
    exact ⟨v, n' + n2, k' + k2, by omega, by rw [Nat.mul_succ]; omega, h3.trans a3, a4, a5, a6, h8.trans a7 (by simp) (by simp), h9.trans a8, a9⟩

theorem run {β : Nat} (tbl : Table T u pos) (hT : TabOK T) (hb : T.F + 144 ≤ T.tb)
    (shape : ftsShape u = .join β (mTop 4) tl tr)
    (P : Source T u tl tr l r x1 x2 s) (E : Env T s)
    (r9 : s.getReg .x9 = W T.tb) (w1 : gm s (T.hp+88) = W x1) (w2 : gm s (T.hp+120) = W x2)
    (hpc : s.pc = ad bS 83) :
    ∃ v n' k', n' ≤ k' ∧ k' + 60 ≤ 120*T.tip0 ∧ Steps emuSignImage s n' k' v ∧
      v.pc = ad bS 346 ∧ v.getReg .x2 = s.getReg .x2 ∧ v.getReg .x10 = 1#64 ∧
      RegsPreserved allClob s v ∧ MemEqOutside (area T) s v ∧
      PairFAt v (W T.hp) u (l.pick x1,r.pick x2) := by
  have h0 := hT.tip0
  have hF := hT.F
  obtain ⟨s1, h1, e8, e27, m1⟩ := tP0 Scan.code s hpc
  have e9 := (h1.keep .x9).trans r9
  have E1 : Env T s1 := Env.out (rs := []) E hT (fun q hq => h1.regs q (by revert q; decide)) (fun a _ => m1 a) (by simp) (by simp)
  have rt : ∀ j y e, Sel2 l r x1 x2 j y e → j / 2 < 2 → gm s (T.hp + 32 * j + 24) = BitVec.ofNat 64 y := fun j y e hj lt => by
    have nd := (P.at hj).1.1
    rcases hj with h | h
    · rcases Sel.up h with ⟨rfl, rfl⟩ | ⟨y', e', h1, -⟩
      · exact w1
      · have := (P.at (.inl h1)).1.1; omega
    · rcases Sel.up h with ⟨rfl, rfl⟩ | ⟨y', e', h1, -⟩
      · exact w2
      · have := (P.at (.inr h1)).1.1; omega
  obtain ⟨w, n', k', a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := loop tbl hT hb (2 * T.tip0 - 3) (i := 2) (by omega) le_rfl (P.move tbl hT (Scan.stableEq m1)) E1 ⟨e8, e9, e27⟩
    ⟨⟨fun j y e hj lt => (m1 _).trans (rt j y e hj lt), fun j y e hj lt => by have := (P.at hj).1.1; omega⟩,fun j y e hj lt => by have := (P.at hj).1.1; omega⟩ h1.pc
  obtain ⟨v, h2, e10, m2⟩ := runPE w a9
  have fin : ∀ j y e, Sel2 l r x1 x2 j y e → gm v (T.hp + 32 * j + 24) = BitVec.ofNat 64 y ∧ NodeAt v (BitVec.ofNat 64 (T.hp + 32 * j)) e.v := fun j y e hj => by
    have nd := (P.at hj).1.2
    refine ⟨(m2 _).trans (a5.ix j y e hj (by omega)), ?_⟩
    have := a5.nv j y e hj nd
    unfold NodeAt at this ⊢
    simpa only [m2] using this
  have fm : ∀ j y e, Sel2 l r x1 x2 j y e → T.tip0/2 ≤ j → NodeAt v (W (opening j)) e.mid := by
    intro j y e hj hi
    have := a5.mid j y e hj (P.at hj).1.2 hi
    unfold NodeAt at this ⊢
    simpa only [m2] using this
  refine ⟨v,2+(n'+2),2+(k'+2),by omega,by omega,h1.run.toSteps.trans (a3.trans h2.run.toSteps),
    h2.pc,?_,e10,?_,fun a ha => (m2 a).trans ((a8 a ha).trans (m1 a)),?_,
    vt_of fun j y e hj => fin j y e (.inl hj),vt_of fun j y e hj => fin j y e (.inr hj),
    mids tbl P.wl (by decide) (by change 1 + (u+1) = u+2; omega) fun j y e hj => fm j y e (.inl hj),
    mids tbl P.wr (by decide) (by change 1 + (u+1) = u+2; omega) fun j y e hj => fm j y e (.inr hj)⟩
  · rw [h2.keep .x2, a7 _ (by decide), h1.keep .x2]
  · exact (h1.regs.trans a7 (c := allClob) (by decide) (by decide)).trans h2.regs (by decide) (by decide)
  · rw [shape]; exact ⟨pick P.wl P.h1,pick P.wr P.h2⟩

theorem clean {β treeNo lf cr rowAddr : Nat} {a : BitVec 256} {ds : List Nat}
    (tbl : Table T u pos) (g : GU T ⟨0,treeNo,lf,cr,rowAddr⟩)
    (shape : ftsShape u = .join β (mTop 4) tl tr) (hpc : s.pc = ad bS 82)
    (f : Flg T s) (w : ub s 144 = 1#64) (P : Source T u tl tr l r x1 x2 s)
    (w1 : gm s (T.hp+88) = W x1) (w2 : gm s (T.hp+120) = W x2)
    (hd : decodeHWotsTarget 0 cr a = some ds) (hw : WDigs s ds (htL 0)) :
    ∃ v n k, n ≤ k ∧ k ≤ 128*T.tip0 ∧ Steps emuSignImage s n k v ∧
      FinF T u cr s v (some ((l.pick x1,r.pick x2),a)) := by
  have h1 := g.nums; have h2 := g.hp; have h4 := tbl.small
  have hB : UB = 0x4900 := rfl
  obtain ⟨t,m,e9⟩ := mvClean g.ok f hpc w
  obtain ⟨k0,hk0,q0⟩ := m.run
  have E := m.env g f.env
  have st : Scan.Stable s t := fun a _ h => mv_keep m.mem a (by omega)
  obtain ⟨v,n,k,b1,b2,b3,b4,b5,b6,b7,b8,b9⟩ := run tbl g.ok g.tb shape
    (P.move tbl g.ok st) E e9 ((mv_keep m.mem _ (by omega)).trans w1)
    ((mv_keep m.mem _ (by omega)).trans w2) m.pc
  have mem : MemEqOutside (writes T) t v := out_sub b8 (by
    simp only [area,pkW,writes,RU,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
      exists_eq_or_imp,exists_eq_left]; omega)
  refine ⟨v,_,_,?_,?_,q0.trans b3,b4,b5.trans E.sp,m.all.trans b7 (fun _ h => h) (fun _ h => h),
    (ru (mv_RU m.mem)).trans mem,b6,b9,?_⟩
  · omega
  · omega
  rw [hd]; exact digs_keep (y:=0) (by decide) b8
    (by simp only [area,pkW,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; omega)
    (digs_keep (y:=0) (by decide) m.mem (by simp) hw)

end Select

theorem keepRetry {T : Tab} (ht : TabOK T) {s t : MachineState} (h : MemEqOutside (RetryWr T) s t) (n : Nat) (hn : 0x1060 ≤ n ∧ n < 0x110000 ∨ T.F ≤ n ∧ n < T.F + 112 ∨ T.F + 144 ≤ n ∧ n < 2 ^ 24) : gm t n = gm s n := by
  have cut : RETRY_END ≤ srTabHi := by decide
  have hF := ht.F
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  exact out_at h (by omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega)

theorem accept : Accept := by
  intro T u pos β cr tree lf rowAddr tl tr s h p a wd tbl g lim _ heap shape pc f e9 H vl vr hp w w1 w2 hd hw
  have fits := tbl.sits
  rw [shape] at fits
  have ev : Even (.join β (mTop 4) tl tr) (.join [] h.l h.r h.s h.q) :=
    ⟨Nat.zero_le _,H.ll,H.lr,H.el,H.er⟩
  have rows : Scan.Rows T s (.join [] h.l h.r h.s h.q) :=
    ⟨fun i nd => Scan.existsAt fits ev (sub_one i (by have := nd.1; omega)) nd.2,
     fun _ _ => Scan.lists tbl fits le_rfl (by simp; decide) H.stored ev⟩
  have h1 := g.nums; have h2 := g.hp; have h3 := g.F; have h4 := tbl.small
  have hB : UB = 0x4900 := rfl
  obtain ⟨t,n1,k1,b1,b2,b3,E,r,o,res⟩ := Scan.check tbl g.ok lim pc f.env e9 rows
  have F : Flg T t := ⟨E,(keepRetry g.ok o _ (by omega)).trans f.tb,f.fl⟩
  have w' : ub t 144 = 1#64 := (keepRetry g.ok o _ (by omega)).trans w
  rcases res with ⟨pu,m,tw⟩ | ⟨pu,tw⟩
  · have pa := H.stored.lazy.2.2.2.2.1 p hp
    simp only [low_es,List.length_map] at pa
    have src : Select.Source T u tl tr h.l h.r p.1 p.2 t :=
      ⟨vl,vr,pa.1,pa.2,by
        have R := rows.move tbl g.ok m
        exact ⟨fun i nd => by simpa only [Select.tree,AtE] using R.ex i nd,
          fun i es a => R.row i es (by simpa only [Select.tree,AtE] using a)⟩⟩
    obtain ⟨v,n,k,c1,c2,c3,c4⟩ := Select.clean tbl g shape pu F w' src
      ((keepRetry g.ok o _ (by omega)).trans w1) ((keepRetry g.ok o _ (by omega)).trans w2) hd
      (digs_keep (y:=0) (by decide) o (by
        simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; omega) hw)
    rw [tw]
    exact ⟨v,_,_,by omega,by omega,b3.trans c3,c4.of r (ru (wr_RU o))⟩
  · obtain ⟨v,m,e,-,-⟩ := mvStop g.ok F pu
    obtain ⟨k0,hk0,q0⟩ := m.run
    rw [tw]
    exact ⟨v,_,_,by omega,by omega,b3.trans q0,
      (⟨m.pc,(m.env g E).sp,m.all,ru (mv_RU m.mem),e⟩ : FinF T u cr t v none).of r (ru (wr_RU o))⟩
end Guard

open Guard in
theorem msUF_of (loop : Guard.Body) : MsUFSpecNat := by
  intro s pos tr lf cr u tops ds m tab heap pc hu hu' hp ht hlf hcr ub0 up tabAt align lo high hh
    digits pairs sp hvm huops hcb0 a0 a1 a2
  obtain ⟨t,h⟩ := Guard.start pc hu hu' hp hlf hcr ub0 up tabAt align lo high hh digits pairs sp hvm huops hcb0 a0 a1 a2
  obtain ⟨β,l,r,shape⟩ := Guard.root hu (show u < 7 by omega)
  let T := fTab s u pos tab heap
  have heapEq : T.hp = 0xb0000 := by change heap.toNat = _; rw [hh]; rfl
  have body := loop h ht heapEq shape
  have run := Guard.wrap h body
  have price := Guard.roomF (F := (s.getReg .x2).toNat-144) (tb := tab.toNat)
    (hp := heap.toNat) (w := Guard.W pos) (inp := {}) hu (show u < 7 by omega) shape
  have le : 105506 + (costF T l r + 17) ≤ fOwnNat := by
    refine le_trans ?_ price
    change 105506 + (costF T l r + 17) ≤ Wk.cIn + costF T l r + 17 + 2000000 + 40 * 17280
    unfold Wk.cIn
    omega
  have res := (run.mono le (fun _ _ _ _ _ h => h)).run (B := fCost u) (fun _ _ _ _ h => h.2.1)
  rw [shape]
  refine res.conseq (Nat.le_add_right _ _) ?_
  rintro v y cost ⟨⟨_,_,_,ret,_,out⟩,budget⟩ _
  refine ⟨ret,budget,?_⟩
  have eh : Guard.W T.hp = heap := by change Guard.W heap.toNat = heap; simp [Guard.W]
  change Guard.result v (Guard.W T.hp) u cr y at out
  rw [eh] at out
  rcases y with _ | ⟨p,ans⟩ <;> exact out


/-- Guarded quarter-nonce joint search, including retries, twins and selection. -/
theorem msUF : MsUFSpecNat := msUF_of (Guard.bodyOf Guard.accept)

end ShrincsGolfCandidate.S2769.Machine.Sr.UO
