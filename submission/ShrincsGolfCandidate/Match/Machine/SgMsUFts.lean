-- PiHiker, modified 2026-12-15. Update the signer size in the proof comment.
import ShrincsGolfCandidate.Match.Machine.SgMsUHT
import ShrincsGolfCandidate.Match.Machine.SgHybTop

/-!
# Native Hybrid `ms_search_u` — FTS Tree F (`u ∈ {4, 5, 6}`) & End-to-End `emu_sign_all` (`SgMsUFts.lean`)

Provides:
- Direct-style native+hybrid simulation for guarded FTS Tree F (`u ∈ {4, 5, 6}`):
  - `next_tip_fts_emu` (`nat_chk_emu` + `nat_leaf_cb` + `UFts.quarter_spec_hyb_at`)
  - `fts_join_emu` (`nat_pop_emu` + `nat_jpre_emu` + 3-way dispatch: `half_spec_hyb_at` for `k = 1`,
    `owner_spec_hyb_at` for `k = 2`, native `nat_hjoin_emu` for `k ≥ 3`)
  - `fill_fts_emu`, `next_join_fts_emu`, `next_fts_emu`, `try_fts_emu`
  - `top_ms_search_f : FtsSignP.MsUFSpecTopAt fOwnH fStepH`
- End-to-end Sign proof `emu_sign_all : ∀ {img}, img .sign = emuSignImage → ProgOkP layout69 img .sign`
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine ShrincsGolfCandidate.S2769.Machine.Sr.Z ShrincsGolfCandidate.S2769.Machine.Sr.Top
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNat
open ShrincsGolfCandidate.S2769.Machine.Sr.UO.Guard

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### 1. FTS Weights, Frame Invariant & Safe-Memory Helpers -/

/-- Per-entry host step weights by FTS tree height `k` (`0`: quarter, `1`: half, `2`: owner, `≥ 3`: plain). -/
def ftsStepW : Nat → Nat
  | 0 => 5995
  | 1 => 5395
  | 2 => 915
  | _ => 185

/-- Per-entry host own-cycle weights by FTS tree height `k`. -/
def ftsCycW : Nat → Nat
  | 0 => 6010
  | 1 => 5410
  | 2 => 900
  | _ => 210

abbrev trStepFts (k : Nat) (t : Tr) : Nat := trWt ftsStepW k t
abbrev stStepFts (k : Nat) (st : PSt) : Nat := stWt ftsStepW k st
abbrev trCycFts (k : Nat) (t : Tr) : Nat := trWt ftsCycW k t
abbrev stCycFts (k : Nat) (st : PSt) : Nat := stWt ftsCycW k st

abbrev FtsWr (T : Tab) : List (Nat × Nat) := (0x640000, 0x740000) :: RetryWr T
abbrev FtsSub (T : Tab) (i : Nat) (a : Nat) : Prop := SubO T i a ∨ belowSlot i a

abbrev ftsK_hit (T : Tab) : Nat :=
  ((42 + ftsTwHostC T (2 * T.tip0 - 2) 2) + 21 * (120 * T.tip0)) + 21 * 15

abbrev ftsC_hit (T : Tab) : Nat :=
  357 + ftsTwHostC T (2 * T.tip0 - 2) 2 + 2520 * T.tip0

private theorem safeMemOut_ftsWr_of_retry {T : Tab} {s t : MachineState}
    (h : SafeMemOut (RetryWr T) s t) : SafeMemOut (FtsWr T) s t :=
  safeMemOut_mono h fun r hr => ⟨r, List.mem_cons_of_mem _ hr, le_rfl, le_rfl⟩

private theorem safeMemOut_ftsWr_writes {T : Tab} {s t : MachineState}
    (h : SafeMemOut (FtsWr T) s t) : SafeMemOut (writes T) s t :=
  safeMemOut_mono h fun r hr => by
    simp only [FtsWr, RetryWr, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨(0x640000, 0x740000), by simp [writes], le_rfl, le_rfl⟩
    · exact ⟨(0x1000, 0x1060), by simp [writes, RU], le_rfl, le_rfl⟩
    · exact ⟨(0x110000, RETRY_END), by simp [writes, RU], le_rfl, le_rfl⟩
    · exact ⟨(T.F + 112, T.F + 144), by simp [writes, RU], le_rfl, le_rfl⟩

private theorem safeMemOut_u1R_writes {T : Tab} (h4 : 4 ≤ T.tip0) {s t : MachineState}
    (h : SafeMemOut (u1R T) s t) : SafeMemOut (writes T) s t :=
  safeMemOut_mono (safeMemOut_u1R_ru h4 h) fun r hr => ⟨r, List.mem_cons_of_mem _ hr, le_rfl, le_rfl⟩

private theorem safeMemOut_ftsWr_keep {T : Tab} (hT : TabOK T) (hF_hi : VM_HI ≤ T.F)
    {s t : MachineState} (h : SafeMemOut (FtsWr T) s t) (n : Nat)
    (hn : 0x1060 ≤ n ∧ n < 0x110000 ∨ T.F ≤ n ∧ n < T.F + 112 ∨ T.F + 144 ≤ n ∧ n < 2 ^ 24) :
    gm t n = gm s n := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hF := hT.F
  have hre : RETRY_END ≤ 0x640000 := by decide
  have hsw : SafeWord (BitVec.ofNat 64 n) := by
    unfold VM_HI at hF_hi
    unfold SafeWord VM_LO VM_HI
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  exact h.1 (BitVec.ofNat 64 n) hsw fun rng hr => by
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [FtsWr, RetryWr, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> unfold VM_HI at hF_hi <;> omega

private theorem safeMemOut_ftsWr_env {T : Tab} (hT : TabOK T) (hF_hi : VM_HI ≤ T.F) (hF_tb : T.F + 144 ≤ T.tb)
    {s t : MachineState} (hE : Env T s)
    (hregs : ∀ q ∈ [Reg.x2, .x18, .x19, .x20, .x21, .x22, .x23], t.getReg q = s.getReg q)
    (hsm : SafeMemOut (FtsWr T) s t) : Env T t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have htb := hT.tb
  have hsep := hT.stageSep
  refine ⟨(hregs _ (by decide)).trans hE.sp, (hregs _ (by decide)).trans hE.s2,
    (hregs _ (by decide)).trans hE.s3, (hregs _ (by decide)).trans hE.s4,
    (hregs _ (by decide)).trans hE.s5, (hregs _ (by decide)).trans hE.s6,
    (hregs _ (by decide)).trans hE.s7, fun d hd k hk => ?_, ?_⟩
  · have := safeMemOut_ftsWr_keep hT hF_hi hsm (T.tb + 64 * d + 8 * k) (by omega)
    exact this.trans (hE.tab d hd k hk)
  · exact hE.inp.frame hT fun a lo up => safeMemOut_ftsWr_keep hT hF_hi hsm a (by omega)

private theorem safeMemOut_ftsWr_staging {T : Tab} {tops : List (Node × Node)} {ds : List Nat}
    (hT : TabOK T) (bd : T.tip0 ≤ 256) (hF_hi : VM_HI ≤ T.F) {s t : MachineState}
    (hsm : SafeMemOut (FtsWr T) s t) (h : Staging T tops ds s) : Staging T tops ds t :=
  h.frame bd fun a ha => safeMemOut_ftsWr_keep hT hF_hi hsm a (by omega)

private theorem safeMemOut_ftsWr_fix {T : Tab} {U : Up} (g : GU T U) (hF_hi : VM_HI ≤ T.F)
    {s t : MachineState} (hsm : SafeMemOut (FtsWr T) s t) (fx : UFix U s) : UFix U t :=
  fixK g (fun n hn => safeMemOut_ftsWr_keep g.ok hF_hi hsm n (by
    have hB : UB = 0x4900 := rfl; omega)) fx

private theorem safeMemOut_of_memEq_fts {T : Tab} {rs : List (Nat × Nat)} {s t : MachineState}
    (hT : TabOK T) (hF_hi : VM_HI ≤ T.F) (hm : MemEqOutside rs s t)
    (hsub : ∀ r ∈ rs, ∃ r' ∈ FtsWr T, r'.1 ≤ r.1 ∧ r.2 ≤ r'.2)
    (hcb : s.getMem SG_CB_REGS = 0#64) : SafeMemOut (FtsWr T) s t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hF := hT.F
  have hre : RETRY_END ≤ 0x640000 := by decide
  have hvm_disj : ∀ w : Word, ¬SafeWord w → ∀ r ∈ rs, w.toNat < r.1 ∨ r.2 ≤ w.toNat := by
    intro w hns r hr
    obtain ⟨r', hr', h1, h2⟩ := hsub r hr
    unfold SafeWord VM_LO VM_HI at hns
    simp only [FtsWr, RetryWr, List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl <;> dsimp only at h1 h2 <;> unfold VM_HI at hF_hi <;> omega
  refine ⟨fun w _ ho => hm w fun r hr => ?_, fun w hns _ => hm w (hvm_disj w hns), ?_⟩
  · obtain ⟨r', hr', h1, h2⟩ := hsub r hr
    have := ho r' hr'
    omega
  · rw [hm SG_CB_REGS (hvm_disj SG_CB_REGS (by unfold SafeWord VM_LO VM_HI SG_CB_REGS; decide)), hcb]

/-- Frame invariant preserved across native+hybrid FTS `next`/`fill` steps. -/
structure FtsInv (T : Tab) (i : Nat) (s u : MachineState) : Prop where
  env : Env T u
  uinv : U1HostInv u
  mem : SafeMemOut (FtsWr T) s u
  same : SameSafe T (FtsSub T i) s u

theorem FtsInv.trans {T : Tab} {i : Nat} {s u v : MachineState}
    (h1 : FtsInv T i s u) (h2 : FtsInv T i u v) : FtsInv T i s v :=
  ⟨h2.env, h2.uinv, h1.mem.trans h2.mem, h1.same.trans h2.same⟩

theorem FtsInv.mono {T : Tab} {i j : Nat} {s u : MachineState}
    (h : FtsInv T i s u) (hij : ∀ a, FtsSub T i a → FtsSub T j a) : FtsInv T j s u :=
  ⟨h.env, h.uinv, h.mem, h.same.mono hij⟩

theorem FtsInv.of_eq {T : Tab} {i : Nat} {s u : MachineState}
    (hE : Env T u) (hU : U1HostInv s) (hm : ∀ a, u.getMem a = s.getMem a) : FtsInv T i s u :=
  ⟨hE, u1HostInv_of_eq hU hm, safeMemOut_of_eq hm hU.cb0, SameSafe.of_eq hm⟩

theorem FtsInv.other {T : Tab} {i j : Nat} {s u : MachineState} (p : FtsInv T i s u)
    (ht : TabOK T) (bd : T.tip0 ≤ 256) (tight : Tight T)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hj' : j < 2 * T.tip0) (h : ¬Sub i j) :
    (∀ a, Own T j a → u.getMem (W a) = s.getMem (W a)) ∧
    (∀ a, Guard.slot j 0 ≤ a → a < Guard.slot j 0 + 1024 → u.getMem (W a) = s.getMem (W a)) := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hF := ht.F
  constructor
  · intro a ha
    refine p.same.own ht hj' ha ?_ (tight j hj' a ha)
    rintro (ho | ⟨y, _, _, lo, _⟩)
    · exact SubO.not ht hi hj hj' ha h ho
    · have := tight _ hj' _ ha; unfold RETRY_END at this; unfold Guard.slot at lo; omega
  · intro a l r
    unfold Guard.slot at l r
    refine p.same a (by omega) (Or.inl (by unfold VM_LO; omega)) (by unfold Scr; omega) ?_
    rintro (⟨y, _, hy, own⟩ | ⟨y, sy, _, l', r'⟩)
    · have := tight _ hy _ own; unfold RETRY_END at this; omega
    · unfold Guard.slot at l' r'
      have eq : j = y := by omega
      exact h (eq.symm ▸ sy)

theorem FtsInv.sibling {T : Tab} {t : Tr} {i j k rd : Nat} {st : PSt} {s u : MachineState}
    (p : FtsInv T i s u) (ht : TabOK T) (bd : T.tip0 ≤ 256) (tight : Tight T)
    (fi : 1 ≤ i) (fj : 1 ≤ j) (apart : ∀ d, Sub i d → Sub j d → False)
    (f : TopE.Sits T t j) (h : Stored T s t j k rd st) : Stored T u t j k rd st := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hF := ht.F
  refine Stored.frame ht bd f fj ?_ ?_ h
  · intro d sj hd a own
    refine p.same.own ht hd own ?_ (tight d hd a own)
    rintro (sub | ⟨y, _, _, lo, _⟩)
    · exact SubO.not ht fi (fj.trans sj.geZ) hd own (fun si => apart _ si sj) sub
    · have := tight _ hd _ own; unfold Guard.slot at lo; unfold RETRY_END at this; omega
  · rintro a ⟨d, sj, hd, l, r⟩
    unfold Guard.slot at l r
    refine p.same a (by omega) (Or.inl (by unfold VM_LO; omega)) (by unfold Scr; omega) ?_
    rintro (⟨y, _, hy, own⟩ | ⟨y, si, _, l', r'⟩)
    · have := tight _ hy _ own; unfold RETRY_END at this; omega
    · unfold Guard.slot at l' r'
      have eq : d = y := by omega
      exact apart d (eq.symm ▸ si) sj

/-! ### 2. Native+Hybrid FTS `next` & `fill` (`next_tip_fts_emu`, `fts_join_emu`, `fill_fts_emu`, `next_fts_emu`) -/

/-- Direct-style postcondition for FTS `next_fts_emu` (`nuP 86` on `true`, `NAT_PC_ms_u_fail` on `false`). -/
def NextPostFts (T : Tab) (t : Tr) (i k : Nat) (st : PSt) (s u : MachineState) (y : Bool × PSt) (c : ExecCost) : Prop :=
  Even t y.2 ∧ stStepFts k st ≤ stStepFts k y.2 ∧ stCycFts k st ≤ stCycFts k y.2 ∧
  c.blocks + blocks k st = blocks k y.2 ∧
  U1HostInv u ∧ SafeMemOut (FtsWr T) s u ∧
  if y.1 = true then
    FtsInv T i s u ∧
    c.steps + 61 ≤ stStepFts k y.2 - stStepFts k st ∧
    c.cycles + 70 ≤ (stCycFts k y.2 - stCycFts k st) + ORACLE_QUERY_RISCV_CYCLES * c.blocks ∧
    ∃ st0 e, y.2 = push e st0 ∧ st0.es.length = st.es.length ∧ st.es.length < t.cap ∧
      u.pc = nuP 86 ∧ AtS T u i st.es.length ∧ ERegs u (lowEnt e) ∧ EOk e st0 ∧
      Stored T u t i k st.es.length st0 ∧ Extra u i k y.2.es
  else
    u.pc = NAT_PC_ms_u_fail ∧ y.2.es.length = st.es.length ∧
    c.steps ≤ (stStepFts k y.2 - stStepFts k st) + exOverhead t ∧
    c.cycles ≤ (stCycFts k y.2 - stCycFts k st) + exOverhead t + ORACLE_QUERY_RISCV_CYCLES * c.blocks

/-- Direct-style postcondition for FTS `fill_fts_emu` (`nuP 47` on `true`, `NAT_PC_ms_u_fail` on `false`). -/
def FillPostFts (T : Tab) (β n : Nat) (tl tr : Tr) (i k rd : Nat) (es : List PEnt) (h : HalfP)
    (s u : MachineState) (y : Bool × HalfP) (c : ExecCost) : Prop :=
  Even tl y.2.l ∧ Even tr y.2.r ∧
  y.2.l.es.length = (y.2.s + 1) / 2 ∧ y.2.r.es.length = y.2.s / 2 ∧
  stStepFts (k - 1) h.l + stStepFts (k - 1) h.r ≤ stStepFts (k - 1) y.2.l + stStepFts (k - 1) y.2.r ∧
  stCycFts (k - 1) h.l + stCycFts (k - 1) h.r ≤ stCycFts (k - 1) y.2.l + stCycFts (k - 1) y.2.r ∧
  c.blocks + blocks (k - 1) h.l + blocks (k - 1) h.r = blocks (k - 1) y.2.l + blocks (k - 1) y.2.r ∧
  U1HostInv u ∧ SafeMemOut (FtsWr T) s u ∧
  if y.1 = true then
    FtsInv T i s u ∧ HalfF T β n tl tr i k rd es y.2 u ∧
    u.pc = nuP 47 ∧ u.getReg .x5 = BitVec.ofNat 64 (y.2.s % 2) ∧
    u.getReg .x7 = u.getMem (BitVec.ofNat 64 (Tab.sa i + 24)) ∧
    y.2.q ≠ [] ∧ AtJ T u i es.length ∧
    c.steps ≤ (stStepFts (k - 1) y.2.l + stStepFts (k - 1) y.2.r) - (stStepFts (k - 1) h.l + stStepFts (k - 1) h.r) + 4 ∧
    c.cycles ≤ (stCycFts (k - 1) y.2.l + stCycFts (k - 1) y.2.r) - (stCycFts (k - 1) h.l + stCycFts (k - 1) h.r) + 4 + ORACLE_QUERY_RISCV_CYCLES * c.blocks
  else
    u.pc = NAT_PC_ms_u_fail ∧ y.2.q = [] ∧
    c.steps ≤ (stStepFts (k - 1) y.2.l + stStepFts (k - 1) y.2.r) - (stStepFts (k - 1) h.l + stStepFts (k - 1) h.r) + 8 + max (exOverhead tl) (exOverhead tr) ∧
    c.cycles ≤ (stCycFts (k - 1) y.2.l + stCycFts (k - 1) y.2.r) - (stCycFts (k - 1) h.l + stCycFts (k - 1) h.r) + 8 + max (exOverhead tl) (exOverhead tr) + ORACLE_QUERY_RISCV_CYCLES * c.blocks

def NextOKFts (T : Tab) (c : Ctx) (tops : List (Node × Node)) (ds : List Nat) (t : Tr) (i k x : Nat) : Prop :=
  ∀ (s : MachineState) (st : PSt),
    s.pc = nuP 30 → Env T s → U1HostInv s → AtN T s i →
    Stored T s t i k st.es.length st → Even t st → Staging T tops ds s →
    SimRun emuSignImage s (nextP c t k x st)
      (trStepFts k t - stStepFts k st + exOverhead t)
      (NextPostFts T t i k st s)

def FillOKFts (T : Tab) (c : Ctx) (tops : List (Node × Node)) (ds : List Nat)
    (β n : Nat) (tl tr : Tr) (i k x rd : Nat) (es : List PEnt) (fuel : Nat) (h : HalfP) : Prop :=
  ∀ s : MachineState,
    s.pc = nuP 39 → Env T s → U1HostInv s → AtJ T s i es.length →
    HalfF T β n tl tr i k rd es h s → Staging T tops ds s →
    SimRun emuSignImage s
      (fillP β (nextP c tl (k - 1) (2 * x)) (nextP c tr (k - 1) (2 * x + 1)) fuel h)
      (trStepFts (k - 1) tl + trStepFts (k - 1) tr - (stStepFts (k - 1) h.l + stStepFts (k - 1) h.r) +
        8 + max (exOverhead tl) (exOverhead tr))
      (FillPostFts T β n tl tr i k rd es h s)

/-- Native+hybrid FTS tip step (`k = 0`): `nat_chk_emu` + `nat_leaf_cb` (`quarter_spec_hyb_at`) or `nat_leaf_fail_emu`. -/
theorem next_tip_fts_emu {T : Tab} {u pos i tr lf : Nat} {tops : List (Node × Node)} {ds : List Nat}
    (tbl : Table T u pos) (hT : TabOK T) (tight : Tight T)
    (hF_hi : VM_HI ≤ T.F) (hF_tb : T.F + 144 ≤ T.tb)
    (lo : T.tip0 ≤ i) (hi : i < 2 * T.tip0) :
    NextOKFts T (guarded pos u tops ds tr lf) tops ds (.tip T.R) i 0 (i - T.tip0) := by
  intro s st hpc hE hU hA hZ hV stg
  cases st with
  | join => exact hV.elim
  | tip es =>
  have sm := tbl.small
  have hno412 : T.tip0 ≠ 412 := by omega
  have hi' : i < 512 := by omega
  have hNd : T.Nd i := ⟨by omega, hi⟩
  have hR := hT.R
  have hN : NodeL T s i es.length (es.map lowEnt) := hZ.lazy.1
  have slots : Slots s i es := hZ.extra
  have hl : es.length ≤ T.R := hV
  have cnt : s.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 es.length := by
    simpa [List.length_map] using hN.cnt
  obtain ⟨u1, k1, hk1, st1, hA1, p1, r1, m1⟩ := nat_chk_emu hT hno412 hpc hE hNd hA cnt (by omega)
  rw [if_pos lo] at p1
  have hE1 : Env T u1 := env_of_eq' hT hE (fun q hq => r1 q (by revert hq; cases q <;> decide)) m1
  have hU1 : U1HostInv u1 := u1HostInv_of_eq hU m1
  rw [nextP]
  by_cases hlt : es.length < T.R
  · rw [if_pos hlt]
    have hlt5 : es.length < 5 := by rw [tbl.nonces] at hlt; exact hlt
    have hlt32 : es.length < 32 := by omega
    set v1 := nuLeaf0.res.toState u1
    set v2 := nuLeaf1.res.toState v1
    set v3 := nuCbTip.res.toState v2
    set g0 := cbGuestInitAt v3 SG_PC_ms_htip
    have mv3 : ∀ a, v3.getMem a = u1.getMem a := fun a =>
      (SymState.memEq_of_nil rfl v2 _ a).trans ((SymState.memEq_of_nil rfl v1 _ a).trans (SymState.memEq_of_nil rfl u1 _ a))
    have rv3 : ∀ q ∈ [Reg.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x25], v3.getReg q = u1.getReg q := fun q hq =>
      (SymState.regsPreserved (clob := [.x5]) rfl v2 _ q (by revert hq; cases q <;> decide)).trans
        ((SymState.regsPreserved (clob := [.x1]) rfl v1 _ q (by revert hq; cases q <;> decide)).trans
          (SymState.regsPreserved (clob := []) rfl u1 _ q (by simp)))
    have rg0 : ∀ q ∈ [Reg.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x25], g0.getReg q = u1.getReg q := fun q hq =>
      (cbGuestInit_getReg_saved v3 _ _ (by revert hq; cases q <;> decide)).trans (rv3 q hq)
    have mg0 : ∀ a, g0.getMem a = u1.getMem a := fun a => (cbGuestInit_getMem v3 _ _ a).trans (mv3 a)
    have hE0 : Env T g0 := env_of_eq' hT hE1 (fun q hq => rg0 q (by revert hq; cases q <;> decide)) mg0
    have hA0 : AtN T g0 i := ⟨(rg0 .x8 (by decide)).trans hA1.1.1, (rg0 .x9 (by decide)).trans hA1.1.2⟩
    have h25_0 : g0.getReg .x25 = BitVec.ofNat 64 es.length := (rg0 .x25 (by decide)).trans hA1.2.2
    have hstg0 : Staging T tops ds g0 := stg.frame sm.2.1 fun _ _ => (mg0 _).trans (m1 _)
    have lg : i.log2 = u + 2 := (Nat.log2_eq_iff (by omega)).2
      ⟨tbl.tips ▸ lo, by rw [pow_succ, ← tbl.tips]; omega⟩
    have header : T.w i.log2 6 = W (1280 + 2 * 2 ^ 28) := by rw [lg]; exact tbl.hd 2 (by decide)
    have dig := hstg0.digits 1 (by decide)
    have pair := hstg0.pairs (i - T.tip0) (by omega)
    have hrow_safe : T.row i + 56 ≤ VM_LO ∨ VM_HI ≤ T.row i := Or.inr (by unfold Tab.row; omega)
    have hq_cb := quarter_spec_hyb_at (Or.inr rfl) hT (Or.inr hF_hi) hrow_safe hE0 rfl
      tbl.few tbl.tree tbl.pos40 header hA0 h25_0 hlt5 lo hi sm.2.1 sm.2.2 tops ds dig.1 dig.2 pair.1 pair.2
    have hcb_run := nat_leaf_cb hT p1 hU1 hE1 hA1.2.2 hlt (hq_cb.conseq le_rfl fun g1 e c_in h _ =>
      ⟨h.2.2.2.1.pc.trans (by rw [cbGuestInit_ra]; decide), h⟩)
    have hmap := SimRun.steps_then st1 (hcb_run.map fun e => (true, PSt.tip (es ++ [e])))
    have hst_bd : k1 + (5831 + 73) ≤ trStepFts 0 (.tip T.R) - stStepFts 0 (.tip es) + exOverhead (.tip T.R) := by
      simp only [trStepFts, stStepFts, trWt, stWt, ftsStepW, exOverhead]
      have : (es.length + 1) * 5995 ≤ T.R * 5995 := Nat.mul_le_mul_right _ hlt
      omega
    have heq_tip : tipP (guarded pos u tops ds tr lf) 0 (i - T.tip0) es.length =
        tipP (ftsCtx pos tops ds) 0 (i - T.tip0) es.length := by
      simp only [guarded, tipP, upCtx, if_neg (by omega : 0 ≠ u + 2)]
    rw [heq_tip]
    have hmap' := hmap
    simp only [map_eq_bind_pure_comp, Function.comp_def] at hmap'
    refine hmap'.conseq hst_bd ?_
    rintro t y c ⟨c0, ⟨e, ⟨g1, c_in, ⟨hcy_in, hbl_in, _, prod, hli, hri⟩,
      hcs, hcc, hbl, _, pt, hUt, hout, hkeep, hsafe, hvm, hcb0⟩, rfl⟩, _, rfl⟩ _
    have hF' := hT.F
    have hM24 : MEMORY_BYTES = 2 ^ 24 := rfl
    have hsr : Guard.slot i es.length % 8 = 0 ∧ 0x640000 ≤ Guard.slot i es.length ∧ Guard.slot i es.length + 32 ≤ 0x730000 := by
      have := slot_room hi' hlt32; exact ⟨this.1, this.2.1, this.2.2.1⟩
    have hsm_u1t : SafeMemOut (FtsWr T) u1 t :=
      ⟨fun w hw ho => by
        rw [hsafe w hw]
        refine (prod.mem w fun rng hr => ?_).trans (mg0 w)
        simp only [stackWord, gArea, gBuf, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · have := ho (T.F + 112, T.F + 144) (by simp [FtsWr, RetryWr]); dsimp only at this ⊢; omega
        · exact ho (0x1000, 0x1060) (by simp [FtsWr, RetryWr])
        · have := ho (0x640000, 0x740000) (by simp [FtsWr]); dsimp only at this ⊢; omega,
       hvm, hcb0⟩
    have hsm_st : SafeMemOut (FtsWr T) s t := (safeMemOut_of_eq m1 hU.cb0).trans hsm_u1t
    have hreg_u1t : ∀ q ∈ [Reg.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25], t.getReg q = u1.getReg q := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hout .x2 (by decide)).trans ((prod.regs .x2 (by decide)).trans (rg0 .x2 (by decide)))
      · exact (hout .x8 (by decide)).trans ((prod.regs .x8 (by decide)).trans (rg0 .x8 (by decide)))
      · exact (hout .x9 (by decide)).trans ((prod.regs .x9 (by decide)).trans (rg0 .x9 (by decide)))
      · exact (hout .x18 (by decide)).trans ((prod.regs .x18 (by decide)).trans (rg0 .x18 (by decide)))
      · exact hkeep .x19 (by decide)
      · exact (hout .x20 (by decide)).trans ((prod.regs .x20 (by decide)).trans (rg0 .x20 (by decide)))
      · exact hkeep .x21 (by decide)
      · exact hkeep .x22 (by decide)
      · exact (hout .x23 (by decide)).trans ((prod.regs .x23 (by decide)).trans (rg0 .x23 (by decide)))
      · exact hkeep .x24 (by decide)
      · exact hkeep .x25 (by decide)
    have hEt : Env T t := safeMemOut_ftsWr_env hT hF_hi hF_tb hE1
      (fun q hq => hreg_u1t q (by revert hq; cases q <;> decide)) hsm_u1t
    have hSS_u1t : SameSafe T (FtsSub T i) u1 t :=
      SameSafe.of_safe_memOut (s := u1) (g := g1) (fun w hw => (prod.mem w hw).trans (mg0 w)) hsafe
        fun a _ _ hscr hnp rng hr => by
          simp only [stackWord, gArea, gBuf, List.mem_cons, List.not_mem_nil, or_false] at hr
          unfold Scr at hscr
          rcases hr with rfl | rfl | rfl
          · dsimp only; omega
          · dsimp only; omega
          · dsimp only; by_contra hlt_s
            exact hnp (Or.inr ⟨i, Sub.reflZ i, hi', by unfold Guard.slot at *; omega, by unfold Guard.slot at *; omega⟩)
    have hSS_st : SameSafe T (FtsSub T i) s t := (SameSafe.of_eq m1).trans hSS_u1t
    have hAt : AtS T t i es.length :=
      ⟨⟨(hreg_u1t .x8 (by decide)).trans hA1.1.1, (hreg_u1t .x9 (by decide)).trans hA1.1.2⟩,
       (hreg_u1t .x24 (by decide)).trans hA1.2.1, (hreg_u1t .x25 (by decide)).trans hA1.2.2⟩
    have hER : ERegs t (lowEnt e) :=
      low_regs ((hout .x10 (by decide)).trans prod.low) ((hout .x11 (by decide)).trans prod.high)
        (by rw [hli, hri]; exact (hout .x12 (by decide)).trans prod.zero) (by omega) (by omega)
    have hfull_g1 : Slots g1 i (es ++ [e]) :=
      Slots.append (slots.frame hi' fun _ _ _ => (mg0 _).trans (m1 _)) hi' hT prod hlt32
    have hfull_t : Slots t i (es ++ [e]) :=
      hfull_g1.frame hi' fun a ha1 ha2 => hsafe (W a) (Or.inl (by
        unfold W VM_LO; rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
    have hZt : Stored T t (.tip T.R) i 0 es.length (.tip es) := by
      refine ⟨⟨?_, hZ.lazy.2⟩, ?_⟩
      · refine NodeL.frameZ hNd (fun a ho => ?_) hN
        have h1 := own_scrZ hT hi ho
        have h2 := tight i hi a ho
        have hre : RETRY_END ≤ VM_LO := by decide
        have ha_lt : a < 2 ^ 64 := by omega
        have hsw : SafeWord (W a) := Or.inl (by unfold W; rw [bv_ofNat_toNat_of_lt ha_lt]; omega)
        rw [hsafe _ hsw, prod.mem _ (by
          simp only [stackWord, gArea, gBuf, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
          unfold W; rw [bv_ofNat_toNat_of_lt ha_lt]; unfold Scr at h1; unfold RETRY_END at h2; omega), mg0, m1]
      · intro j hj
        simpa only [List.getD, List.getElem?_append_left hj] using hfull_t j (by simp; omega)
    have hw0 : ftsWeight 0 = 7 := by decide
    refine ⟨by simpa [Even] using hlt,
      by simp [stStepFts, stWt, List.length_append, List.length_singleton, Nat.add_mul],
      by simp [stCycFts, stWt, List.length_append, List.length_singleton, Nat.add_mul],
      by simp [ExecCost.add, hbl, hbl_in, blocks, hw0, List.length_append, List.length_singleton, Nat.add_mul]; omega,
      hUt, hsm_st, ?_⟩
    simp only [if_true]
    refine ⟨⟨hEt, hUt, hsm_st, hSS_st⟩,
      by simp only [ExecCost.add, stStepFts, stWt, ftsStepW, List.length_append, List.length_singleton, Nat.add_mul] at *; omega,
      by simp only [ExecCost.add, stCycFts, stWt, ftsCycW, List.length_append, List.length_singleton, Nat.add_mul, hbl, hbl_in] at *; omega,
      .tip es, e, rfl, rfl, hlt, pt, hAt, hER, ⟨hli, hri⟩, hZt, hfull_t⟩
  · rw [if_neg hlt]
    obtain ⟨u2, st2, p2, _, m2⟩ := nat_leaf_fail_emu hT p1 hE1 hA1.2.2 (by omega) (by omega)
    have hm12 : ∀ a, u2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
    refine (SimRun.of_steps_val (false, PSt.tip es) (st1.trans st2)).conseq (by simp [exOverhead]; omega) ?_
    rintro t y c ⟨rfl, rfl, rfl⟩ _
    refine ⟨hV, le_rfl, le_rfl, by simp, u1HostInv_of_eq hU hm12, safeMemOut_of_eq hm12 hU.cb0, ?_⟩
    simp only [Bool.false_eq_true, if_false]
    exact ⟨p2, trivial, by simp [exOverhead]; omega, by simp [exOverhead]; omega⟩

/-- Step/cycle overhead per FTS join at height `k ≥ 1`. -/
def ftsJoinSteps : Nat → Nat
  | 1 => 8 + 26 + (5177 + 75)
  | 2 => 8 + 26 + (699 + 75)
  | _ => 8 + 26 + 46

def ftsJoinCyc : Nat → Nat
  | 1 => 8 + 33 + (5172 + 75)
  | 2 => 8 + 33 + (666 + 75)
  | _ => 8 + 33 + 46

/-- Native+hybrid FTS join (`nat_pop_emu` + `nat_jpre_emu` + 3-way dispatch for `k = 1`, `k = 2`, `k ≥ 3`). -/
theorem fts_join_emu {T : Tab} {u pos d i n hs' k x tr lf : Nat}
    {hl hr : PSt} {p : Nat × Nat} {q' : List (Nat × Nat)} {tops : List (Node × Node)} {ds : List Nat}
    (tbl : Table T u pos) (hT : TabOK T) (hF_hi : VM_HI ≤ T.F) (hF_tb : T.F + 144 ≤ T.tb)
    {s : MachineState} (stg : Staging T tops ds s)
    (hpc : s.pc = nuP 47) (hE : Env T s) (hU : U1HostInv s)
    (hNd : T.Nd i) (hi_lt : i < T.tip0) (hA : AtS T s i n) (hn : n < T.cap i)
    (ht0 : s.getReg .x5 = BitVec.ofNat 64 (hs' % 2))
    (ht2 : s.getReg .x7 = s.getMem (BitVec.ofNat 64 (Tab.sa i + 24)))
    (dd : 1 ≤ d) (dk : d + k = u + 2) (hk : 1 ≤ k) (hx : x < 2 ^ d) (idx : i = 2 ^ d + x)
    (hw : WaitAt T s i hs' (p :: q'))
    (hEL : NodeL T s (2 * i) (min ((hs' + 1) / 2) hl.es.length) (hl.es.map lowEnt))
    (hER : NodeL T s (2 * i + 1) (min (hs' / 2) hr.es.length) (hr.es.map lowEnt))
    (le : Extra s (2 * i) (k - 1) hl.es) (re : Extra s (2 * i + 1) (k - 1) hr.es)
    (hp1 : p.1 < hl.es.length) (hp2 : p.2 < hr.es.length)
    (hq' : ∀ z ∈ q', z.1 < hl.es.length ∧ z.2 < hr.es.length) :
    SimRun emuSignImage s (askP (guarded pos u tops ds tr lf) k x hl hr p) (ftsJoinSteps k)
      (fun t e cost =>
        cost.steps ≤ ftsJoinSteps k ∧
        cost.cycles ≤ ftsJoinCyc k + ftsWeight k * ORACLE_QUERY_RISCV_CYCLES ∧
        cost.blocks = ftsWeight k ∧
        t.pc = nuP 86 ∧ Env T t ∧ U1HostInv t ∧ AtS T t i n ∧ ERegs t (lowEnt e) ∧
        e.li = p.1 ∧ e.ri = p.2 ∧ WaitAt T t i hs' q' ∧
        SafeMemOut (FtsWr T) s t ∧
        SameSafe T (pairWrites i n k) s t ∧
        (if k = 1 then Saved t i n e else nodeHiBit e.v = 0)) := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hF := hT.F; have sm := tbl.small; have htip := hT.tip0
  have hi2 : 2 ≤ i := hNd.1
  have hi' : i < 512 := by omega
  have hN0 : T.Nd (2 * i) := ⟨by omega, by omega⟩
  have hN1 : T.Nd (2 * i + 1) := ⟨by omega, by omega⟩
  have hR1 : (hl.es.map lowEnt).length ≤ T.room (2 * i) := hEL.room
  have hR2 : (hr.es.map lowEnt).length ≤ T.room (2 * i + 1) := hER.room
  have hl16 : p.1 < 2 ^ 16 := lt_of_lt_of_le (by simpa using hp1) (hR1.trans (hT.cap _ hN0).2.2.le)
  have hr16 : p.2 < 2 ^ 16 := lt_of_lt_of_le (by simpa using hp2) (hR2.trans (hT.cap _ hN1).2.2.le)
  obtain ⟨e0, ps, hw0, hw1, hw2, hw3⟩ := hw
  cases ps with
  | nil => simp at hw0
  | cons y ps' =>
  simp only [List.map_cons, List.cons.injEq] at hw0
  obtain ⟨hpr, hq_map⟩ := hw0
  have hy_eq : (if hs' % 2 = 1 then p.2 else p.1) = y := by rw [hpr]; split_ifs <;> rfl
  have hy16 : y < 2 ^ 16 := by rw [← hy_eq]; split_ifs <;> omega
  obtain ⟨u1, k1, hk1, st1, p1, h1_t0, h1_10, h1_11, hA1, r1, m1⟩ :=
    nat_pop_emu hT hpc (by omega) hi_lt hA ht0 (ht2.trans hw2) (by omega) hw1
  rw [if_neg (by omega : i ≠ 1)] at p1
  unfold prU at h1_10 h1_11
  rw [← hpr] at h1_10 h1_11
  have hE1 : Env T u1 := env_of_eq' hT hE (fun q hq => r1 q (by revert hq; cases q <;> decide)) m1
  have hU1 : U1HostInv u1 := u1HostInv_of_eq hU m1
  have hCh1 : Chain 32 u1 (T.eb (2 * i + hs' % 2)) ((if hs' % 2 = 1 then p.2 else p.1) :: ps') := by
    rw [hy_eq]
    have hc : ∀ {L : List Nat}, Chain 32 s (T.eb (2 * i + hs' % 2)) L → Chain 32 u1 (T.eb (2 * i + hs' % 2)) L := by
      intro L; induction L with
      | nil => intro _; trivial
      | cons a L ih => rintro ⟨h1, h2⟩; exact ⟨by unfold fld lw at h1 ⊢; rw [m1]; exact h1, ih h2⟩
    exact hc hw3
  obtain ⟨u2, k2, c2, hk2, hc2, st2, p2, h2_10, h2_11, h2_12, h2_pair, h2_sa24, hA2, r2, m2⟩ :=
    nat_jpre_emu hT p1 hE1 hi2 hi_lt hA1 h1_t0 h1_10 h1_11
      (hEL.ents.congr fun _ _ _ => m1 _) (hER.ents.congr fun _ _ _ => m1 _)
      (by simpa using hp1) (by simpa using hp2) hR1 hR2 hCh1
  have hsm_12 : SafeMemOut (FtsWr T) u1 u2 := safeMemOut_of_memEq_fts hT hF_hi m2 (fun rng hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨(0x110000, RETRY_END), by simp [FtsWr, RetryWr], by unfold Tab.sa; omega, by unfold Tab.sa RETRY_END; omega⟩) hU1.cb0
  have hE2 : Env T u2 := safeMemOut_ftsWr_env hT hF_hi hF_tb hE1 (fun q hq => r2 q (by revert hq; cases q <;> decide)) hsm_12
  have hU2 : U1HostInv u2 := hU1.keep hsm_12.2.1 hsm_12.2.2
  have hstg2 : Staging T tops ds u2 := safeMemOut_ftsWr_staging hT sm.2.1 hF_hi hsm_12 (stg.frame sm.2.1 fun _ _ => m1 _)
  have hss_s2 : SameSafe T (fun a => Tab.sa i + 24 ≤ a ∧ a < Tab.sa i + 32) s u2 := fun a ha _ hscr hnp => by
    have hlt : a < 2 ^ 64 := by omega
    exact (m2 _ fun rng hr => by
      rw [bv_ofNat_toNat_of_lt hlt]
      simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega).trans (m1 _)
  have hsame_s2 : Same T (fun a => Tab.sa i + 24 ≤ a ∧ a < Tab.sa i + 32) s u2 := fun a ha hscr hnp => by
    have hlt : a < 2 ^ 64 := by omega
    exact (m2 _ fun rng hr => by
      rw [bv_ofNat_toNat_of_lt hlt]
      simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega).trans (m1 _)
  have hleft := joinArgs hT hNd hi_lt sm.2.1 hsame_s2 hEL hER le re hp1 hp2 (Or.inl rfl)
  have hright := joinArgs hT hNd hi_lt sm.2.1 hsame_s2 hEL hER le re hp1 hp2 (Or.inr rfl)
  simp only [if_true, if_neg (by omega : 2 * i + 1 ≠ 2 * i)] at hleft hright
  have h2_12' : u2.getReg .x12 = nodeLo0 (hl.at' p.1) := by
    rw [h2_12, get_low]; exact (low_limb _).1
  have hrow_safe : T.row i + 56 ≤ VM_LO ∨ VM_HI ≤ T.row i := Or.inr (by unfold Tab.row; omega)
  have hne_root : k ≠ u + 2 := by omega
  have hask_eq : askP (guarded pos u tops ds tr lf) k x hl hr p = askP (ftsCtx pos tops ds) k x hl hr p := by
    simp only [guarded, askP, upCtx, if_neg hne_root]
  rw [hask_eq]
  have hlog : i.log2 = d := by rw [idx, TopE.lg hx]
  have hwait_of : ∀ {t : MachineState}
      (hm_t : ∀ a, (0x190000 ≤ a ∧ a < srEntHi ∨ a = Tab.sa i + 16 ∨ a = Tab.sa i + 24) →
        t.getMem (BitVec.ofNat 64 a) = u2.getMem (BitVec.ofNat 64 a)),
      WaitAt T t i hs' q' := by
    intro t hm_t
    have heb0 := hT.eb (2 * i) hN0
    have heb1 := hT.eb (2 * i + 1) hN1
    refine ⟨e0, ps', hq_map, ?_, ?_, ?_⟩
    · rw [hm_t (Tab.sa i + 16) (Or.inr (Or.inl rfl)),
        hss_s2 (Tab.sa i + 16) (by unfold Tab.sa; omega) (Or.inl (by unfold Tab.sa VM_LO; omega))
          (by unfold Scr Tab.sa; omega) (by omega)]
      exact hw1
    · rw [hm_t (Tab.sa i + 24) (Or.inr (Or.inr rfl))]; exact h2_sa24
    · have hch_m : ∀ j, j < (if hs' % 2 = 1 then hr else hl).es.length →
          t.getMem (BitVec.ofNat 64 (T.eb (2 * i + hs' % 2) + 24 * j + 16)) =
          s.getMem (BitVec.ofNat 64 (T.eb (2 * i + hs' % 2) + 24 * j + 16)) := fun j hj => by
        have hlo : 0x190000 ≤ T.eb (2 * i + hs' % 2) + 24 * j + 16 := by
          rcases Nat.mod_two_eq_zero_or_one hs' with hpar | hpar <;> simp only [hpar, Nat.add_zero] <;> omega
        have hhi : T.eb (2 * i + hs' % 2) + 24 * j + 16 < srEntHi := by
          rcases Nat.mod_two_eq_zero_or_one hs' with hpar | hpar
          · simp only [hpar, Nat.add_zero, zero_ne_one, ite_false] at hj ⊢; rw [List.length_map] at hR1; omega
          · simp only [hpar, ite_true] at hj ⊢; rw [List.length_map] at hR2; omega
        rw [hm_t _ (Or.inl ⟨hlo, hhi⟩)]
        exact hss_s2 _ (by omega) (Or.inl (by unfold VM_LO; omega)) (by unfold Scr; omega) (by unfold Tab.sa; omega)
      have hps'_lt : ∀ z ∈ ps', z < (if hs' % 2 = 1 then hr else hl).es.length := fun z hz => by
        have hzm := hq' (prU hs' e0 z) (by rw [hq_map]; exact List.mem_map_of_mem hz)
        unfold prU at hzm; split_ifs at hzm ⊢ <;> [exact hzm.2; exact hzm.1]
      exact Chain.frameZ hch_m ps' hps'_lt hw3.2
  -- Dispatch into k = 1 (half), k = 2 (owner), k ≥ 3 (plain native)
  rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | hk3
  · -- Case k = 1: half join (`half_spec_hyb_at` via `nat_fjoin_cb`)
    have hd_eq : d = u + 1 := by omega
    have htip_half : T.tip0 / 2 = 2 ^ (u + 1) := by rw [tbl.tips, pow_succ]; omega
    have hi_lo : T.tip0 / 2 ≤ i := by rw [htip_half, idx, hd_eq]; omega
    have hn24 : n < 24 := lt_of_lt_of_le hn (tbl.half i hi_lo hi_lt)
    have hn32 : n < 32 := by omega
    have hpc2 : u2.pc = nuP 67 := by rw [p2, tbl.few, if_pos (by simp; omega)]
    have hx_eq : x = i - T.tip0 / 2 := by rw [htip_half, idx, hd_eq]; omega
    rw [hx_eq]
    set v0 := nuFJoin.res.toState u2
    set g0 := cbGuestInitAt v0 0x47c0#64
    have mv0 : ∀ a, v0.getMem a = if a = BitVec.ofNat 64 (T.F + 128) then linkPair p.1 p.2 else u2.getMem a := fun a => by
      simp only [v0, Result.toState_getMem, nuFJoin.res, memEval, Addr.eval, E.eval, BinOp.eval, hE2.sp, h2_pair, ad8]
    have rv0 : ∀ q ∈ [Reg.x2, .x8, .x9, .x10, .x11, .x12, .x18, .x19, .x20, .x21, .x22, .x23, .x25],
        v0.getReg q = u2.getReg q := fun q hq =>
      SymState.regsPreserved (clob := [.x1, .x5]) rfl u2 _ q (by revert hq; cases q <;> decide)
    have rg0 : ∀ q ∈ [Reg.x2, .x8, .x9, .x10, .x11, .x12, .x18, .x19, .x20, .x21, .x22, .x23, .x25],
        g0.getReg q = u2.getReg q := fun q hq =>
      (cbGuestInit_getReg_saved v0 _ _ (by revert hq; cases q <;> decide)).trans (rv0 q hq)
    have mg0 : ∀ a, g0.getMem a = if a = BitVec.ofNat 64 (T.F + 128) then linkPair p.1 p.2 else u2.getMem a := fun a =>
      (cbGuestInit_getMem v0 _ _ a).trans (mv0 a)
    have mg0_ne : ∀ a : Word, a.toNat ≠ T.F + 128 → g0.getMem a = u2.getMem a := fun a hne => by
      rw [mg0, if_neg]; rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hne; exact hne rfl
    have mg0_nat : ∀ a < MEMORY_BYTES, a ≠ T.F + 128 → g0.getMem (W a) = u2.getMem (W a) := fun a ha hne =>
      mg0_ne (W a) (by unfold W; rw [bv_ofNat_toNat_of_lt (by omega)]; exact hne)
    have mg0_pair : g0.getMem (W (T.F + 128)) = linkPair p.1 p.2 := by rw [mg0, if_pos rfl]
    have hE0 : Env T g0 :=
      ⟨(rg0 .x2 (by decide)).trans hE2.sp, (rg0 .x18 (by decide)).trans hE2.s2,
       (rg0 .x19 (by decide)).trans hE2.s3, (rg0 .x20 (by decide)).trans hE2.s4,
       (rg0 .x21 (by decide)).trans hE2.s5, (rg0 .x22 (by decide)).trans hE2.s6,
       (rg0 .x23 (by decide)).trans hE2.s7,
       fun d' hd' k' hk' => (mg0_nat _ (by have := hT.tb.2; omega) (by omega)).trans (hE2.tab d' hd' k' hk'),
       hE2.inp.frame hT fun a lo up => mg0_nat a (by have := hT.stageSep; omega) (by have := hT.stageSep; omega)⟩
    have hA0 : AtN T g0 i := ⟨(rg0 .x8 (by decide)).trans hA2.1.1, (rg0 .x9 (by decide)).trans hA2.1.2⟩
    have hhdr : T.w i.log2 6 = W (1280 + 1 * 2 ^ 28) := by rw [hlog, hd_eq]; exact tbl.hd 1 (by decide)
    have hdig0 := hstg2.digits 0 (by decide)
    have hL0 : Child g0 (T.eb (2 * i) + 24 * p.1) (2 * i) p.1 (hl.at' p.1) := by
      have c := hleft.2.1 (by decide)
      have hsrL := slot_room (i := 2 * i) (by omega) c.bound
      exact ⟨c.bound, c.al, c.hi,
        (mg0_nat _ (by have := hleft.1.2; omega) (by have := hleft.1.2; omega)).trans c.low,
        (mg0_nat _ (by have := hleft.1.2; omega) (by have := hleft.1.2; omega)).trans c.high,
        (mg0_nat _ (by omega) (by omega)).trans c.bit⟩
    have hR0 : Child g0 (T.eb (2 * i + 1) + 24 * p.2) (2 * i + 1) p.2 (hr.at' p.2) := by
      have c := hright.2.1 (by decide)
      have hsrR := slot_room (i := 2 * i + 1) (by omega) c.bound
      exact ⟨c.bound, c.al, c.hi,
        (mg0_nat _ (by have := hright.1.2; omega) (by have := hright.1.2; omega)).trans c.low,
        (mg0_nat _ (by have := hright.1.2; omega) (by have := hright.1.2; omega)).trans c.high,
        (mg0_nat _ (by omega) (by omega)).trans c.bit⟩
    have hhalf := half_spec_hyb_at (Or.inr rfl) hT (Or.inr hF_hi) hrow_safe hE0 rfl
      tbl.few tbl.tree tbl.pos40 hhdr hA0 ((rg0 .x25 (by decide)).trans hA2.2.2) hn24 hi_lo hi_lt
      sm.2.1 sm.1 sm.2.2 ((rg0 .x10 (by decide)).trans h2_10) ((rg0 .x11 (by decide)).trans h2_11)
      hl hr ((rg0 .x12 (by decide)).trans h2_12') mg0_pair hL0 hR0 tops ds hdig0.1
      ((mg0_ne _ (by have hdp : (digitPtr 0).toNat < 14495744 := (by decide); omega)).trans hdig0.2)
    have hcb := nat_fjoin_cb hT hpc2 hU2 hE2.sp hF_hi h2_pair (hhalf.conseq le_rfl fun g1 e c_in h _ =>
      ⟨h.2.2.2.1.pc.trans (by rw [cbGuestInit_ra]; decide), h⟩)
    refine (SimRun.steps_then (st1.trans st2) hcb).conseq (by simp [ftsJoinSteps]; omega) ?_
    rintro t e cost ⟨c0, ⟨g1, c_in, ⟨hcy_in, hbl_in, _, prod, hli, hri⟩,
      hcs, hcc, hbl, _, pt, hUt, r10, r11, r12, hout, hkeep, hsafe, hvm, hcb0⟩, _, rfl⟩ _
    have hsr := slot_room hi' hn32
    have hsm_2t : SafeMemOut (FtsWr T) u2 t :=
      ⟨fun w hw ho => by
        rw [hsafe w hw]
        refine (prod.mem w fun rng hr => ?_).trans (mg0_ne w (by
          have := ho (T.F + 112, T.F + 144) (by simp [FtsWr, RetryWr]); dsimp only at this; omega))
        simp only [stackWord, gArea, gBuf, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · have := ho (T.F + 112, T.F + 144) (by simp [FtsWr, RetryWr]); dsimp only at this ⊢; omega
        · exact ho (0x1000, 0x1060) (by simp [FtsWr, RetryWr])
        · have := ho (0x640000, 0x740000) (by simp [FtsWr]); dsimp only at this ⊢; omega,
       hvm, hcb0⟩
    have hsm_st : SafeMemOut (FtsWr T) s t := ((safeMemOut_of_eq m1 hU.cb0).trans hsm_12).trans hsm_2t
    have hreg_2t : ∀ q ∈ [Reg.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25], t.getReg q = u2.getReg q := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hout .x2 (by decide) (by decide)).trans ((prod.regs .x2 (by decide)).trans (rg0 .x2 (by decide)))
      · exact (hout .x8 (by decide) (by decide)).trans ((prod.regs .x8 (by decide)).trans (rg0 .x8 (by decide)))
      · exact (hout .x9 (by decide) (by decide)).trans ((prod.regs .x9 (by decide)).trans (rg0 .x9 (by decide)))
      · exact (hout .x18 (by decide) (by decide)).trans ((prod.regs .x18 (by decide)).trans (rg0 .x18 (by decide)))
      · exact hkeep .x19 (by decide)
      · exact (hout .x20 (by decide) (by decide)).trans ((prod.regs .x20 (by decide)).trans (rg0 .x20 (by decide)))
      · exact hkeep .x21 (by decide)
      · exact hkeep .x22 (by decide)
      · exact (hout .x23 (by decide) (by decide)).trans ((prod.regs .x23 (by decide)).trans (rg0 .x23 (by decide)))
      · exact hkeep .x24 (by decide)
      · exact hkeep .x25 (by decide)
    have hEt : Env T t := safeMemOut_ftsWr_env hT hF_hi hF_tb hE2 (fun q hq => hreg_2t q (by revert hq; cases q <;> decide)) hsm_2t
    have hSS_2t : SameSafe T (pairWrites i n 1) u2 t :=
      SameSafe.of_safe_memOut (rs := (T.F + 128, T.F + 136) :: stackWord T :: gArea (Guard.slot i n)) (s := u2) (g := g1)
        (fun w hw => (prod.mem w (fun rng hr => hw rng (List.mem_cons_of_mem _ hr))).trans (mg0_ne w (by
          have := hw (T.F + 128, T.F + 136) (by simp); dsimp only at this; omega))) hsafe
        fun a _ _ hscr hnp rng hr => by
          simp only [stackWord, gArea, gBuf, List.mem_cons, List.not_mem_nil, or_false] at hr
          unfold Scr at hscr
          rcases hr with rfl | rfl | rfl | rfl
          · dsimp only; omega
          · dsimp only; omega
          · dsimp only; omega
          · dsimp only; by_contra hlt_s; exact hnp (Or.inr ⟨rfl, by omega, by omega⟩)
    have hSS_st : SameSafe T (pairWrites i n 1) s t := (hss_s2.mono fun _ h => Or.inl h).trans hSS_2t
    have hAt : AtS T t i n := ⟨⟨(hreg_2t .x8 (by decide)).trans hA2.1.1, (hreg_2t .x9 (by decide)).trans hA2.1.2⟩,
      (hreg_2t .x24 (by decide)).trans hA2.2.1, (hreg_2t .x25 (by decide)).trans hA2.2.2⟩
    have hwt : WaitAt T t i hs' q' := hwait_of fun a ha => by
      have hse : srEntHi ≤ 0x640000 := by decide
      have hlt : a < 2 ^ 64 := by unfold Tab.sa at ha; omega
      have hsw : SafeWord (W a) := Or.inl (by unfold W VM_LO; rw [bv_ofNat_toNat_of_lt hlt]; unfold Tab.sa at ha; omega)
      rw [hsafe _ hsw, prod.mem _ (by
        simp only [stackWord, gArea, gBuf, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        unfold W; rw [bv_ofNat_toNat_of_lt hlt]; unfold Tab.sa at ha; omega), mg0_ne _ (by
          unfold W; rw [bv_ofNat_toNat_of_lt hlt]; unfold Tab.sa at ha; omega)]
    have hsaved : Saved t i n e :=
      ⟨hn32, (hsafe _ (Or.inl (by unfold W VM_LO; rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans prod.bit,
       ⟨(hsafe _ (Or.inl (by unfold W VM_LO; rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans prod.mid.1,
        (hsafe _ (Or.inl (by unfold W VM_LO; rw [ad8, bv_ofNat_toNat_of_lt (by omega)]; omega))).trans prod.mid.2.1,
        (hsafe _ (Or.inl (by unfold W VM_LO; rw [ad8, bv_ofNat_toNat_of_lt (by omega)]; omega))).trans prod.mid.2.2⟩⟩
    have hw1 : ftsWeight 1 = 6 := by decide
    refine ⟨by simp [ExecCost.add, ftsJoinSteps]; omega,
      by simp [ExecCost.add, ftsJoinCyc, hw1, hbl, hbl_in]; omega,
      by simp [ExecCost.add, hw1, hbl, hbl_in],
      pt, hEt, hUt, hAt, low_regs (r10.trans prod.low) (r11.trans prod.high) (by rw [hli, hri]; exact r12) (by rw [hli]; exact hl16) (by rw [hri]; exact hr16),
      hli, hri, hwt, hsm_st, hSS_st, by simp [hsaved]⟩
  · -- Case k = 2: owner join (`owner_spec_hyb_at` via `nat_fjoin_cb`)
    have hd_eq : d = u := by omega
    have htip_q : T.tip0 / 4 = 2 ^ u := by rw [tbl.tips, show u + 2 = u + 1 + 1 by omega, pow_succ, pow_succ]; omega
    have htip_h : T.tip0 / 2 = 2 ^ (u + 1) := by rw [tbl.tips, pow_succ]; omega
    have hi_lo : T.tip0 / 4 ≤ i := by rw [htip_q, idx, hd_eq]; omega
    have hi_hi : i < T.tip0 / 2 := by rw [htip_h, idx, hd_eq, pow_succ]; rw [hd_eq] at hx; omega
    have hpc2 : u2.pc = nuP 67 := by rw [p2, tbl.few, if_pos (by simp; omega)]
    have hx_eq : x = i - T.tip0 / 4 := by rw [htip_q, idx, hd_eq]; omega
    rw [hx_eq]
    set v0 := nuFJoin.res.toState u2
    set g0 := cbGuestInitAt v0 0x47c0#64
    have mv0 : ∀ a, v0.getMem a = if a = BitVec.ofNat 64 (T.F + 128) then linkPair p.1 p.2 else u2.getMem a := fun a => by
      simp only [v0, Result.toState_getMem, nuFJoin.res, memEval, Addr.eval, E.eval, BinOp.eval, hE2.sp, h2_pair, ad8]
    have rv0 : ∀ q ∈ [Reg.x2, .x8, .x9, .x10, .x11, .x12, .x18, .x19, .x20, .x21, .x22, .x23, .x25],
        v0.getReg q = u2.getReg q := fun q hq =>
      SymState.regsPreserved (clob := [.x1, .x5]) rfl u2 _ q (by revert hq; cases q <;> decide)
    have rg0 : ∀ q ∈ [Reg.x2, .x8, .x9, .x10, .x11, .x12, .x18, .x19, .x20, .x21, .x22, .x23, .x25],
        g0.getReg q = u2.getReg q := fun q hq =>
      (cbGuestInit_getReg_saved v0 _ _ (by revert hq; cases q <;> decide)).trans (rv0 q hq)
    have mg0 : ∀ a, g0.getMem a = if a = BitVec.ofNat 64 (T.F + 128) then linkPair p.1 p.2 else u2.getMem a := fun a =>
      (cbGuestInit_getMem v0 _ _ a).trans (mv0 a)
    have mg0_ne : ∀ a : Word, a.toNat ≠ T.F + 128 → g0.getMem a = u2.getMem a := fun a hne => by
      rw [mg0, if_neg]; rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hne; exact hne rfl
    have mg0_nat : ∀ a < MEMORY_BYTES, a ≠ T.F + 128 → g0.getMem (W a) = u2.getMem (W a) := fun a ha hne =>
      mg0_ne (W a) (by unfold W; rw [bv_ofNat_toNat_of_lt (by omega)]; exact hne)
    have mg0_pair : g0.getMem (W (T.F + 128)) = linkPair p.1 p.2 := by rw [mg0, if_pos rfl]
    have hE0 : Env T g0 :=
      ⟨(rg0 .x2 (by decide)).trans hE2.sp, (rg0 .x18 (by decide)).trans hE2.s2,
       (rg0 .x19 (by decide)).trans hE2.s3, (rg0 .x20 (by decide)).trans hE2.s4,
       (rg0 .x21 (by decide)).trans hE2.s5, (rg0 .x22 (by decide)).trans hE2.s6,
       (rg0 .x23 (by decide)).trans hE2.s7,
       fun d' hd' k' hk' => (mg0_nat _ (by have := hT.tb.2; omega) (by omega)).trans (hE2.tab d' hd' k' hk'),
       hE2.inp.frame hT fun a lo up => mg0_nat a (by have := hT.stageSep; omega) (by have := hT.stageSep; omega)⟩
    have hA0 : AtN T g0 i := ⟨(rg0 .x8 (by decide)).trans hA2.1.1, (rg0 .x9 (by decide)).trans hA2.1.2⟩
    have hhdr : T.w i.log2 6 = W 1280 := by rw [hlog, hd_eq]; simpa using tbl.hd 0 (by decide)
    have hL0 : Child g0 (T.eb (2 * i) + 24 * p.1) (2 * i) p.1 (hl.at' p.1) := by
      have c := hleft.2.1 (by decide)
      have hsrL := slot_room (i := 2 * i) (by omega) c.bound
      exact ⟨c.bound, c.al, c.hi,
        (mg0_nat _ (by have := hleft.1.2; omega) (by have := hleft.1.2; omega)).trans c.low,
        (mg0_nat _ (by have := hleft.1.2; omega) (by have := hleft.1.2; omega)).trans c.high,
        (mg0_nat _ (by omega) (by omega)).trans c.bit⟩
    have hR0 : Child g0 (T.eb (2 * i + 1) + 24 * p.2) (2 * i + 1) p.2 (hr.at' p.2) := by
      have c := hright.2.1 (by decide)
      have hsrR := slot_room (i := 2 * i + 1) (by omega) c.bound
      exact ⟨c.bound, c.al, c.hi,
        (mg0_nat _ (by have := hright.1.2; omega) (by have := hright.1.2; omega)).trans c.low,
        (mg0_nat _ (by have := hright.1.2; omega) (by have := hright.1.2; omega)).trans c.high,
        (mg0_nat _ (by omega) (by omega)).trans c.bit⟩
    have hown := owner_spec_hyb_at (Or.inr rfl) hT (Or.inr hF_hi) hrow_safe hE0 rfl
      tbl.few tbl.tree tbl.pos40 hhdr hA0 ((rg0 .x25 (by decide)).trans hA2.2.2) hi_lo hi_hi
      sm.2.1 sm.1 ((rg0 .x10 (by decide)).trans h2_10) ((rg0 .x11 (by decide)).trans h2_11)
      hl hr ((rg0 .x12 (by decide)).trans h2_12') mg0_pair hL0 hR0 tops ds
    have hcb := nat_fjoin_cb hT hpc2 hU2 hE2.sp hF_hi h2_pair (hown.conseq le_rfl fun g1 e c_in h _ =>
      ⟨h.2.2.2.1.pc.trans (by rw [cbGuestInit_ra]; decide), h⟩)
    refine (SimRun.steps_then (st1.trans st2) hcb).conseq (by simp [ftsJoinSteps]; omega) ?_
    rintro t e cost ⟨c0, ⟨g1, c_in, ⟨hcy_in, hbl_in, _, po, _, hli, hri⟩,
      hcs, hcc, hbl, _, pt, hUt, r10, r11, r12, hout, hkeep, hsafe, hvm, hcb0⟩, _, rfl⟩ _
    have hsm_2t : SafeMemOut (FtsWr T) u2 t :=
      ⟨fun w hw ho => by
        rw [hsafe w hw]
        refine (po.mem w fun rng hr => ?_).trans (mg0_ne w (by
          have := ho (T.F + 112, T.F + 144) (by simp [FtsWr, RetryWr]); dsimp only at this; omega))
        simp only [stackWord, gBuf, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ho (0x1000, 0x1060) (by simp [FtsWr, RetryWr])
        · have := ho (T.F + 112, T.F + 144) (by simp [FtsWr, RetryWr]); dsimp only at this ⊢; omega,
       hvm, hcb0⟩
    have hsm_st : SafeMemOut (FtsWr T) s t := ((safeMemOut_of_eq m1 hU.cb0).trans hsm_12).trans hsm_2t
    have hreg_2t : ∀ q ∈ [Reg.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25], t.getReg q = u2.getReg q := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hout .x2 (by decide) (by decide)).trans ((po.regs .x2 (by decide)).trans (rg0 .x2 (by decide)))
      · exact (hout .x8 (by decide) (by decide)).trans ((po.regs .x8 (by decide)).trans (rg0 .x8 (by decide)))
      · exact (hout .x9 (by decide) (by decide)).trans ((po.regs .x9 (by decide)).trans (rg0 .x9 (by decide)))
      · exact (hout .x18 (by decide) (by decide)).trans ((po.regs .x18 (by decide)).trans (rg0 .x18 (by decide)))
      · exact hkeep .x19 (by decide)
      · exact (hout .x20 (by decide) (by decide)).trans ((po.regs .x20 (by decide)).trans (rg0 .x20 (by decide)))
      · exact hkeep .x21 (by decide)
      · exact hkeep .x22 (by decide)
      · exact (hout .x23 (by decide) (by decide)).trans ((po.regs .x23 (by decide)).trans (rg0 .x23 (by decide)))
      · exact hkeep .x24 (by decide)
      · exact hkeep .x25 (by decide)
    have hEt : Env T t := safeMemOut_ftsWr_env hT hF_hi hF_tb hE2 (fun q hq => hreg_2t q (by revert hq; cases q <;> decide)) hsm_2t
    have hSS_2t : SameSafe T (pairWrites i n 2) u2 t :=
      SameSafe.of_safe_memOut (rs := (T.F + 128, T.F + 136) :: [gBuf, stackWord T]) (s := u2) (g := g1)
        (fun w hw => (po.mem w (fun rng hr => hw rng (List.mem_cons_of_mem _ hr))).trans (mg0_ne w (by
          have := hw (T.F + 128, T.F + 136) (by simp); dsimp only at this; omega))) hsafe
        fun a _ _ hscr _ rng hr => by
          simp only [stackWord, gBuf, List.mem_cons, List.not_mem_nil, or_false] at hr
          unfold Scr at hscr
          rcases hr with rfl | rfl | rfl <;> dsimp only <;> omega
    have hSS_st : SameSafe T (pairWrites i n 2) s t := (hss_s2.mono fun _ h => Or.inl h).trans hSS_2t
    have hAt : AtS T t i n := ⟨⟨(hreg_2t .x8 (by decide)).trans hA2.1.1, (hreg_2t .x9 (by decide)).trans hA2.1.2⟩,
      (hreg_2t .x24 (by decide)).trans hA2.2.1, (hreg_2t .x25 (by decide)).trans hA2.2.2⟩
    have hwt : WaitAt T t i hs' q' := hwait_of fun a ha => by
      have hse : srEntHi ≤ 0x640000 := by decide
      have hlt : a < 2 ^ 64 := by unfold Tab.sa at ha; omega
      have hsw : SafeWord (W a) := Or.inl (by unfold W VM_LO; rw [bv_ofNat_toNat_of_lt hlt]; unfold Tab.sa at ha; omega)
      rw [hsafe _ hsw, po.mem _ (by
        simp only [stackWord, gBuf, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        unfold W; rw [bv_ofNat_toNat_of_lt hlt]; unfold Tab.sa at ha; omega), mg0_ne _ (by
          unfold W; rw [bv_ofNat_toNat_of_lt hlt]; unfold Tab.sa at ha; omega)]
    refine ⟨by simp [ExecCost.add, ftsJoinSteps]; omega,
      by simp [ExecCost.add, ftsJoinCyc, ftsWeight, hbl, hbl_in]; omega,
      by simp [ExecCost.add, ftsWeight, hbl, hbl_in],
      pt, hEt, hUt, hAt, low_regs (r10.trans po.low) (r11.trans po.high) (by rw [hli, hri]; exact r12) (by rw [hli]; exact hl16) (by rw [hri]; exact hr16),
      hli, hri, hwt, hsm_st, hSS_st, by simp [po.bit]⟩
  · -- Case k ≥ 3: plain native join (`nat_hjoin_emu` at `nuP 71`)
    have hd_lt : d < u := by omega
    have htip_q : T.tip0 / 4 = 2 ^ u := by rw [tbl.tips, show u + 2 = u + 1 + 1 by omega, pow_succ, pow_succ]; omega
    have hi_lt_q : i < T.tip0 / 4 := by
      rw [htip_q, idx]
      have : 2 ^ (d + 1) ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ] at this; omega
    have hpc2 : u2.pc = nuP 71 := by rw [p2, if_neg (by simp; omega)]
    have hask := tbl.upper d hd_lt dd x hx tops ds
    rw [show u + 2 - d = k by omega, ← idx] at hask
    obtain ⟨kind, layer, word1, idx1, idx2, step, hhd, hw1_eq, hq_fn⟩ := hask
    have hVL := hleft.2.2 hk3
    have hVR := hright.2.2 hk3
    have heb0 := (hT.eb (2 * i) hN0).2.2.2
    have heb1 := (hT.eb (2 * i + 1) hN1).2.2.2
    have hhj := nat_hjoin_emu hT hpc2 hE2 hNd hi_lt hA2 h2_10 h2_11 h2_12'
      (by rw [List.length_map] at hR1; omega) (by rw [List.length_map] at hR2; omega)
      hVL.2.1 hVL.2.2 hVR.1 hVR.2.1 hVR.2.2 hhd hw1_eq h2_pair
    have hfin : ∀ a, (ftsCtx pos tops ds).finish k x a = pure (merkleNodeOf a, 0) := fun a => by
      rcases (show ∃ m, k = m + 3 by exact ⟨k - 3, by omega⟩) with ⟨m, rfl⟩
      rfl
    have hask_simp : askP (ftsCtx pos tops ds) k x hl hr p =
        (fun a => (⟨merkleNodeOf a, p.1, p.2, 0⟩ : PEnt)) <$>
          hQuery (wireCircuit 1 le_rfl kind layer word1 idx1 idx2 step [hl.at' p.1, hr.at' p.2]) := by
      simp only [askP, hq_fn, hfin, pure_bind, map_eq_bind_pure_comp, Function.comp_def]
    rw [hask_simp]
    have hcomb := SimRun.steps_then (st1.trans st2)
      (hhj.map fun a => (⟨merkleNodeOf a, p.1, p.2, 0⟩ : PEnt))
    have hcomb' := hcomb
    have hjs : ftsJoinSteps k = 8 + 26 + 46 := by
      rcases (show ∃ m, k = m + 3 by exact ⟨k - 3, by omega⟩) with ⟨m, rfl⟩; rfl
    have hjc : ftsJoinCyc k = 8 + 33 + 46 := by
      rcases (show ∃ m, k = m + 3 by exact ⟨k - 3, by omega⟩) with ⟨m, rfl⟩; rfl
    have hjw : ftsWeight k = 1 := by
      rcases (show ∃ m, k = m + 3 by exact ⟨k - 3, by omega⟩) with ⟨m, rfl⟩; rfl
    refine hcomb'.conseq (by rw [hjs]; omega) ?_
    rintro t e cost ⟨c0, ⟨a, ⟨hcs, hcc, hbl, _, pt, r10, r11, r12, hAt, r3, m3⟩, rfl⟩, _, rfl⟩ _
    have hsm_2t : SafeMemOut (FtsWr T) u2 t := safeMemOut_of_memEq_fts hT hF_hi m3 (fun rng hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨(0x1000, 0x1060), by simp [FtsWr, RetryWr], le_rfl, le_rfl⟩) hU2.cb0
    have hsm_st : SafeMemOut (FtsWr T) s t := ((safeMemOut_of_eq m1 hU.cb0).trans hsm_12).trans hsm_2t
    have hEt : Env T t := safeMemOut_ftsWr_env hT hF_hi hF_tb hE2 (fun q hq => r3 q (by revert hq; cases q <;> decide)) hsm_2t
    have hUt : U1HostInv t := hU2.keep hsm_2t.2.1 hsm_2t.2.2
    have hSS_2t : SameSafe T (pairWrites i n k) u2 t := fun a ha _ hscr _ => m3 _ fun rng hr => by
      simp only [List.mem_singleton] at hr; subst hr
      rw [bv_ofNat_toNat_of_lt (by omega)]; unfold Scr at hscr; omega
    have hSS_st : SameSafe T (pairWrites i n k) s t := (hss_s2.mono fun _ h => Or.inl h).trans hSS_2t
    have hwt : WaitAt T t i hs' q' := hwait_of fun a ha => m3 _ fun rng hr => by
      simp only [List.mem_singleton] at hr; subst hr
      rw [bv_ofNat_toNat_of_lt (by unfold Tab.sa at ha; omega)]; unfold Tab.sa at ha; omega
    refine ⟨by simp [ExecCost.add, hjs]; omega,
      by simp [ExecCost.add, hjc, hjw, hbl]; omega,
      by simp [ExecCost.add, hjw, hbl],
      pt, hEt, hUt, hAt, low_regs r10 r11 r12 hl16 hr16, rfl, rfl, hwt, hsm_st, hSS_st,
      by rw [if_neg (by omega)]; exact merkle_hiBit_zero (inMerkle_merkleNodeOf a)⟩

/-- One step of `fill_fts_emu` (`nat_look_emu` + `nat_down_emu` + child `next_fts_emu` + `nat_put_emu`). -/
theorem fill_step_fts_emu {T : Tab} {c : Ctx} {tops : List (Node × Node)} {ds : List Nat}
    (hT : TabOK T) (bd : T.tip0 ≤ 256) (tight : Tight T)
    (hF_hi : VM_HI ≤ T.F) (hF_tb : T.F + 144 ≤ T.tb)
    {β n : Nat} {tl tr : Tr} {i k x rd : Nat} {es : List PEnt}
    (hF : TopE.Sits T (.join β n tl tr) i)
    (hL : NextOKFts T c tops ds tl (2 * i) (k - 1) (2 * x))
    (hR : NextOKFts T c tops ds tr (2 * i + 1) (k - 1) (2 * x + 1))
    (fuel : Nat) (h : HalfP)
    (hIH : ∀ h', h'.s = h.s + 1 → FillOKFts T c tops ds β n tl tr i k x rd es fuel h') :
    FillOKFts T c tops ds β n tl tr i k x rd es (fuel + 1) h := by
  intro s hpc hE hU hA H stg
  have hF' := hF
  have hno412 : T.tip0 ≠ 412 := by omega
  have hx_i : Extra s i k es := H.stored.extra.1
  obtain ⟨i1, i2, -, f4, -, fl, fr⟩ := hF
  obtain ⟨n', hA', hn'⟩ := hA
  obtain ⟨z1, z2, ⟨e0', ps, w0, w1, w2, w3⟩, z4, z5, z6, z7⟩ := H.stored.lazy
  have hll := H.ll; have hlr := H.lr
  have htip := hT.tip0
  simp only [low_es, List.length_map, ← hll, ← hlr, min_self] at z4 z5 z6 z7
  have zl : Stored T s tl (2 * i) (k - 1) h.l.es.length h.l := ⟨z6, H.stored.extra.2.1⟩
  have zr : Stored T s tr (2 * i + 1) (k - 1) h.r.es.length h.r := ⟨z7, H.stored.extra.2.2⟩
  have hhs_lt : h.s + 1 < 2 ^ 64 := by
    have := (z6.nodeZ (by omega)).room
    rw [low_es, List.length_map] at this
    have := (hT.cap (2 * i) ⟨by omega, by omega⟩).2.2
    omega
  have hstL : stStepFts (k - 1) h.l ≤ trStepFts (k - 1) tl := stWt_le ftsStepW (k - 1) H.el
  have hstR : stStepFts (k - 1) h.r ≤ trStepFts (k - 1) tr := stWt_le ftsStepW (k - 1) H.er
  have hh : hd1 ps < 2 ^ 64 := by
    cases ps with
    | nil => decide
    | cons j ps =>
      have := z5 _ (by rw [w0]; exact List.mem_cons_self)
      simp only [hd1]; split_ifs at this <;> dsimp only at this <;> omega
  obtain ⟨t1, st1, p1, h1_t0, h1_t2, hA1, r1, m1⟩ := nat_look_emu hT hpc i1 i2 hA' z2 (by omega) w2 hh
  have hE1 : Env T t1 := env_of_eq' hT hE (fun q hq => r1 q (by revert hq; cases q <;> decide)) m1
  have hU1 : U1HostInv t1 := u1HostInv_of_eq hU m1
  cases ps with
  | cons j ps =>
    have hq : h.q ≠ [] := by rw [w0]; simp
    rw [fillP, if_pos (by simpa using hq)]
    refine (SimRun.of_steps_val (true, h) st1).conseq (by omega) ?_
    rintro u y c ⟨rfl, rfl, rfl⟩ _
    refine ⟨H.el, H.er, hll, hlr, le_rfl, le_rfl, by simp, hU1, safeMemOut_of_eq m1 hU.cb0, ?_⟩
    simp only [if_true]
    exact ⟨FtsInv.of_eq hE1 hU m1,
      ⟨Stored.sameMem hT bd hF' i1 m1 H.stored, hll, hlr, H.el, H.er⟩,
      by rw [p1, if_neg (by simp [hd1])], h1_t0, h1_t2.trans ((m1 _).trans w2).symm,
      hq, ⟨n', hA1, hn'⟩, by omega, by omega⟩
  | nil =>
    have hq : h.q = [] := w0
    obtain ⟨t2, st2, p2, hA2, r2, m2⟩ := nat_down_emu hT (by rw [p1]; rfl) i1 i2 hA1 h1_t0
    have hm12 : ∀ a, t2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
    have hE2 : Env T t2 := env_of_eq' hT hE1 (fun q hq => r2 q (by revert hq; cases q <;> decide)) m2
    have hU2 : U1HostInv t2 := u1HostInv_of_eq hU1 m2
    have hI2 : FtsInv T i s t2 := FtsInv.of_eq hE2 hU hm12
    have hstg2 : Staging T tops ds t2 := stg.frame bd fun _ _ => hm12 _
    rw [fillP, if_neg (by simp [hq])]
    rcases Nat.mod_two_eq_zero_or_one h.s with hs | hs
    · -- Left child (`h.s % 2 = 0`)
      have e0 : h.s % 2 = 0 := by omega
      have e1 : (h.s + 1) % 2 = 1 := by omega
      rw [e0, Nat.add_zero] at hA2
      simp only [e0, if_true]
      have hG := SimRun.steps_then (st1.trans st2)
        (hL t2 h.l p2 hE2 hU2 hA2 (Stored.sameMem hT bd fl (by omega) hm12 zl) H.el hstg2)
      have hmaxL : exOverhead tl ≤ max (exOverhead tl) (exOverhead tr) := Nat.le_max_left _ _
      refine simRun_bind_dyn hG (by omega) ?_
      rintro u ⟨ok, l'⟩ c1 ⟨c1_0, ⟨hl_ev, hl_ws, hl_wc, hl_bl, hUu, hsm_2u, hres⟩, _, rfl⟩ hc1s
      dsimp only at hl_ev hl_ws hl_wc hl_bl hres ⊢
      have hsm_su : SafeMemOut (FtsWr T) s u := (safeMemOut_of_eq hm12 hU.cb0).trans hsm_2u
      have hstL' : stStepFts (k - 1) l' ≤ trStepFts (k - 1) tl := stWt_le ftsStepW (k - 1) hl_ev
      have hcyL' : stCycFts (k - 1) l' ≤ trCycFts (k - 1) tl := stWt_le ftsCycW (k - 1) hl_ev
      cases ok with
      | false =>
        simp only [Bool.false_eq_true, if_false] at hres ⊢
        obtain ⟨pu, hlen', hcs, hcc⟩ := hres
        refine ⟨0, by simp only [ExecCost.add] at *; omega, ?_⟩
        refine (simRun_ret (false, { h with l := l' })).conseq le_rfl ?_
        rintro v y c2 ⟨rfl, rfl, rfl⟩ _
        unfold FillPostFts; dsimp only at *
        refine ⟨hl_ev, H.er, by omega, hlr, by omega, by omega, by simp [ExecCost.add]; omega, hUu, hsm_su, ?_⟩
        simp only [Bool.false_eq_true, if_false]
        exact ⟨pu, hq, by simp only [ExecCost.add, Nat.zero_add, Nat.add_zero] at *; omega,
          by simp only [ExecCost.add, Nat.zero_add, Nat.add_zero] at *; omega⟩
      | true =>
        simp only [if_true] at hres ⊢
        obtain ⟨hIu0, hcs, hcc, st0, e, rfl, hlen0, hcap0, pu, hAu, hERu, hEOk, hZu, hex_new⟩ := hres
        rw [← hlen0] at hAu hZu hcap0
        have hIu : FtsInv T i s u := hI2.trans (hIu0.mono fun a ha => by
          rcases ha with ⟨j, hj1, hj2⟩ | ⟨j, hj1, hj2⟩
          · exact Or.inl ⟨j, Sub.upZ (e := 0) (by omega) hj1, hj2⟩
          · exact Or.inr ⟨j, Sub.upZ (e := 0) (by omega) hj1, hj2⟩)
        have hsep := hIu0.other hT bd tight (by omega) i1 (by omega) (fun h => by have := h.geZ; omega)
        have nI : ∀ a, Own T i a → u.getMem (W a) = s.getMem (W a) := fun a ha => (hsep.1 a ha).trans (hm12 _)
        have xu : Extra u i k es := hx_i.frame fun a l r => (hsep.2 a l r).trans (hm12 _)
        have Yu : Stored T u tr (2 * i + 1) (k - 1) h.r.es.length h.r :=
          hIu0.sibling hT bd tight (by omega) (by omega) (fun _ a b => Sub.neZ i1 a b) fr (Stored.sameMem hT bd fr (by omega) hm12 zr)
        obtain ⟨n2, hn2, hn2'⟩ : ∃ n2, u.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 n2 ∧ (i ≠ 1 → n2 = es.length) := by
          by_cases h1 : i = 1
          · exact ⟨(u.getMem (BitVec.ofNat 64 (Tab.sa i))).toNat, by simp, fun h => absurd h1 h⟩
          · exact ⟨es.length, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans (by simpa [List.length_map] using (z1 h1).cnt), fun _ => rfl⟩
        have hZu_node := hZu.lazy.nodeZ (by omega)
        have hYu_node := Yu.lazy.nodeZ (by omega)
        rw [low_es] at hZu_node hYu_node
        have hrm_c : (st0.es.map lowEnt).length < T.room (2 * i) := by
          rw [List.length_map]; exact lt_of_lt_of_le hcap0 (Guard.room fl (by omega))
        obtain ⟨v, kp, cp, hkp, hcp, stp, pv, hAv, hNv_c, hNv_d, hnp_v, hst_v, hWv, rp, mp⟩ :=
          nat_put_emu (es := st0.es.map lowEnt) (ds := h.r.es.map lowEnt) hT hno412 hF_tb pu hIu0.env i1 i2
            (by rw [e0, Nat.add_zero, List.length_map]; exact hAu)
            hERu.1 hERu.2.1 hERu.2.2.2.1 hERu.2.2.1 hERu.2.2.2.2.1 hERu.2.2.2.2.2
            (by rw [e0, Nat.add_zero]; exact hrm_c)
            (by rw [e0, Nat.add_zero, List.length_map]; exact hZu_node)
            (by rw [e1]; exact hYu_node) hn2 ((nI _ (Or.inl ⟨by omega, by omega⟩)).trans z2) hhs_lt
        simp only [e0, Nat.add_zero, List.length_map] at hNv_c mp
        rw [e1] at hNv_d
        rw [e0, Nat.add_zero, e1] at hWv
        have hsm_uv : SafeMemOut (FtsWr T) u v := safeMemOut_of_memEq_fts hT hF_hi mp (fun rng hr => by
          have hM : MEMORY_BYTES = 2 ^ 24 := rfl; have hF := hT.F
          have heb := hT.eb (2 * i) ⟨by omega, by omega⟩
          have hlb := hT.lb (2 * i) ⟨by omega, by omega⟩
          have hrm := lt_of_lt_of_le hcap0 (Guard.room fl (by omega))
          have hhi_e : T.eb (2 * i) + 24 * (st0.es.length + 1) ≤ RETRY_END := by
            have := tight (2 * i) (by omega) (T.eb (2 * i) + 24 * (st0.es.length + 1) - 1)
              (Or.inr ⟨⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩); omega
          have hhi_l : T.lb (2 * i) + 8 * 2 ^ T.bt (2 * i) ≤ RETRY_END := by
            have hpos : 0 < 2 ^ T.bt (2 * i) := Nat.two_pow_pos _
            have := tight (2 * i) (by omega) (T.lb (2 * i) + 8 * 2 ^ T.bt (2 * i) - 1)
              (Or.inr ⟨⟨by omega, by omega⟩, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩); omega
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl
          · exact ⟨(T.F + 112, T.F + 144), by simp [FtsWr, RetryWr], by omega, by omega⟩
          · exact ⟨(0x110000, RETRY_END), by simp [FtsWr, RetryWr], by omega, hhi_e⟩
          · exact ⟨(0x110000, RETRY_END), by simp [FtsWr, RetryWr], by omega, hhi_l⟩
          · exact ⟨(0x110000, RETRY_END), by simp [FtsWr, RetryWr], by unfold Tab.sa; omega, by unfold Tab.sa RETRY_END; omega⟩
          · exact ⟨(0x110000, RETRY_END), by simp [FtsWr, RetryWr], by unfold Tab.sa; omega, by unfold Tab.sa RETRY_END; omega⟩) hUu.cb0
        have hEv : Env T v := safeMemOut_ftsWr_env hT hF_hi hF_tb hIu0.env
          (fun q hq => rp q (by revert hq; cases q <;> decide)) hsm_uv
        have hUv : U1HostInv v := hUu.keep hsm_uv.2.1 hsm_uv.2.2
        have hSS_uv : SameSafe T (fun a => (Own T (2 * i) a ∧ ¬(Tab.sa (2 * i) + 8 ≤ a ∧ a < Tab.sa (2 * i) + 32)) ∨
            (Tab.sa i + 8 ≤ a ∧ a < Tab.sa i + 32)) u v := fun a ha _ hscr hnp => by
          have hM : MEMORY_BYTES = 2 ^ 24 := rfl
          have hrm := lt_of_lt_of_le hcap0 (Guard.room fl (by omega))
          have hlt : a < 2 ^ 64 := by omega
          exact mp _ fun rng hr => by
            rw [bv_ofNat_toNat_of_lt hlt]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl
            · dsimp only; unfold Scr at hscr; omega
            · dsimp only; by_contra hc; exact hnp (Or.inl ⟨Or.inr ⟨⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩, by
                have := (hT.eb (2 * i) ⟨by omega, by omega⟩).2.2.1; unfold Tab.sa; omega⟩)
            · dsimp only; by_contra hc; exact hnp (Or.inl ⟨Or.inr ⟨⟨by omega, by omega⟩, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩, by
                have := (hT.lb (2 * i) ⟨by omega, by omega⟩).2.2.1; unfold Tab.sa; omega⟩)
            · dsimp only; by_contra hc; exact hnp (Or.inl ⟨Or.inl ⟨by omega, by omega⟩, by omega⟩)
            · dsimp only; by_contra hc; exact hnp (Or.inr ⟨by omega, by omega⟩)
        have hslot_uv : ∀ a, 0x640000 ≤ a → a < 0x730000 → v.getMem (W a) = u.getMem (W a) := fun a ha1 ha2 => by
          have hM : MEMORY_BYTES = 2 ^ 24 := rfl; have hF := hT.F
          refine hSS_uv a (by omega) (Or.inl (by unfold VM_LO; omega)) (by unfold Scr; omega) ?_
          rintro (⟨ho, _⟩ | h5)
          · have := tight (2 * i) (by omega) a ho; unfold RETRY_END at this; omega
          · unfold Tab.sa at h5; omega
        have sP : ∀ j, j ≠ i → j ≠ 2 * i → 1 ≤ j → j < 2 * T.tip0 → ∀ a, Own T j a →
            v.getMem (BitVec.ofNat 64 a) = u.getMem (BitVec.ofNat 64 a) := fun j h1 h2 h3 h4 a ho =>
          hSS_uv.own hT h4 ho (by
            rintro (⟨h5, _⟩ | h5)
            · exact h2 (hT.sep j (2 * i) a h3 h4 (by omega) (by omega) ho h5)
            · exact h1 (hT.sep j i a h3 h4 i1 (by omega) ho (Or.inl ⟨by omega, by omega⟩))) (tight j h4 a ho)
        have hNv_c' : NodeL T v (2 * i) (st0.es.length + 1) ((st0.es ++ [e]).map lowEnt) := by
          simpa only [List.map_append, List.map_singleton] using hNv_c
        rw [push_es] at hex_new
        have Lv : Stored T v tl (2 * i) (k - 1) (st0.es.length + 1) (push e st0) :=
          Stored.afterPut hT bd fl (by omega) hZu hEOk hcap0 hNv_c' hex_new
            (fun a h1 h2 => hSS_uv.own hT (j := 2 * i) (by omega) (Or.inl ⟨by omega, h2⟩) (by
              rintro (⟨_, h5⟩ | h5); exact h5 ⟨h1, h2⟩; unfold Tab.sa at h1 h2 h5; omega)
              (tight (2 * i) (by omega) a (Or.inl ⟨by omega, h2⟩)))
            (fun j h1 h2 h3 => sP j (by have := h1.geZ; omega) h2 ((by omega : 1 ≤ 2 * i).trans h1.geZ) h3)
            hslot_uv
        have Yv : Stored T v tr (2 * i + 1) (k - 1) h.r.es.length h.r :=
          Stored.frame hT bd fr (by omega)
            (fun j h1 h2 => sP j (by have := h1.geZ; omega) (fun h3 => by subst h3; exact absurd h1.geZ (by omega))
              ((by omega : 1 ≤ 2 * i + 1).trans h1.geZ) h2)
            (by rintro a ⟨j, _, hj, l, r⟩; unfold Guard.slot at l r; exact hslot_uv a (by omega) (by omega)) Yu
        have Nv : i ≠ 1 → NodeL T v i rd (es.map lowEnt) := fun h1 =>
          NodeL.frameW hT ⟨by omega, by omega⟩ (fun a ho hs' => (hSS_uv.own hT (by omega) ho (by
            rintro (⟨h5, _⟩ | h5)
            · have := hT.sep i (2 * i) a i1 (by omega) (by omega) (by omega) ho h5; omega
            · exact hs' h5) (tight i (by omega) a ho)).trans (nI a ho)) (z1 h1)
        have hbt_eq : T.bt (2 * i + 1) = T.bt (2 * i) := by
          have := (hT.bt (2 * i) ⟨by omega, by omega⟩).2.1
          rwa [show (2 * i) ^^^ 1 = 2 * i + 1 by
            apply Nat.eq_of_testBit_eq; intro b; cases b <;> simp [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_succ]] at this
        have hbt128 : T.bt (2 * i) ≤ 128 := ((hT.bt (2 * i) ⟨by omega, by omega⟩).1).trans (by decide)
        have hQ_eq : WaitAt T v i (h.s + 1) (newP β (push e st0).es h.r.es h.s) := by
          rw [push_es, ← f4, ← low_newP (st0.es ++ [e]) h.r.es hbt128]
          rw [newP_eq _ _ _ _ (by rw [if_pos e0]; simp; omega)]
          have hget : ((st0.es ++ [e]).map lowEnt).getD (h.s / 2) default = lowEnt e := by
            rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_append_right (by omega)]
            simp [show h.s / 2 - st0.es.length = 0 by omega]
          simp only [e0, if_true, List.length_map]
          rw [show min (h.s / 2) h.r.es.length = h.r.es.length by omega, hget, show h.s / 2 = st0.es.length by omega]
          simpa only [Nat.add_zero, if_true, hbt_eq, List.length_map] using hWv
        have hIv : FtsInv T i s v := hIu.trans ⟨hEv, hUv, hsm_uv, hSS_uv.mono (by
          rintro a (⟨h5, _⟩ | h5)
          · exact Or.inl ⟨2 * i, Sub.upZ (e := 0) (by omega) (Sub.reflZ _), by omega, h5⟩
          · exact Or.inl ⟨i, Sub.reflZ _, by omega, Or.inl ⟨by omega, by omega⟩⟩)⟩
        have lp : (push e st0).es.length = st0.es.length + 1 := by rw [push_es, List.length_append]; rfl
        have xv : Extra v i k es := xu.frame fun a l r => hslot_uv a (by unfold Guard.slot at *; omega) (by unfold Guard.slot at *; omega)
        have hstgv : Staging T tops ds v := safeMemOut_ftsWr_staging hT bd hF_hi hIv.mem stg
        have hIH_run := SimRun.steps_then stp (hIH ⟨push e st0, h.r, h.s + 1, newP β (push e st0).es h.r.es h.s⟩ rfl
          v pv hEv hUv ⟨n2, hAv, hn2'⟩
          (HalfF.mk' Nv hst_v hQ_eq (fun y hy => by have := z4 y hy; dsimp only; rw [lp]; omega)
            (fun y hy => (mem_newP hy).2) xv (by rw [lp]; exact Lv) Yv
            (by dsimp only; omega) (by dsimp only; omega) hl_ev H.er) hstgv)
        refine ⟨kp + (trStepFts (k - 1) tl + trStepFts (k - 1) tr - (stStepFts (k - 1) (push e st0) + stStepFts (k - 1) h.r) + 8 + max (exOverhead tl) (exOverhead tr)),
          by simp [ExecCost.add]; omega, ?_⟩
        refine hIH_run.conseq le_rfl ?_
        rintro w ⟨ok2, h'⟩ c2 ⟨c2_0, ⟨j1, j2, jll, jlr, j3, j4, j5, jU, jsm, jres⟩, _, rfl⟩ _
        unfold FillPostFts; dsimp only at j1 j2 jll jlr j3 j4 j5 jres ⊢
        refine ⟨j1, j2, jll, jlr, by omega, by omega, by simp [ExecCost.add]; omega, jU, hIv.mem.trans jsm, ?_⟩
        cases ok2 with
        | false =>
          simp only [Bool.false_eq_true, if_false] at jres ⊢
          exact ⟨jres.1, jres.2.1, by simp only [ExecCost.add, Nat.zero_add, Nat.add_zero] at *; omega,
            by simp only [ExecCost.add, Nat.zero_add, Nat.add_zero, Nat.mul_add] at *; omega⟩
        | true =>
          simp only [if_true] at jres ⊢
          exact ⟨hIv.trans jres.1, jres.2.1, jres.2.2.1, jres.2.2.2.1, jres.2.2.2.2.1,
            jres.2.2.2.2.2.1, jres.2.2.2.2.2.2.1,
            by simp only [ExecCost.add, Nat.zero_add, Nat.add_zero] at *; omega,
            by simp only [ExecCost.add, Nat.zero_add, Nat.add_zero, Nat.mul_add] at *; omega⟩
    · -- Right child (`h.s % 2 = 1`)
      have e0 : h.s % 2 = 1 := by omega
      have e1 : (h.s + 1) % 2 = 0 := by omega
      rw [e0] at hA2
      simp only [e0, one_ne_zero, if_false]
      have hG := SimRun.steps_then (st1.trans st2)
        (hR t2 h.r p2 hE2 hU2 hA2 (Stored.sameMem hT bd fr (by omega) hm12 zr) H.er hstg2)
      have hmaxR : exOverhead tr ≤ max (exOverhead tl) (exOverhead tr) := Nat.le_max_right _ _
      refine simRun_bind_dyn hG (by omega) ?_
      rintro u ⟨ok, r'⟩ c1 ⟨c1_0, ⟨hr_ev, hr_ws, hr_wc, hr_bl, hUu, hsm_2u, hres⟩, _, rfl⟩ hc1s
      dsimp only at hr_ev hr_ws hr_wc hr_bl hres ⊢
      have hsm_su : SafeMemOut (FtsWr T) s u := (safeMemOut_of_eq hm12 hU.cb0).trans hsm_2u
      have hstR' : stStepFts (k - 1) r' ≤ trStepFts (k - 1) tr := stWt_le ftsStepW (k - 1) hr_ev
      have hcyR' : stCycFts (k - 1) r' ≤ trCycFts (k - 1) tr := stWt_le ftsCycW (k - 1) hr_ev
      cases ok with
      | false =>
        simp only [Bool.false_eq_true, if_false] at hres ⊢
        obtain ⟨pu, hlen', hcs, hcc⟩ := hres
        refine ⟨0, by simp only [ExecCost.add] at *; omega, ?_⟩
        refine (simRun_ret (false, { h with r := r' })).conseq le_rfl ?_
        rintro v y c2 ⟨rfl, rfl, rfl⟩ _
        unfold FillPostFts; dsimp only at *
        refine ⟨H.el, hr_ev, hll, by omega, by omega, by omega, by simp [ExecCost.add]; omega, hUu, hsm_su, ?_⟩
        simp only [Bool.false_eq_true, if_false]
        exact ⟨pu, hq, by simp only [ExecCost.add, Nat.zero_add, Nat.add_zero] at *; omega,
          by simp only [ExecCost.add, Nat.zero_add, Nat.add_zero] at *; omega⟩
      | true =>
        simp only [if_true] at hres ⊢
        obtain ⟨hIu0, hcs, hcc, st0, e, rfl, hlen0, hcap0, pu, hAu, hERu, hEOk, hZu, hex_new⟩ := hres
        rw [← hlen0] at hAu hZu hcap0
        have hIu : FtsInv T i s u := hI2.trans (hIu0.mono fun a ha => by
          rcases ha with ⟨j, hj1, hj2⟩ | ⟨j, hj1, hj2⟩
          · exact Or.inl ⟨j, Sub.upZ (e := 1) (by omega) hj1, hj2⟩
          · exact Or.inr ⟨j, Sub.upZ (e := 1) (by omega) hj1, hj2⟩)
        have hsep := hIu0.other hT bd tight (by omega) i1 (by omega) (fun h => by have := h.geZ; omega)
        have nI : ∀ a, Own T i a → u.getMem (W a) = s.getMem (W a) := fun a ha => (hsep.1 a ha).trans (hm12 _)
        have xu : Extra u i k es := hx_i.frame fun a l r => (hsep.2 a l r).trans (hm12 _)
        have Yu : Stored T u tl (2 * i) (k - 1) h.l.es.length h.l :=
          hIu0.sibling hT bd tight (by omega) (by omega) (fun _ a b => Sub.neZ i1 b a) fl (Stored.sameMem hT bd fl (by omega) hm12 zl)
        obtain ⟨n2, hn2, hn2'⟩ : ∃ n2, u.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 n2 ∧ (i ≠ 1 → n2 = es.length) := by
          by_cases h1 : i = 1
          · exact ⟨(u.getMem (BitVec.ofNat 64 (Tab.sa i))).toNat, by simp, fun h => absurd h1 h⟩
          · exact ⟨es.length, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans (by simpa [List.length_map] using (z1 h1).cnt), fun _ => rfl⟩
        have hZu_node := hZu.lazy.nodeZ (by omega)
        have hYu_node := Yu.lazy.nodeZ (by omega)
        rw [low_es] at hZu_node hYu_node
        have hrm_c : (st0.es.map lowEnt).length < T.room (2 * i + 1) := by
          rw [List.length_map]; exact lt_of_lt_of_le hcap0 (Guard.room fr (by omega))
        obtain ⟨v, kp, cp, hkp, hcp, stp, pv, hAv, hNv_c, hNv_d, hnp_v, hst_v, hWv, rp, mp⟩ :=
          nat_put_emu (es := st0.es.map lowEnt) (ds := h.l.es.map lowEnt) hT hno412 hF_tb pu hIu0.env i1 i2
            (by rw [e0, List.length_map]; exact hAu)
            hERu.1 hERu.2.1 hERu.2.2.2.1 hERu.2.2.1 hERu.2.2.2.2.1 hERu.2.2.2.2.2
            (by rw [e0]; exact hrm_c)
            (by rw [e0, List.length_map]; exact hZu_node)
            (by rw [e1, Nat.add_zero]; exact hYu_node) hn2 ((nI _ (Or.inl ⟨by omega, by omega⟩)).trans z2) hhs_lt
        simp only [e0, List.length_map] at hNv_c mp
        rw [e1, Nat.add_zero] at hNv_d
        rw [e0, e1, Nat.add_zero] at hWv
        have hsm_uv : SafeMemOut (FtsWr T) u v := safeMemOut_of_memEq_fts hT hF_hi mp (fun rng hr => by
          have hM : MEMORY_BYTES = 2 ^ 24 := rfl; have hF := hT.F
          have heb := hT.eb (2 * i + 1) ⟨by omega, by omega⟩
          have hlb := hT.lb (2 * i + 1) ⟨by omega, by omega⟩
          have hrm := lt_of_lt_of_le hcap0 (Guard.room fr (by omega))
          have hhi_e : T.eb (2 * i + 1) + 24 * (st0.es.length + 1) ≤ RETRY_END := by
            have := tight (2 * i + 1) (by omega) (T.eb (2 * i + 1) + 24 * (st0.es.length + 1) - 1)
              (Or.inr ⟨⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩); omega
          have hhi_l : T.lb (2 * i + 1) + 8 * 2 ^ T.bt (2 * i + 1) ≤ RETRY_END := by
            have hpos : 0 < 2 ^ T.bt (2 * i + 1) := Nat.two_pow_pos _
            have := tight (2 * i + 1) (by omega) (T.lb (2 * i + 1) + 8 * 2 ^ T.bt (2 * i + 1) - 1)
              (Or.inr ⟨⟨by omega, by omega⟩, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩); omega
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl
          · exact ⟨(T.F + 112, T.F + 144), by simp [FtsWr, RetryWr], by omega, by omega⟩
          · exact ⟨(0x110000, RETRY_END), by simp [FtsWr, RetryWr], by omega, hhi_e⟩
          · exact ⟨(0x110000, RETRY_END), by simp [FtsWr, RetryWr], by omega, hhi_l⟩
          · exact ⟨(0x110000, RETRY_END), by simp [FtsWr, RetryWr], by unfold Tab.sa; omega, by unfold Tab.sa RETRY_END; omega⟩
          · exact ⟨(0x110000, RETRY_END), by simp [FtsWr, RetryWr], by unfold Tab.sa; omega, by unfold Tab.sa RETRY_END; omega⟩) hUu.cb0
        have hEv : Env T v := safeMemOut_ftsWr_env hT hF_hi hF_tb hIu0.env
          (fun q hq => rp q (by revert hq; cases q <;> decide)) hsm_uv
        have hUv : U1HostInv v := hUu.keep hsm_uv.2.1 hsm_uv.2.2
        have hSS_uv : SameSafe T (fun a => (Own T (2 * i + 1) a ∧ ¬(Tab.sa (2 * i + 1) + 8 ≤ a ∧ a < Tab.sa (2 * i + 1) + 32)) ∨
            (Tab.sa i + 8 ≤ a ∧ a < Tab.sa i + 32)) u v := fun a ha _ hscr hnp => by
          have hM : MEMORY_BYTES = 2 ^ 24 := rfl
          have hrm := lt_of_lt_of_le hcap0 (Guard.room fr (by omega))
          have hlt : a < 2 ^ 64 := by omega
          exact mp _ fun rng hr => by
            rw [bv_ofNat_toNat_of_lt hlt]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl
            · dsimp only; unfold Scr at hscr; omega
            · dsimp only; by_contra hc; exact hnp (Or.inl ⟨Or.inr ⟨⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩, by
                have := (hT.eb (2 * i + 1) ⟨by omega, by omega⟩).2.2.1; unfold Tab.sa; omega⟩)
            · dsimp only; by_contra hc; exact hnp (Or.inl ⟨Or.inr ⟨⟨by omega, by omega⟩, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩, by
                have := (hT.lb (2 * i + 1) ⟨by omega, by omega⟩).2.2.1; unfold Tab.sa; omega⟩)
            · dsimp only; by_contra hc; exact hnp (Or.inl ⟨Or.inl ⟨by omega, by omega⟩, by omega⟩)
            · dsimp only; by_contra hc; exact hnp (Or.inr ⟨by omega, by omega⟩)
        have hslot_uv : ∀ a, 0x640000 ≤ a → a < 0x730000 → v.getMem (W a) = u.getMem (W a) := fun a ha1 ha2 => by
          have hM : MEMORY_BYTES = 2 ^ 24 := rfl; have hF := hT.F
          refine hSS_uv a (by omega) (Or.inl (by unfold VM_LO; omega)) (by unfold Scr; omega) ?_
          rintro (⟨ho, _⟩ | h5)
          · have := tight (2 * i + 1) (by omega) a ho; unfold RETRY_END at this; omega
          · unfold Tab.sa at h5; omega
        have sP : ∀ j, j ≠ i → j ≠ 2 * i + 1 → 1 ≤ j → j < 2 * T.tip0 → ∀ a, Own T j a →
            v.getMem (BitVec.ofNat 64 a) = u.getMem (BitVec.ofNat 64 a) := fun j h1 h2 h3 h4 a ho =>
          hSS_uv.own hT h4 ho (by
            rintro (⟨h5, _⟩ | h5)
            · exact h2 (hT.sep j (2 * i + 1) a h3 h4 (by omega) (by omega) ho h5)
            · exact h1 (hT.sep j i a h3 h4 i1 (by omega) ho (Or.inl ⟨by omega, by omega⟩))) (tight j h4 a ho)
        have hNv_c' : NodeL T v (2 * i + 1) (st0.es.length + 1) ((st0.es ++ [e]).map lowEnt) := by
          simpa only [List.map_append, List.map_singleton] using hNv_c
        rw [push_es] at hex_new
        have Lv : Stored T v tr (2 * i + 1) (k - 1) (st0.es.length + 1) (push e st0) :=
          Stored.afterPut hT bd fr (by omega) hZu hEOk hcap0 hNv_c' hex_new
            (fun a h1 h2 => hSS_uv.own hT (j := 2 * i + 1) (by omega) (Or.inl ⟨by omega, h2⟩) (by
              rintro (⟨_, h5⟩ | h5); exact h5 ⟨h1, h2⟩; unfold Tab.sa at h1 h2 h5; omega)
              (tight (2 * i + 1) (by omega) a (Or.inl ⟨by omega, h2⟩)))
            (fun j h1 h2 h3 => sP j (by have := h1.geZ; omega) h2 ((by omega : 1 ≤ 2 * i + 1).trans h1.geZ) h3)
            hslot_uv
        have Yv : Stored T v tl (2 * i) (k - 1) h.l.es.length h.l :=
          Stored.frame hT bd fl (by omega)
            (fun j h1 h2 => sP j (by have := h1.geZ; omega)
              (fun h3 => by subst h3; exact Sub.neZ i1 h1 (Sub.reflZ _))
              ((by omega : 1 ≤ 2 * i).trans h1.geZ) h2)
            (by rintro a ⟨j, _, hj, l, r⟩; unfold Guard.slot at l r; exact hslot_uv a (by omega) (by omega)) Yu
        have Nv : i ≠ 1 → NodeL T v i rd (es.map lowEnt) := fun h1 =>
          NodeL.frameW hT ⟨by omega, by omega⟩ (fun a ho hs' => (hSS_uv.own hT (by omega) ho (by
            rintro (⟨h5, _⟩ | h5)
            · have := hT.sep i (2 * i + 1) a i1 (by omega) (by omega) (by omega) ho h5; omega
            · exact hs' h5) (tight i (by omega) a ho)).trans (nI a ho)) (z1 h1)
        have hbt_eq : T.bt (2 * i + 1) = T.bt (2 * i) := by
          have := (hT.bt (2 * i) ⟨by omega, by omega⟩).2.1
          rwa [show (2 * i) ^^^ 1 = 2 * i + 1 by
            apply Nat.eq_of_testBit_eq; intro b; cases b <;> simp [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_succ]] at this
        have hbt128 : T.bt (2 * i) ≤ 128 := ((hT.bt (2 * i) ⟨by omega, by omega⟩).1).trans (by decide)
        have hQ_eq : WaitAt T v i (h.s + 1) (newP β h.l.es (push e st0).es h.s) := by
          rw [push_es, ← f4, ← low_newP h.l.es (st0.es ++ [e]) hbt128]
          rw [newP_eq _ _ _ _ (by rw [if_neg (by omega : h.s % 2 ≠ 0)]; simp; omega)]
          have hget : ((st0.es ++ [e]).map lowEnt).getD (h.s / 2) default = lowEnt e := by
            rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_append_right (by omega)]
            simp [show h.s / 2 - st0.es.length = 0 by omega]
          simp only [e0, Nat.one_ne_zero, if_false, List.length_map]
          rw [show min (h.s / 2 + 1) h.l.es.length = h.l.es.length by omega, hget, show h.s / 2 = st0.es.length by omega]
          simpa only [Nat.add_zero, Nat.zero_ne_one, if_false, hbt_eq, List.length_map] using hWv
        have hIv : FtsInv T i s v := hIu.trans ⟨hEv, hUv, hsm_uv, hSS_uv.mono (by
          rintro a (⟨h5, _⟩ | h5)
          · exact Or.inl ⟨2 * i + 1, Sub.upZ (e := 1) (by omega) (Sub.reflZ _), by omega, h5⟩
          · exact Or.inl ⟨i, Sub.reflZ _, by omega, Or.inl ⟨by omega, by omega⟩⟩)⟩
        have lp : (push e st0).es.length = st0.es.length + 1 := by rw [push_es, List.length_append]; rfl
        have xv : Extra v i k es := xu.frame fun a l r => hslot_uv a (by unfold Guard.slot at *; omega) (by unfold Guard.slot at *; omega)
        have hstgv : Staging T tops ds v := safeMemOut_ftsWr_staging hT bd hF_hi hIv.mem stg
        have hIH_run := SimRun.steps_then stp (hIH ⟨h.l, push e st0, h.s + 1, newP β h.l.es (push e st0).es h.s⟩ rfl
          v pv hEv hUv ⟨n2, hAv, hn2'⟩
          (HalfF.mk' Nv hst_v hQ_eq (fun y hy => by have := z4 y hy; dsimp only; rw [lp]; omega)
            (fun y hy => (mem_newP hy).2) xv Yv (by rw [lp]; exact Lv)
            (by dsimp only; omega) (by dsimp only; omega) H.el hr_ev) hstgv)
        refine ⟨kp + (trStepFts (k - 1) tl + trStepFts (k - 1) tr - (stStepFts (k - 1) h.l + stStepFts (k - 1) (push e st0)) + 8 + max (exOverhead tl) (exOverhead tr)),
          by simp [ExecCost.add]; omega, ?_⟩
        refine hIH_run.conseq le_rfl ?_
        rintro w ⟨ok2, h'⟩ c2 ⟨c2_0, ⟨j1, j2, jll, jlr, j3, j4, j5, jU, jsm, jres⟩, _, rfl⟩ _
        unfold FillPostFts; dsimp only at j1 j2 jll jlr j3 j4 j5 jres ⊢
        refine ⟨j1, j2, jll, jlr, by omega, by omega, by simp [ExecCost.add]; omega, jU, hIv.mem.trans jsm, ?_⟩
        cases ok2 with
        | false =>
          simp only [Bool.false_eq_true, if_false] at jres ⊢
          exact ⟨jres.1, jres.2.1, by simp only [ExecCost.add, Nat.zero_add, Nat.add_zero] at *; omega,
            by simp only [ExecCost.add, Nat.zero_add, Nat.add_zero, Nat.mul_add] at *; omega⟩
        | true =>
          simp only [if_true] at jres ⊢
          exact ⟨hIv.trans jres.1, jres.2.1, jres.2.2.1, jres.2.2.2.1, jres.2.2.2.2.1,
            jres.2.2.2.2.2.1, jres.2.2.2.2.2.2.1,
            by simp only [ExecCost.add, Nat.zero_add, Nat.add_zero] at *; omega,
            by simp only [ExecCost.add, Nat.zero_add, Nat.add_zero, Nat.mul_add] at *; omega⟩

/-- Full `fill_fts_emu` by induction on `fuel`. -/
theorem fill_fts_emu {T : Tab} {c : Ctx} {tops : List (Node × Node)} {ds : List Nat}
    (hT : TabOK T) (bd : T.tip0 ≤ 256) (tight : Tight T)
    (hF_hi : VM_HI ≤ T.F) (hF_tb : T.F + 144 ≤ T.tb)
    {β n : Nat} {tl tr : Tr} {i k x rd : Nat} {es : List PEnt}
    (hF : TopE.Sits T (.join β n tl tr) i)
    (hL : NextOKFts T c tops ds tl (2 * i) (k - 1) (2 * x))
    (hR : NextOKFts T c tops ds tr (2 * i + 1) (k - 1) (2 * x + 1)) :
    ∀ (fuel : Nat) (h : HalfP), tl.cap + tr.cap ≤ fuel + h.s → FillOKFts T c tops ds β n tl tr i k x rd es fuel h
  | 0, h, hs => by
    intro s hpc hE hU hA H stg
    have hcap : tl.cap = tr.cap := hF.2.2.2.2.1
    have h1 := Even.capZ H.el; have h2 := Even.capZ H.er; have h3 := H.ll; have h4 := H.lr
    have e : fillP β (nextP c tl (k - 1) (2 * x)) (nextP c tr (k - 1) (2 * x + 1)) 0 h =
        fillP β (nextP c tl (k - 1) (2 * x)) (nextP c tr (k - 1) (2 * x + 1)) 1 h := by
      rw [fillP, fillP]
      cases hq : h.q with
      | cons p q => simp
      | nil =>
        rw [if_neg (by simp), if_pos (by omega), next_full H.el (by omega)]
        simp [← hq]
    rw [e]
    refine fill_step_fts_emu hT bd tight hF_hi hF_tb hF hL hR 0 h (fun h' hs' s' _ _ _ _ H' _ => ?_) s hpc hE hU hA H stg
    have := Even.capZ H'.el; have := Even.capZ H'.er; have := H'.ll; have := H'.lr; omega
  | fuel + 1, h, hs =>
    fill_step_fts_emu hT bd tight hF_hi hF_tb hF hL hR fuel h fun h' hs' =>
      fill_fts_emu hT bd tight hF_hi hF_tb hF hL hR fuel h' (by omega)

/-- Safe-memory analogue of `Stored.afterPair`. -/
private theorem stored_afterPair_safe {T : Tab} {β n st i rd k : Nat} {tl tr : Tr}
    {es : List PEnt} {l r : PSt} {p : Nat × Nat} {q : List (Nat × Nat)} {e : PEnt}
    {s v : MachineState} (ht : TabOK T) (bd : T.tip0 ≤ 256) (tight : Tight T)
    (f : TopE.Sits T (.join β n tl tr) i) (hi : 2 ≤ i) (hk : 1 ≤ k)
    (h : Stored T s (.join β n tl tr) i k rd (.join es l r st (p :: q)))
    (wait : WaitAt T v i st q) (same : SameSafe T (pairWrites i es.length k) s v)
    (post : if k = 1 then Saved v i es.length e else nodeHiBit e.v = 0) :
    Stored T v (.join β n tl tr) i k rd (.join es l r st q) ∧ Extra v i k (es ++ [e]) := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨_, f2, _, _, _, fl, fr⟩ := f
  have b : k = 1 → es.length < 32 := by intro one; rw [if_pos one] at post; exact post.bound
  have own : ∀ j, j < 2 * T.tip0 → ∀ a, Own T j a → ¬(Tab.sa i + 24 ≤ a ∧ a < Tab.sa i + 32) →
      v.getMem (W a) = s.getMem (W a) := by
    intro j hj a ha ne
    refine same.own ht hj ha ?_ (tight j hj a ha)
    rintro (rng | ⟨_, lo, _⟩)
    · exact ne rng
    · have h' := tight _ hj _ ha; unfold RETRY_END at h'; unfold Guard.slot at lo; omega
  have desc : ∀ j, i < j → j < 2 * T.tip0 → ∀ a, Own T j a → v.getMem (W a) = s.getMem (W a) := by
    intro j lt hj a ha
    apply own _ hj _ ha
    intro rng
    exact lt.ne (ht.sep i j a (by omega) (by omega) (by omega) hj (Or.inl ⟨by omega, by omega⟩) ha)
  have f0 := ht.F
  have mem : ∀ j, i < j → ∀ a, belowSlot j a → v.getMem (W a) = s.getMem (W a) := by
    rintro j lt a ⟨d, sub, hd, lo, up⟩
    have := sub.geZ
    unfold Guard.slot at lo up
    refine same _ (by omega) (Or.inl (by unfold VM_LO; omega)) (by unfold Scr; omega) ?_
    rintro (rng | ⟨one, x, y⟩)
    · unfold Tab.sa at rng; omega
    · have := b one; unfold Guard.slot at x y; omega
  have hl : Stored T s tl (2 * i) (k - 1) (min ((st + 1) / 2) (lowTree l).es.length) l :=
    ⟨h.lazy.2.2.2.2.2.1, h.extra.2.1⟩
  have hr : Stored T s tr (2 * i + 1) (k - 1) (min (st / 2) (lowTree r).es.length) r :=
    ⟨h.lazy.2.2.2.2.2.2, h.extra.2.2⟩
  have l' := Stored.frame ht bd fl (by omega) (fun j hj => desc j (by have := hj.geZ; omega)) (mem _ (by omega)) hl
  have r' := Stored.frame ht bd fr (by omega) (fun j hj => desc j (by have := hj.geZ; omega)) (mem _ (by omega)) hr
  have extras : Extra v i k es ∧ Extra v i k (es ++ [e]) := by
    have ex : Extra s i k es := h.extra.1
    by_cases one : k = 1
    · rw [if_pos one] at post
      simp only [Extra, if_pos (show k ≤ 1 by omega)] at ex ⊢
      have old : Slots v i es := by
        intro j lt
        apply (ex j lt).frame
        intro a lo up
        have := slot_room (i := i) (j := j) (by omega) (by have := post.bound; omega)
        refine same a (by omega) (Or.inl (by unfold VM_LO; omega)) (by unfold Scr; omega) ?_
        rintro (rng | ⟨_, x, _⟩)
        · unfold Tab.sa at rng; omega
        · unfold Guard.slot at x up; omega
      exact ⟨old, old.snoc post⟩
    rw [if_neg one] at post
    simp only [Extra, if_neg (show ¬k ≤ 1 by omega)] at ex ⊢
    refine ⟨ex, fun y hy => ?_⟩
    rcases List.mem_append.mp hy with hy | hy
    · exact ex _ hy
    · rw [List.mem_singleton.mp hy]; exact post
  obtain ⟨h1, h2, _, h4, h5, _, _⟩ := h.lazy
  refine ⟨⟨⟨fun ne => NodeL.frameW ht ⟨hi, by omega⟩ (fun a ha n => own i (by omega) a ha (by omega)) (h1 ne),
    (own i (by omega) _ (Or.inl ⟨by omega, by omega⟩) (by omega)).trans h2, wait, h4,
    fun x hx => h5 _ (List.mem_cons_of_mem _ hx), l'.lazy, r'.lazy⟩, extras.1, l'.extra, r'.extra⟩, extras.2⟩

/-- Join step `next_join_fts_emu` (`nat_chk_emu` + `fill_fts_emu` + `fts_join_emu`). -/
theorem next_join_fts_emu {T : Tab} {u pos d i k x β n tr lf : Nat}
    {tl tr' : Tr} {tops : List (Node × Node)} {ds : List Nat}
    (tbl : Table T u pos) (hT : TabOK T) (tight : Tight T)
    (hF_hi : VM_HI ≤ T.F) (hF_tb : T.F + 144 ≤ T.tb)
    (hF : TopE.Sits T (.join β n tl tr') i) (hi : 2 ≤ i)
    (dd : 1 ≤ d) (dk : d + k = u + 2) (hk : 1 ≤ k) (hx : x < 2 ^ d) (idx : i = 2 ^ d + x)
    (hL : NextOKFts T (guarded pos u tops ds tr lf) tops ds tl (2 * i) (k - 1) (2 * x))
    (hR : NextOKFts T (guarded pos u tops ds tr lf) tops ds tr' (2 * i + 1) (k - 1) (2 * x + 1)) :
    NextOKFts T (guarded pos u tops ds tr lf) tops ds (.join β n tl tr') i k x := by
  intro s st hpc hE hU hA hZ hV stg
  cases st with
  | tip => exact hZ.lazy.elim
  | join es l r hs q =>
  have hF' := hF
  have sm := tbl.small
  have bd := sm.2.1
  have hno412 : T.tip0 ≠ 412 := by omega
  obtain ⟨_, f2, f3, _, _, fl, fr⟩ := hF
  have f3' : n = T.cap i := f3 (by omega)
  obtain ⟨v1, v2, v3, v4, v5⟩ := hV
  have hNd : T.Nd i := ⟨hi, by omega⟩
  have hN : NodeL T s i es.length (es.map lowEnt) := hZ.lazy.1 (by omega)
  have cnt : s.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 es.length := by
    simpa [List.length_map] using hN.cnt
  have hlen16 : es.length < 2 ^ 16 := lt_of_le_of_lt (by simpa [List.length_map] using hN.room) (hT.cap i hNd).2.2
  obtain ⟨u1, k1, hk1, st1, hA1, p1, r1, m1⟩ := nat_chk_emu hT hno412 hpc hE hNd hA cnt hlen16
  rw [if_neg (by omega : ¬T.tip0 ≤ i)] at p1
  have hE1 : Env T u1 := env_of_eq' hT hE (fun q hq => r1 q (by revert hq; cases q <;> decide)) m1
  have hU1 : U1HostInv u1 := u1HostInv_of_eq hU m1
  have hI1 : FtsInv T i s u1 := FtsInv.of_eq hE1 hU m1
  have hZ1 : Stored T u1 (.join β n tl tr') i k es.length (.join es l r hs q) :=
    Stored.sameMem hT bd hF' (by omega) m1 hZ
  have hstg1 : Staging T tops ds u1 := stg.frame bd fun _ _ => m1 _
  have hstL := stWt_le ftsStepW (k - 1) v4
  have hstR := stWt_le ftsStepW (k - 1) v5
  have hwk_s : ftsJoinSteps k + 79 ≤ ftsStepW k := by
    rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | hk3
    · decide
    · decide
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
      simp [ftsJoinSteps, ftsStepW]
  have hwk_c : ftsJoinCyc k + 88 ≤ ftsCycW k := by
    rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | hk3
    · decide
    · decide
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
      simp [ftsJoinCyc, ftsCycW]
  rw [nextP]
  by_cases hlt : es.length < n
  · rw [if_pos hlt]
    rw [if_neg (by omega : ¬T.cap i ≤ es.length)] at p1
    have hfill := SimRun.steps_then st1
      (fill_fts_emu hT bd tight hF_hi hF_tb hF' hL hR (rd := es.length) (es := es)
        (tl.cap + tr'.cap) ⟨l, r, hs, q⟩ (by omega) u1 p1 hE1 hU1 ⟨_, hA1, fun _ => rfl⟩ ⟨hZ1, v2, v3, v4, v5⟩ hstg1)
    have hle_fill : k1 + (trStepFts (k - 1) tl + trStepFts (k - 1) tr' - (stStepFts (k - 1) l + stStepFts (k - 1) r) + 8 + max (exOverhead tl) (exOverhead tr')) ≤
        trStepFts k (.join β n tl tr') - stStepFts k (.join es l r hs q) + exOverhead (.join β n tl tr') := by
      simp only [trStepFts, stStepFts, trWt, stWt, exOverhead]
      have : (es.length + 1) * ftsStepW k ≤ n * ftsStepW k := Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    refine simRun_bind_dyn hfill hle_fill ?_
    rintro u ⟨ok, h⟩ c1 ⟨c1_0, ⟨hel, her, hll', hlr', hws, hwc, hbl, hUu, hsm_1u, hres⟩, _, rfl⟩ hc1s
    dsimp only at hel her hll' hlr' hws hwc hbl hres ⊢
    have hsm_su : SafeMemOut (FtsWr T) s u := (safeMemOut_of_eq m1 hU.cb0).trans hsm_1u
    have hstL' := stWt_le ftsStepW (k - 1) hel
    have hstR' := stWt_le ftsStepW (k - 1) her
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, if_false] at hres ⊢
      obtain ⟨pu, _, hcs, hcc⟩ := hres
      refine ⟨0, ?_, ?_⟩
      · simp only [ExecCost.add, trStepFts, stStepFts, trWt, stWt, exOverhead] at *
        have : (es.length + 1) * ftsStepW k ≤ n * ftsStepW k := Nat.mul_le_mul_right _ hlt
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      refine (simRun_ret (false, PSt.join es h.l h.r h.s h.q)).conseq le_rfl ?_
      rintro v y c2 ⟨rfl, rfl, rfl⟩ _
      refine ⟨⟨v1, hll', hlr', hel, her⟩,
        by simp only [stStepFts, stWt] at hws ⊢; omega,
        by simp only [stCycFts, stWt] at hwc ⊢; omega,
        by simp [ExecCost.add, blocks]; omega, hUu, hsm_su, ?_⟩
      simp only [Bool.false_eq_true, if_false]
      exact ⟨pu, rfl,
        by simp only [ExecCost.add, stStepFts, stWt, exOverhead, Nat.zero_add, Nat.add_zero] at hcs hws ⊢; omega,
        by simp only [ExecCost.add, stCycFts, stWt, exOverhead, Nat.zero_add, Nat.add_zero] at hcc hwc ⊢; omega⟩
    | true =>
      simp only [if_true] at hres
      obtain ⟨hIu0, hH, pu, ht0_u, ht2_u, hqne, ⟨n', hAu, hn'⟩, hcs, hcc⟩ := hres
      obtain rfl := hn' (by omega)
      have hIu : FtsInv T i s u := hI1.trans hIu0
      obtain ⟨hl, hr, hs', hq⟩ := h
      cases hq with
      | nil => exact absurd rfl hqne
      | cons p q' =>
      dsimp only at hel her hll' hlr' hws hwc hbl hH hcs hcc ⊢
      obtain ⟨_, z2, z3, _, z5, z6, z7⟩ := hH.stored.lazy
      have n6 := z6.nodeZ (by omega)
      have n7 := z7.nodeZ (by omega)
      simp only [low_es, List.length_map] at n6 n7 z5
      have zp := z5 p List.mem_cons_self
      have hstgu : Staging T tops ds u := safeMemOut_ftsWr_staging hT bd hF_hi hsm_su stg
      have hle_ex : Extra u (2 * i) (k - 1) hl.es := by
        have z := hH.stored.extra.2.1; cases hl <;> first | exact z | exact z.1
      have hre_ex : Extra u (2 * i + 1) (k - 1) hr.es := by
        have z := hH.stored.extra.2.2; cases hr <;> first | exact z | exact z.1
      have hj := fts_join_emu (tr := tr) (lf := lf) tbl hT hF_hi hF_tb hstgu pu hIu0.env hUu hNd f2 hAu (by omega)
        ht0_u ht2_u dd dk hk hx idx z3 n6 n7
        hle_ex hre_ex zp.1 zp.2 (fun z hz => z5 z (List.mem_cons_of_mem _ hz))
      have hle_j : ((⟨k1, k1, 0, 0⟩ : ExecCost).add c1_0).steps + ftsJoinSteps k ≤
          trStepFts k (.join β n tl tr') - stStepFts k (.join es l r hs q) + exOverhead (.join β n tl tr') := by
        simp only [ExecCost.add, trStepFts, stStepFts, trWt, stWt, exOverhead] at hcs hws ⊢
        have : (es.length + 1) * ftsStepW k ≤ n * ftsStepW k := Nat.mul_le_mul_right _ hlt
        rw [Nat.add_mul, Nat.one_mul] at this
        have hstL'' := stWt_le ftsStepW (k - 1) hel
        have hstR'' := stWt_le ftsStepW (k - 1) her
        omega
      refine ⟨ftsJoinSteps k, hle_j, ?_⟩
      have hjm := hj.map fun e => (true, PSt.join (es ++ [e]) hl hr hs' q')
      simp only [map_eq_bind_pure_comp, Function.comp_def] at hjm
      refine hjm.conseq le_rfl ?_
      rintro w y c2 ⟨e, ⟨hcs2, hcc2, hbl2, pw, hEw, hUw, hAw, hERw, hli, hri, hWw, hsm_uw, hSS_uw, hpost⟩, rfl⟩ _
      obtain ⟨hSt_w, hex_w⟩ := stored_afterPair_safe hT bd tight hF' hi hk hH.stored hWw hSS_uw hpost
      have hIw : FtsInv T i s w := hIu.trans ⟨hEw, hUw, hsm_uw, hSS_uw.mono fun a ha => by
        rcases ha with h1 | ⟨h1, hlo, hup⟩
        · exact Or.inl ⟨i, Sub.reflZ _, by omega, Or.inl ⟨by omega, by omega⟩⟩
        · rw [if_pos h1] at hpost; have := hpost.bound
          exact Or.inr ⟨i, Sub.reflZ _, by omega, by unfold Guard.slot at *; omega, by unfold Guard.slot at *; omega⟩⟩
      refine ⟨⟨by simpa using hlt, hH.ll, hH.lr, hel, her⟩,
        by simp only [stStepFts, stWt, List.length_append, List.length_singleton, Nat.add_mul] at hws ⊢; omega,
        by simp only [stCycFts, stWt, List.length_append, List.length_singleton, Nat.add_mul] at hwc ⊢; omega,
        by simp [ExecCost.add, hbl2, blocks, List.length_append, List.length_singleton, Nat.add_mul]; omega,
        hUw, hIw.mem, ?_⟩
      simp only [if_true]
      refine ⟨hIw,
        by simp only [ExecCost.add, stStepFts, stWt, List.length_append, List.length_singleton, Nat.add_mul, Nat.zero_add, Nat.add_zero] at hcs hws ⊢; omega,
        by rw [Nat.mul_comm (ftsWeight k) ORACLE_QUERY_RISCV_CYCLES] at hcc2
           simp only [ExecCost.add, stCycFts, stWt, List.length_append, List.length_singleton, Nat.add_mul, hbl2, Nat.zero_add, Nat.add_zero, Nat.mul_add] at hcc hwc hcc2 ⊢; omega,
        .join es hl hr hs' q', e, rfl, rfl, hlt, pw, hAw, hERw, ⟨by rw [hli]; exact zp.1, by rw [hri]; exact zp.2⟩, hSt_w, hex_w⟩
  · rw [if_neg hlt]
    rw [if_pos (by omega : T.cap i ≤ es.length)] at p1
    refine (SimRun.of_steps_val (false, PSt.join es l r hs q) st1).conseq (by simp [exOverhead]; omega) ?_
    rintro t y c ⟨rfl, rfl, rfl⟩ _
    refine ⟨⟨v1, v2, v3, v4, v5⟩, le_rfl, le_rfl, by simp, hU1, safeMemOut_of_eq m1 hU.cb0, ?_⟩
    simp only [Bool.false_eq_true, if_false]
    exact ⟨p1, trivial, by simp [exOverhead]; omega, by simp [exOverhead]; omega⟩

/-- Recursive `next_fts_emu` for any subtree `t` below the root (`2 ≤ i`). -/
theorem next_fts_emu {T : Tab} {u pos tr lf : Nat} {tops : List (Node × Node)} {ds : List Nat}
    (tbl : Table T u pos) (hT : TabOK T) (tight : Tight T)
    (hF_hi : VM_HI ≤ T.F) (hF_tb : T.F + 144 ≤ T.tb) :
    ∀ (t : Tr) {i d k x : Nat}, TopE.Sits T t i → 2 ≤ i → 1 ≤ d → d + k = u + 2 →
      x < 2 ^ d → i = 2 ^ d + x → NextOKFts T (guarded pos u tops ds tr lf) tops ds t i k x
  | .tip r, i, d, k, x, f, hi, dd, dk, hx, idx => by
    obtain ⟨lo, up, rfl⟩ := f
    have lg : i.log2 = u + 2 := (Nat.log2_eq_iff (by have := tbl.small; omega)).2
      ⟨tbl.tips ▸ lo, by rw [pow_succ, ← tbl.tips]; omega⟩
    rw [idx, TopE.lg hx] at lg
    have eq : x = i - T.tip0 := by rw [tbl.tips, ← lg]; omega
    rw [show k = 0 by omega, eq]
    exact next_tip_fts_emu tbl hT tight hF_hi hF_tb lo up
  | .join β n tl tr', i, d, k, x, f, hi, dd, dk, hx, idx => by
    have hk : 1 ≤ k := by
      by_contra! h
      have := f.2.1; rw [tbl.tips, show u + 2 = d by omega] at this; omega
    exact next_join_fts_emu tbl hT tight hF_hi hF_tb f hi dd dk hk hx idx
      (next_fts_emu tbl hT tight hF_hi hF_tb tl (d := d + 1) f.2.2.2.2.2.1 (by omega) (by omega) (by omega)
        (by rw [pow_succ]; omega) (by rw [pow_succ]; omega))
      (next_fts_emu tbl hT tight hF_hi hF_tb tr' (d := d + 1) f.2.2.2.2.2.2 (by omega) (by omega) (by omega)
        (by rw [pow_succ]; omega) (by rw [pow_succ]; omega))

/-! ### 3. Top-Level FTS Retry Loop (`try_fts_emu`) & `top_ms_search_f` -/

def tryS_fts (T : Tab) (u : Nat) (tl tr : Tr) (l r : PSt) (f n j : Nat) : Nat :=
  (trStepFts (u + 1) tl + trStepFts (u + 1) tr - (stStepFts (u + 1) l + stStepFts (u + 1) r)) +
  430 * f + 38 * n + cWdHyb * (j + 1) +
  (38 * tl.cap + 8 + max (exOverhead tl) (exOverhead tr) + max (21 * 21 + ftsK_hit T) (21 * 17))

def tryC_fts (T : Tab) (u : Nat) (tl tr : Tr) (l r : PSt) (f n j : Nat) : Nat :=
  (trCycFts (u + 1) tl + trCycFts (u + 1) tr - (stCycFts (u + 1) l + stCycFts (u + 1) r)) +
  415 * f + 55 * n + cWdHyb * (j + 1) +
  (8 + max (exOverhead tl) (exOverhead tr) + max (900 + ftsC_hit T) (400 + 20 * 17 + 17))

def TryPostFts (T : Tab) (u cr : Nat) (tl tr : Tr) (l r : PSt) (C_own n : Nat) (s t : MachineState)
    (y : Option ((VT × VT) × BitVec 256)) (c : ExecCost) : Prop :=
  t.pc = SG_PC_NAT_RET ∧
  t.getReg .x8 = 0xfce000#64 ∧ t.getReg .x9 = SG_VM_REGS ∧ t.getReg .x20 = SG_PC_S4_BASE ∧
  HostVmKeep s t ∧ t.getMem SG_CB_REGS = 0#64 ∧
  SafeMemOut (writes T) s t ∧
  c.cycles ≤ C_own + ORACLE_QUERY_RISCV_CYCLES * c.blocks ∧
  c.blocks + blocks (u + 1) l + blocks (u + 1) r ≤ tl.lazyAt ftsWeight (u + 1) + tr.lazyAt ftsWeight (u + 1) + n ∧
  result t (W T.hp) u cr y

/-- Clean `VTAt` safe-memory lift using `FFit h tr x` and `(i + 1) * 2^trHt tr ≤ 512`. -/
private theorem vtAt_safe_lift_ffit {s t : MachineState} {heap : Word}
    (hsafe : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (hheap : heap.toNat + 65536 ≤ VM_LO) :
    ∀ {h : Nat} {tr : Tr} {x : VT} {i : Nat}, FFit h tr x → (i + 1) * 2 ^ trHt tr ≤ 512 → VTAt s heap x i → VTAt t heap x i
  | 0, .tip _, .low _ _ _, i, _, hbd, ⟨⟨m0, m8, m16⟩, m24⟩ => by
    have hi : i < 512 := by simp [trHt] at hbd; omega
    have hsf : ∀ o ≤ 24, SafeWord (heap + BitVec.ofNat 64 (32 * i + o)) := fun o ho => Or.inl (by
      unfold VM_LO at hheap ⊢; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hsf' : ∀ o ≤ 16, SafeWord (heap + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 o) := fun o ho => Or.inl (by
      unfold VM_LO at hheap ⊢; rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)
    exact ⟨⟨(hsafe _ (by simpa using hsf' 0 (by decide))).trans m0,
            (hsafe _ (hsf' 8 (by decide))).trans m8,
            (hsafe _ (hsf' 16 (by decide))).trans m16⟩,
           (hsafe _ (hsf 24 (by decide))).trans m24⟩
  | h + 1, .join _ _ l r, .up _ vx vy _, i, ⟨_, fl, fr⟩, hbd, ⟨⟨m0, m8, m16⟩, hl, hr⟩ => by
    have hp1 : 1 ≤ 2 ^ trHt (.join 0 0 l r) := Nat.one_le_two_pow
    have hi : i < 512 := by
      have : i + 1 ≤ (i + 1) * 2 ^ trHt (.join 0 0 l r) := Nat.le_mul_of_pos_right _ hp1
      simp only [trHt] at this hbd; omega
    have hpowL : 2 ^ (trHt l + 1) ≤ 2 ^ (1 + max (trHt l) (trHt r)) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpowR : 2 ^ (trHt r + 1) ≤ 2 ^ (1 + max (trHt l) (trHt r)) := Nat.pow_le_pow_right (by decide) (by omega)
    have hbdL : (2 * i + 1) * 2 ^ trHt l ≤ 512 := by
      have h1 : (2 * i + 1) * 2 ^ trHt l ≤ (2 * i + 2) * 2 ^ trHt l := Nat.mul_le_mul_right _ (by omega)
      have h2 : (2 * i + 2) * 2 ^ trHt l = (i + 1) * 2 ^ (trHt l + 1) := by rw [pow_succ]; ring
      have h3 : (i + 1) * 2 ^ (trHt l + 1) ≤ (i + 1) * 2 ^ (1 + max (trHt l) (trHt r)) := Nat.mul_le_mul_left _ hpowL
      simp only [trHt] at hbd; omega
    have hbdR : (2 * i + 1 + 1) * 2 ^ trHt r ≤ 512 := by
      have h2 : (2 * i + 1 + 1) * 2 ^ trHt r = (i + 1) * 2 ^ (trHt r + 1) := by rw [pow_succ]; ring
      have h3 : (i + 1) * 2 ^ (trHt r + 1) ≤ (i + 1) * 2 ^ (1 + max (trHt l) (trHt r)) := Nat.mul_le_mul_left _ hpowR
      simp only [trHt] at hbd; omega
    have hsf' : ∀ o ≤ 16, SafeWord (heap + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 o) := fun o ho => Or.inl (by
      unfold VM_LO at hheap ⊢; rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)
    exact ⟨⟨(hsafe _ (by simpa using hsf' 0 (by decide))).trans m0,
            (hsafe _ (hsf' 8 (by decide))).trans m8,
            (hsafe _ (hsf' 16 (by decide))).trans m16⟩,
           vtAt_safe_lift_ffit hsafe hheap fl hbdL hl,
           vtAt_safe_lift_ffit hsafe hheap fr hbdR hr⟩
  | 0, .tip _, .up .., _, hf, _, _ => hf.elim
  | 0, .join .., _, _, hf, _, _ => hf.elim
  | _ + 1, .tip _, _, _, hf, _, _ => hf.elim
  | _ + 1, .join .., .low .., _, hf, _, _ => hf.elim

/-- Clean `MidAt` safe-memory lift using `FFit h tr x` and `(i + 1) * 2^trHt tr ≤ 512` (so every `opening j < 0x740000 < VM_LO`). -/
private theorem midAt_safe_lift {s t : MachineState}
    (hsafe : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w) :
    ∀ {h : Nat} {tr : Tr} {x : VT} {k i : Nat}, FFit h tr x → (i + 1) * 2 ^ trHt tr ≤ 512 → MidAt s x k i → MidAt t x k i
  | 0, .tip _, .low _ _ _, _, i, _, hbd, ⟨m0, m8, m16⟩ => by
    have hi : i < 512 := by simp [trHt] at hbd; omega
    have hsf : ∀ o ≤ 16, SafeWord (W (opening i) + BitVec.ofNat 64 o) := fun o ho => Or.inl (by
      unfold W opening VM_LO; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)
    exact ⟨(hsafe _ (by simpa using hsf 0 (by decide))).trans m0,
           (hsafe _ (hsf 8 (by decide))).trans m8,
           (hsafe _ (hsf 16 (by decide))).trans m16⟩
  | h + 1, .join _ _ l r, .up _ vx vy _, k, i, ⟨_, fl, fr⟩, hbd, ⟨hm, hml, hmr⟩ => by
    have hp1 : 1 ≤ 2 ^ trHt (.join 0 0 l r) := Nat.one_le_two_pow
    have hi : i < 512 := by
      have : i + 1 ≤ (i + 1) * 2 ^ trHt (.join 0 0 l r) := Nat.le_mul_of_pos_right _ hp1
      simp only [trHt] at this hbd; omega
    have hpowL : 2 ^ (trHt l + 1) ≤ 2 ^ (1 + max (trHt l) (trHt r)) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpowR : 2 ^ (trHt r + 1) ≤ 2 ^ (1 + max (trHt l) (trHt r)) := Nat.pow_le_pow_right (by decide) (by omega)
    have hbdL : (2 * i + 1) * 2 ^ trHt l ≤ 512 := by
      have h1 : (2 * i + 1) * 2 ^ trHt l ≤ (2 * i + 2) * 2 ^ trHt l := Nat.mul_le_mul_right _ (by omega)
      have h2 : (2 * i + 2) * 2 ^ trHt l = (i + 1) * 2 ^ (trHt l + 1) := by rw [pow_succ]; ring
      have h3 : (i + 1) * 2 ^ (trHt l + 1) ≤ (i + 1) * 2 ^ (1 + max (trHt l) (trHt r)) := Nat.mul_le_mul_left _ hpowL
      simp only [trHt] at hbd; omega
    have hbdR : (2 * i + 1 + 1) * 2 ^ trHt r ≤ 512 := by
      have h2 : (2 * i + 1 + 1) * 2 ^ trHt r = (i + 1) * 2 ^ (trHt r + 1) := by rw [pow_succ]; ring
      have h3 : (i + 1) * 2 ^ (trHt r + 1) ≤ (i + 1) * 2 ^ (1 + max (trHt l) (trHt r)) := Nat.mul_le_mul_left _ hpowR
      simp only [trHt] at hbd; omega
    refine ⟨fun hk => ?_, midAt_safe_lift hsafe fl hbdL hml, midAt_safe_lift hsafe fr hbdR hmr⟩
    obtain ⟨m0, m8, m16⟩ := hm hk
    have hsf : ∀ o ≤ 16, SafeWord (W (opening i) + BitVec.ofNat 64 o) := fun o ho => Or.inl (by
      unfold W opening VM_LO; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)
    exact ⟨(hsafe _ (by simpa using hsf 0 (by decide))).trans m0,
           (hsafe _ (hsf 8 (by decide))).trans m8,
           (hsafe _ (hsf 16 (by decide))).trans m16⟩
  | 0, .tip _, .up .., _, _, hf, _, _ => hf.elim
  | 0, .join .., _, _, _, hf, _, _ => hf.elim
  | _ + 1, .tip _, _, _, _, hf, _, _ => hf.elim
  | _ + 1, .join .., .low .., _, _, hf, _, _ => hf.elim

private def trHtFtsOk : Tr → Bool
  | .tip _ => true
  | .join _ _ tl tr => decide (3 * 2 ^ trHt tl ≤ 512) && decide (4 * 2 ^ trHt tr ≤ 512)

private theorem trHt_ftsShape_le (u : Nat) (hu : 4 ≤ u) (hu' : u ≤ 6) :
    trHtFtsOk (ftsShape u) = true := by
  interval_cases u <;> decide +kernel

private theorem result_safe_lift_fts {u cr : Nat} {y : Option ((VT × VT) × BitVec 256)}
    {s t : MachineState} (hu : 4 ≤ u) (hu' : u ≤ 6)
    (hsafe : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (hx10 : t.getReg .x10 = s.getReg .x10)
    (hres : result s 0xb0000#64 u cr y) : result t 0xb0000#64 u cr y := by
  rcases y with _ | ⟨p, ans⟩
  · exact hx10.trans hres
  · obtain ⟨one, pair, wdigs⟩ := hres
    obtain ⟨β, tl, tr, hsh⟩ := Guard.root hu (by omega)
    have hht := trHt_ftsShape_le u hu hu'
    rw [hsh] at hht
    simp only [trHtFtsOk, Bool.and_eq_true, decide_eq_true_eq] at hht
    have hfit := pair.fit
    rw [hsh] at hfit
    have hheap_lo : (0xb0000#64 : Word).toNat + 65536 ≤ VM_LO := by decide
    refine ⟨hx10.trans one, ⟨pair.fit,
      vtAt_safe_lift_ffit hsafe hheap_lo hfit.1 hht.1 pair.left,
      vtAt_safe_lift_ffit hsafe hheap_lo hfit.2 hht.2 pair.right,
      midAt_safe_lift hsafe hfit.1 hht.1 pair.mids.1,
      midAt_safe_lift hsafe hfit.2 hht.2 pair.mids.2⟩,
      wdigs_safe_lift (by decide) hsafe wdigs⟩

theorem try_fts_emu {T : Tab} {u pos β tree lf cr rowAddr : Nat} {tl tr : Tr}
    {tops : List (Node × Node)} {ds : List Nat}
    (tbl : Table T u pos) (g : GU T ⟨0, tree, lf, cr, rowAddr⟩)
    (lim : Lim T) (tight : Tight T) (hM : TabM M_vm T)
    (hF_hi : VM_HI + 48 ≤ T.F) (heap : T.hp = 0xb0000)
    (shape : ftsShape u = .join β (mTop 4) tl tr) :
    ∀ (f n j : Nat) (h : HalfP) (s : MachineState),
      s.pc = nuP 39 → Env T s → U1HostInv s → AtJ T s 1 0 →
      HalfF T β (mTop 4) tl tr 1 (u + 2) 0 [] h s → h.q = [] →
      Staging T tops ds s → UAt T ⟨0, tree, lf, cr, rowAddr⟩ n j s →
      s.getMem (BitVec.ofNat 64 T.F) = SG_CB_EXIT_PC →
      Valid (u + 1) tl h.l → Valid (u + 1) tr h.r →
      1 ≤ n → n < 2 ^ 32 → j < 2 ^ 32 → tl.cap + tr.cap < f + h.s →
      SimRun emuSignImage s
        (tryP (guarded pos u tops ds tree lf) (accU (skipOK 0) 0 cr) β tl tr (u + 2) f n j h)
        (tryS_fts T u tl tr h.l h.r f n j)
        (TryPostFts T u cr tl tr h.l h.r (tryC_fts T u tl tr h.l h.r f n j) n s)
  | 0, n, j, h, s, _, _, _, _, H, _, _, _, _, _, _, _, _, _, hf => by
    have := H.ll; have := H.lr; have := Even.capZ H.el; have := Even.capZ H.er; omega
  | f + 1, n, j, h, s, hpc, hE, hU, hA, H, hq, stg, hu, hFexit, wl, wr, n1, n2, j2, hf => by
    have hT := g.ok
    have sm := tbl.small
    have bd := sm.2.1
    have h4 : 4 ≤ T.tip0 := by omega
    have hF_hi0 : VM_HI ≤ T.F := by omega
    have hF_tb : T.F + 144 ≤ T.tb := g.tb
    have hF_safe : T.F + 144 ≤ VM_LO ∨ VM_HI ≤ T.F := Or.inr hF_hi0
    have htb_safe : T.tb + 32 ≤ VM_LO ∨ VM_HI ≤ T.tb := Or.inr (by omega)
    have hB : UB = 0x4900 := rfl
    have hM24 : MEMORY_BYTES = 2 ^ 24 := rfl
    have hF' := hT.F
    have fit := tbl.sits
    rw [shape] at fit
    have fc : tl.cap = tr.cap := fit.2.2.2.2.1
    have fl := fit.2.2.2.2.2.1
    have fr := fit.2.2.2.2.2.2
    let c := guarded pos u tops ds tree lf
    have hL := next_fts_emu (tr := tree) (lf := lf) (tops := tops) (ds := ds) tbl hT tight hF_hi0 hF_tb tl (d := 1) (k := u + 1) (x := 0) fl (by decide) le_rfl (by omega) (by decide) rfl
    have hR := next_fts_emu (tr := tree) (lf := lf) (tops := tops) (ds := ds) tbl hT tight hF_hi0 hF_tb tr (d := 1) (k := u + 1) (x := 1) fr (by decide) le_rfl (by omega) (by decide) rfl
    have hfill := fill_fts_emu (k := u + 2) (x := 0) hT bd tight hF_hi0 hF_tb fit hL hR (rd := 0) (es := [])
      (tl.cap + tr.cap) h (by omega) s hpc hE hU hA H stg
    have plain : Finishes c := up (finishes pos tops ds) _ _ _ _
    have hval := fill_valid (b := β) (next_valid c plain tl (u + 1) 0) (next_valid c plain tr (u + 1) 1)
      (tl.cap + tr.cap) h h ⟨wl, wr, le_rfl, le_rfl, by simp [hq]⟩
    have hadv := fill_advance (β := β) (nl := nextP c tl (u + 1) 0) (nr := nextP c tr (u + 1) 1) (tl.cap + tr.cap) h
    have hfill' := (hfill.inv hval).inv hadv
    rw [show u + 2 - 1 = u + 1 by omega] at hfill'
    rw [tryP]
    refine simRun_bind_dyn hfill' (by unfold tryS_fts; omega) ?_
    rintro s1 ⟨ok, h'⟩ c1 ⟨⟨⟨hel', her', _, _, hws', hwc', hbl', hU1, hsm1, hres⟩, hval'⟩, hadv'⟩ hc1s
    dsimp only at hel' her' hws' hwc' hbl' hres hval' hadv' ⊢
    rw [show u + 2 - 1 = u + 1 by omega] at hws' hwc' hbl' hres
    have hstL' : stStepFts (u + 1) h'.l ≤ trStepFts (u + 1) tl := stWt_le ftsStepW (u + 1) hel'
    have hstR' : stStepFts (u + 1) h'.r ≤ trStepFts (u + 1) tr := stWt_le ftsStepW (u + 1) her'
    have hcyL' : stCycFts (u + 1) h'.l ≤ trCycFts (u + 1) tl := stWt_le ftsCycW (u + 1) hel'
    have hcyR' : stCycFts (u + 1) h'.r ≤ trCycFts (u + 1) tr := stWt_le ftsCycW (u + 1) her'
    have hblL' := blocks_le (u + 1) hel'; have hblR' := blocks_le (u + 1) her'
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, if_false] at hres ⊢
      obtain ⟨p1, _, hcs1, hcc1⟩ := hres
      obtain ⟨t_f, stf, ptf, r10f, r8f, r9f, r20f, mf⟩ := nat_fail_emu s1 p1
      rw [hU1.vmRegs] at r9f; rw [hU1.s4Base] at r20f
      refine ⟨6, by unfold tryS_fts; omega, ?_⟩
      refine (SimRun.of_steps_val (none : Option ((VT × VT) × BitVec 256)) stf).conseq le_rfl ?_
      rintro v y c2 ⟨rfl, rfl, rfl⟩ _
      have hsm_fin : SafeMemOut (writes T) s v :=
        (safeMemOut_ftsWr_writes hsm1).trans (safeMemOut_of_eq mf hU1.cb0)
      refine ⟨ptf, r8f, r9f, r20f, hsm_fin.2.1, hsm_fin.2.2, hsm_fin,
        by unfold tryC_fts; simp [ExecCost.add]; omega,
        by simp [ExecCost.add]; omega, r10f⟩
    | true =>
      simp only [if_true] at hres ⊢
      obtain ⟨hI1, hH1, p1, h1_t0, h1_t2, hqne, hA1, hcs1, hcc1⟩ := hres
      have hFexit1 : s1.getMem (BitVec.ofNat 64 T.F) = SG_CB_EXIT_PC :=
        (safeMemOut_ftsWr_keep hT hF_hi0 hsm1 T.F (by omega)).trans hFexit
      have hu1 : UAt T ⟨0, tree, lf, cr, rowAddr⟩ n j s1 :=
        ⟨safeMemOut_ftsWr_fix g hF_hi0 hsm1 hu.fix,
         (safeMemOut_ftsWr_keep hT hF_hi0 hsm1 _ (by omega)).trans hu.n,
         (safeMemOut_ftsWr_keep hT hF_hi0 hsm1 _ (by omega)).trans hu.j,
         (safeMemOut_ftsWr_keep hT hF_hi0 hsm1 _ (by omega)).trans hu.w,
         (safeMemOut_ftsWr_keep hT hF_hi0 hsm1 _ (by omega)).trans hu.tb⟩
      have hstg1 : Staging T tops ds s1 := safeMemOut_ftsWr_staging hT bd hF_hi0 hsm1 stg
      have hqlen : h'.q.length ≤ tl.cap := wait_len hH1.stored.lazy.2.2.1 fun p hp => by
        have := hval'.q p hp; have := Even.capZ hel'; have := Even.capZ her'; omega
      have hs'_gt := hadv'.2 hq hqne
      obtain ⟨n1', hA1', _⟩ := hA1
      obtain ⟨e0, ps, hw0, hw1, hw2, hw3⟩ := hH1.stored.lazy.2.2.1
      cases ps with
      | nil => exact absurd hw0 hqne
      | cons y0 ps' =>
      have hhs1_lt : h'.s < 2 ^ 64 := by
        have hrm := (hH1.stored.lazy.2.2.2.2.2.1.nodeZ (by decide)).room
        have heb0 : T.eb 2 + 24 * T.room 2 ≤ srEntHi := (hT.eb 2 ⟨by decide, by omega⟩).2.2.2
        have hse : srEntHi ≤ MEMORY_BYTES := by decide
        have hll1 : h'.l.es.length = (h'.s + 1) / 2 := hH1.ll
        simp only [low_es, List.length_map, Nat.mul_one] at hrm
        omega
      have hy0_lt : y0 + 1 < 2 ^ 64 := by
        have hmem := hval'.q (prU h'.s e0 y0) (by rw [hw0]; exact List.mem_cons_self)
        have hcL := Even.capZ hel'; have hcR := Even.capZ her'
        have hrl : tl.cap ≤ T.room 2 := Guard.room fl (by decide)
        have hrr : tr.cap ≤ T.room 3 := Guard.room fr (by decide)
        have hcp2 := (hT.cap 2 ⟨by decide, by omega⟩).2.2
        have hcp3 := (hT.cap 3 ⟨by decide, by omega⟩).2.2
        unfold prU at hmem; split_ifs at hmem <;> omega
      obtain ⟨s2, kp, hkp, stp, p2, h2_t0, _, _, hA2, rp, mp⟩ :=
        nat_pop_emu hT p1 le_rfl (by omega) hA1' h1_t0 (h1_t2.trans hw2) hy0_lt hw1
      rw [if_pos rfl] at p2
      have hE2 : Env T s2 := env_of_eq' hT hI1.env (fun q hq => rp q (by revert hq; cases q <;> decide)) mp
      have hU2 : U1HostInv s2 := u1HostInv_of_eq hU1 mp
      have hH2 : HalfF T β (mTop 4) tl tr 1 (u + 2) 0 [] h' s2 :=
        ⟨Stored.sameMem hT bd fit le_rfl mp hH1.stored, hH1.ll, hH1.lr, hel', her'⟩
      have hu2 : UAt T ⟨0, tree, lf, cr, rowAddr⟩ n j s2 :=
        ⟨fixK g (fun _ _ => mp _) hu1.fix, (mp _).trans hu1.n, (mp _).trans hu1.j,
         (mp _).trans hu1.w, (mp _).trans hu1.tb⟩
      have hstg2 : Staging T tops ds s2 := hstg1.frame bd fun _ _ => mp _
      have hFexit2 : s2.getMem (BitVec.ofNat 64 T.F) = SG_CB_EXIT_PC := (mp _).trans hFexit1
      have hq_ok : ∀ p ∈ h'.q, p.1 < h'.l.es.length ∧ p.2 < h'.r.es.length := by
        simpa only [low_es, List.length_map] using hH2.stored.lazy.2.2.2.2.1
      have hel_ex : Extra s2 2 (u + 1) h'.l.es := by
        have z : Extras s2 2 (u + 1) h'.l := hH2.stored.extra.2.1
        generalize h'.l = stL at z ⊢; cases stL <;> first | exact z | exact z.1
      have her_ex : Extra s2 3 (u + 1) h'.r.es := by
        have z : Extras s2 3 (u + 1) h'.r := hH2.stored.extra.2.2
        generalize h'.r = stR at z ⊢; cases stR <;> first | exact z | exact z.1
      have hku : 2 ≤ u + 1 := by have := tbl.hu; omega
      have hHit_u1 : ∀ (p : Nat × Nat) (a : BitVec 256) (wd : List Nat) (g_hit : MachineState),
          p ∈ h'.q → decodeHWotsTarget 0 cr a = some wd → skipOK 0 wd = true →
          g_hit.pc = ad SG_PC_ms_search 69 → Env T g_hit →
          LazyAt T g_hit (.join β (mTop 4) tl tr) 1 0 (.join [] (lowTree h'.l) (lowTree h'.r) h'.s h'.q) →
          ub g_hit 144 = 1#64 →
          g_hit.getMem (BitVec.ofNat 64 (T.F + 104)) = BitVec.ofNat 64 T.tb →
          g_hit.getReg .x9 = BitVec.ofNat 64 T.tb →
          g_hit.getMem (BitVec.ofNat 64 (T.hp + 88)) = BitVec.ofNat 64 p.1 →
          g_hit.getMem (BitVec.ofNat 64 (T.hp + 120)) = BitVec.ofNat 64 p.2 →
          WDigs g_hit wd (htL 0) →
          (∀ w : Word, SafeWord w → (∀ rng ∈ u1R T, w.toNat < rng.1 ∨ rng.2 ≤ w.toNat) → g_hit.getMem w = s2.getMem w) →
          HybRunAt SG_CB_REGS g_hit (pure ()) (ftsK_hit T) (fun g_end _ c_hit =>
            c_hit.cycles ≤ ftsC_hit T ∧ c_hit.blocks = 0 ∧ c_hit.calls = 0 ∧
            g_end.pc = SG_CB_EXIT_PC ∧
            (∀ w : Word, SafeWord w → (∀ rng ∈ writes T, w.toNat < rng.1 ∨ rng.2 ≤ w.toNat) → g_end.getMem w = s2.getMem w) ∧
            result g_end (W T.hp) u cr (if h'.l.twins || h'.r.twins then none else some ((h'.l.pick p.1, h'.r.pick p.2), a))) := by
        intro p a wd g_hit hp hdec _ hpc_h hE_h hL_h hw_h htb_h h9_h hw1_h hw2_h hwd_h hmem_h
        have hF_gh : g_hit.getMem (BitVec.ofNat 64 T.F) = SG_CB_EXIT_PC := by
          have hsw : SafeWord (BitVec.ofNat 64 T.F) := Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
          exact (hmem_h _ hsw (by
            rw [bv_ofNat_toNat_of_lt (by omega)]
            have hE0 : 0x200000 ≤ RETRY_END := by decide
            have hs1 : Tab.sa 1 = 0x110020 := rfl
            have hnums := g.nums; have hGF := g.F
            simp only [u1R, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)).trans hFexit2
        have hslot_gh : ∀ x, 0x640000 ≤ x → x < 0x730000 → g_hit.getMem (W x) = s2.getMem (W x) := fun x hx1 hx2 => by
          have hsw : SafeWord (W x) := Or.inl (by unfold W VM_LO; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
          exact hmem_h _ hsw (by
            unfold W; rw [bv_ofNat_toNat_of_lt (by omega)]
            simp only [u1R, heap, UB, Tab.sa, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
        have hH_gh : HalfF T β (mTop 4) tl tr 1 (u + 2) 0 [] h' g_hit :=
          restoreHalf bd fit hH2 hslot_gh h'.q hL_h
        have hacc := accExit_fts_hyb tbl g hM hF_safe htb_safe lim shape hpc_h
          ⟨hE_h, htb_h, tbl.flag⟩ h9_h hH_gh hval'.l hval'.r hp hw_h hw1_h hw2_h hdec hwd_h
        refine hacc.conseq le_rfl fun g_end _ ch ⟨hcy, hbl, hcl, hpc_e, _, hmem_e, hres_e⟩ _ => ?_
        have hpc_exit : g_end.pc = SG_CB_EXIT_PC := hpc_e.trans (by rw [hF_gh]; decide)
        have hmem_s2 : ∀ w : Word, SafeWord w → (∀ rng ∈ writes T, w.toNat < rng.1 ∨ rng.2 ≤ w.toNat) → g_end.getMem w = s2.getMem w :=
          fun w hw ho => (hmem_e w ho).trans (hmem_h w hw (fun rng hr => by
            have hE0 : 0x200000 ≤ RETRY_END := by decide
            have hs1 : Tab.sa 1 = 0x110020 := rfl
            simp only [u1R, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · have := ho (UB, UB + 0xb8) (by simp [writes, RU]); dsimp only at this ⊢; omega
            · have := ho (UB, UB + 0xb8) (by simp [writes, RU]); dsimp only at this ⊢; omega
            · have := ho (UB, UB + 0xb8) (by simp [writes, RU]); dsimp only at this ⊢; omega
            · exact ho (0x1260, 0x1310) (by simp [writes, RU])
            · have := ho (0x110000, RETRY_END) (by simp [writes, RU]); dsimp only at this ⊢; omega
            · have := ho (T.hp + 64, T.hp + 64 * T.tip0) (by simp [writes, RU]); dsimp only at this ⊢; omega
            · have := ho (T.hp + 64, T.hp + 64 * T.tip0) (by simp [writes, RU]); dsimp only at this ⊢; omega
            · exact ho (T.F - 48, T.F) (by simp [writes, RU])
            · have := ho (T.F + 112, T.F + 144) (by simp [writes, RU]); dsimp only at this ⊢; omega))
        exact ⟨hcy, hbl, hcl, hpc_exit, hmem_s2, hres_e⟩
      have hFail_u1 : ∀ (g_fail : MachineState),
          g_fail.pc = ufP → g_fail.getReg .x2 = BitVec.ofNat 64 T.F →
          (∀ w : Word, SafeWord w → (∀ rng ∈ u1R T, w.toNat < rng.1 ∨ rng.2 ≤ w.toNat) → g_fail.getMem w = s2.getMem w) →
          ∃ g_end kf cf, kf ≤ 17 ∧ cf ≤ 17 ∧ ColdSteps g_fail kf cf g_end ∧
            g_end.pc = SG_CB_EXIT_PC ∧ g_end.getReg .x10 = 0#64 ∧ ∀ w, g_end.getMem w = g_fail.getMem w := by
        intro g_fail hpc_f hsp_f hmem_f
        have hF_gf : g_fail.getMem (BitVec.ofNat 64 T.F) = SG_CB_EXIT_PC := by
          have hsw : SafeWord (BitVec.ofNat 64 T.F) := Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
          exact (hmem_f _ hsw (by
            rw [bv_ofNat_toNat_of_lt (by omega)]
            have hE0 : 0x200000 ≤ RETRY_END := by decide
            have hs1 : Tab.sa 1 = 0x110020 := rfl
            have hnums := g.nums; have hGF := g.F
            simp only [u1R, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)).trans hFexit2
        obtain ⟨g_end, st_f, pc_f, _, x10_f, m_f⟩ :=
          failS_cold hF'.1 (by omega) hF_safe hpc_f hsp_f
        exact ⟨g_end, 17, 17, le_rfl, le_rfl, st_f, pc_f.trans (by rw [hF_gf]; decide), x10_f, m_f⟩
      have hu1_raw := u1_offers_emu (c := c) (k := u + 2) (h := lower h') g hF_hi p2 hU2 h2_t0 fit (fun _ _ => by simp [c, guarded, upCtx]) hE2
        ⟨n1', hA2, fun h => absurd rfl h⟩ (project hH2) hqne hu2 n1 n2 j2 hHit_u1 hFail_u1
      change SimRun emuSignImage s2
        (offP c (accU (skipOK 0) 0 cr) (u + 2) (lowTree h'.l) (lowTree h'.r) h'.q n j)
        (410 + 38 * h'.q.length + cWdHyb * (j + 1) + max (21 * 21 + ftsK_hit T) (21 * 17)) _ at hu1_raw
      rw [sameOffers hku hel_ex her_ex c (accU (skipOK 0) 0 cr) (u + 2) h'.q hq_ok] at hu1_raw
      have hu1_run := SimRun.steps_then stp hu1_raw
      have hsm_s2 : SafeMemOut (writes T) s s2 := (safeMemOut_ftsWr_writes hsm1).trans (safeMemOut_of_eq mp hU1.cb0)
      have hstep_u1_le : c1.steps + (kp + (410 + 38 * h'.q.length + cWdHyb * (j + 1) + max (21 * 21 + ftsK_hit T) (21 * 17))) ≤
          tryS_fts T u tl tr h.l h.r (f + 1) n j := by
        unfold tryS_fts
        have : 38 * h'.q.length ≤ 38 * tl.cap := Nat.mul_le_mul_left 38 hqlen
        omega
      refine ⟨tryS_fts T u tl tr h.l h.r (f + 1) n j - c1.steps, by omega, ?_⟩
      refine simRun_bind_dyn hu1_run (by omega) ?_
      rintro s3 y c2 ⟨c2_0, ⟨hbl2, hca2, hvm2, hcb2, hrest2⟩, _, rfl⟩ hc2s
      rcases y with (_ | ⟨p', a⟩) | ⟨n', j'⟩
      · -- Exhausted
        obtain ⟨p3, r10_3, r8_3, r9_3, r20_3, hsm_23, hcy2⟩ := hrest2
        refine ⟨0, by omega, ?_⟩
        refine (simRun_ret (none : Option ((VT × VT) × BitVec 256))).conseq le_rfl ?_
        rintro v r c3 ⟨rfl, rfl, rfl⟩ _
        have hsm_all : SafeMemOut (writes T) s v := hsm_s2.trans (safeMemOut_u1R_writes h4 hsm_23)
        refine ⟨p3, r8_3, r9_3, r20_3, hsm_all.2.1, hsm_all.2.2, hsm_all,
          by unfold tryC_fts; simp only [ExecCost.add, hbl2, Nat.mul_add, Nat.zero_add, Nat.add_zero] at *; omega,
          by simp only [ExecCost.add, hbl2] at *; omega, r10_3⟩
      · -- Accepted
        obtain ⟨p3, r8_3, r9_3, r20_3, ⟨g_end, ⟨hmem_g, hres_g⟩, r10_3, hsafe_3⟩, hcy2⟩ := hrest2
        refine ⟨0, by omega, ?_⟩
        refine (simRun_ret (if h'.l.twins || h'.r.twins then none else some ((h'.l.pick p'.1, h'.r.pick p'.2), a))).conseq le_rfl ?_
        rintro v r c3 ⟨rfl, rfl, rfl⟩ _
        have hsm_23 : SafeMemOut (writes T) s2 v :=
          ⟨fun w hw ho => (hsafe_3 w hw).trans (hmem_g w hw ho), hvm2, hcb2⟩
        have hsm_all : SafeMemOut (writes T) s v := hsm_s2.trans hsm_23
        refine ⟨p3, r8_3, r9_3, r20_3, hsm_all.2.1, hsm_all.2.2, hsm_all,
          by unfold tryC_fts; simp only [ExecCost.add, hbl2, Nat.mul_add, Nat.zero_add, Nat.add_zero] at *; omega,
          by simp only [ExecCost.add, hbl2] at *; omega, ?_⟩
        have heq_hp : W T.hp = 0xb0000#64 := by unfold W; rw [heap]
        rw [heq_hp] at hres_g ⊢
        exact result_safe_lift_fts tbl.hu (by have := tbl.hu'; omega) hsafe_3 r10_3 hres_g
      · -- Continue
        obtain ⟨p3, hU3, _, hsm_23, hE3, hA3, hH3, hu3, hn1', hnc, hclen, hjj', hst2, hcy2⟩ := hrest2
        have hkeep23 : ∀ x, (0x4998 ≤ x ∧ x < 0x49a8 ∨ 0xc0000 ≤ x ∧ x < 0xc4000 ∨ 0x640000 ≤ x ∧ x < 0x730000) →
            s3.getMem (W x) = s2.getMem (W x) := fun x hx => by
          have hsw : SafeWord (W x) := Or.inl (by unfold W VM_LO; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
          exact hsm_23.1 _ hsw (by
            unfold W; rw [bv_ofNat_toNat_of_lt (by omega)]
            simp only [u1R, heap, UB, Tab.sa, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
        have hH3' : HalfF T β (mTop 4) tl tr 1 (u + 2) 0 [] { h' with q := [] } s3 :=
          restoreHalf bd fit hH2 (fun x hx1 hx2 => hkeep23 x (Or.inr (Or.inr ⟨hx1, hx2⟩))) [] hH3.lazy
        have hstg3 : Staging T tops ds s3 := hstg2.frame bd fun x hx => hkeep23 x (hx.elim Or.inl (Or.inr ∘ Or.inl))
        have hFexit3 : s3.getMem (BitVec.ofNat 64 T.F) = SG_CB_EXIT_PC := by
          have hsw : SafeWord (BitVec.ofNat 64 T.F) := Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
          exact (hsm_23.1 _ hsw (by
            rw [bv_ofNat_toNat_of_lt (by omega)]
            have hE0 : 0x200000 ≤ RETRY_END := by decide
            have hs1 : Tab.sa 1 = 0x110020 := rfl
            have hnums := g.nums; have hGF := g.F
            simp only [u1R, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)).trans hFexit2
        have hrec := try_fts_emu tbl g lim tight hM hF_hi heap shape f n' j' { h' with q := [] } s3
          p3 hE3 hU3 hA3 hH3' rfl hstg3 hu3 hFexit3 hval'.l hval'.r hn1' (by omega) (by omega) (by dsimp only; omega)
        have hj_eq : cWdHyb * (j' + 1) + cWdHyb * (j - j') = cWdHyb * (j + 1) := by
          rw [← Nat.mul_add]; congr 1; omega
        have hrec_le : ((⟨kp, kp, 0, 0⟩ : ExecCost).add c2_0).steps + tryS_fts T u tl tr h'.l h'.r f n' j' ≤
            tryS_fts T u tl tr h.l h.r (f + 1) n j - c1.steps := by
          unfold tryS_fts; simp only [ExecCost.add] at *; omega
        refine ⟨tryS_fts T u tl tr h'.l h'.r f n' j', hrec_le, ?_⟩
        refine hrec.conseq le_rfl ?_
        rintro v r c3 ⟨pv, r8v, r9v, r20v, hvm3, hcb3, hsm_3v, hcy3, hbl3, hres3⟩ _
        have hsm_all : SafeMemOut (writes T) s v := (hsm_s2.trans (safeMemOut_u1R_writes h4 hsm_23)).trans hsm_3v
        refine ⟨pv, r8v, r9v, r20v, hsm_all.2.1, hsm_all.2.2, hsm_all,
          by unfold tryC_fts at hcy3 ⊢; simp only [ExecCost.add, hbl2, Nat.mul_add, Nat.zero_add, Nat.add_zero] at *; omega,
          by simp only [ExecCost.add, hbl2] at *; omega, hres3⟩

/-- Concrete native+hybrid `ms_search` step and own-cycle budgets for FTS Tree F (`u ∈ {4, 5, 6}`). -/
def fStepH : Nat := 114_000_000
def fOwnH : Nat := 135_000_000

def ftsStepBudget (u : Nat) : Nat :=
  match ftsShape u with
  | .join _ n tl tr =>
    let T := msT u 0 0 0 0#64 {}
    42 + 184344 +
    (trStepFts (u + 1) tl + trStepFts (u + 1) tr +
     430 * (tl.cap + tr.cap + 1) + 38 * n + cWdHyb * (SKIP_K + 1) +
     38 * tl.cap + 8 + max (exOverhead tl) (exOverhead tr) +
     max (21 * 21 + ftsK_hit T) (21 * 17)) + 18
  | .tip _ => 0

def ftsCycBudget (u : Nat) : Nat :=
  match ftsShape u with
  | .join _ n tl tr =>
    let T := msT u 0 0 0 0#64 {}
    42 + 184344 +
    (trCycFts (u + 1) tl + trCycFts (u + 1) tr +
     415 * (tl.cap + tr.cap + 1) + 55 * n + cWdHyb * (SKIP_K + 1) +
     8 + max (exOverhead tl) (exOverhead tr) +
     max (900 + ftsC_hit T) (400 + 20 * 17 + 17))
  | .tip _ => 0

private theorem fts_room_emu (u : Nat) (hu : 4 ≤ u) (hu' : u ≤ 6) :
    ftsStepBudget u ≤ fStepH + fCost u ∧ ftsCycBudget u ≤ fOwnH := by
  interval_cases u <;> decide +kernel

private theorem ftsTwHostC_msT_indep (u F tb hp : Nat) (x2 : Word) (inp : Inputs) :
    ∀ n i, ftsTwHostC (msT u F tb hp x2 inp) n i = ftsTwHostC (msT u 0 0 0 0#64 {}) n i
  | 0, _ => rfl
  | n + 1, i => by
    rw [ftsTwHostC, ftsTwHostC, ftsTwHostC_msT_indep u F tb hp x2 inp n (i + 1)]
    rfl

private theorem blocks_init : ∀ (k : Nat) (t : Tr), blocks k (PSt.init t) = 0
  | _, .tip _ => by simp [PSt.init, blocks]
  | k, .join _ _ l r => by simp [PSt.init, blocks, blocks_init (k - 1) l, blocks_init (k - 1) r]

/-- **Top-level native+hybrid `ms_search_u` spec for FTS Tree F (`u ∈ {4, 5, 6}`)** (`FtsSignP.MsUFSpecTopAt fOwnH fStepH`). -/
theorem top_ms_search_f : FtsSignP.MsUFSpecTopAt fOwnH fStepH := by
  intro g pos tr lf cr u tops ds mu tab heap hpc hu hu' hpos htr hlf hcr ub0 up
    htab htab8 hsp_tab htab_hi hheap hdigits hpairs hsp_safe ha0 ha1 ha2
  have hu7 : u < 7 := by omega
  have hM24 : MEMORY_BYTES = 2 ^ 24 := rfl
  have hB : UB = 0x4900 := rfl
  have hsp_ms : StackMS g 192 := ⟨hsp_safe.1.1.1, by have := hsp_safe.1.1.2.1; omega, hsp_safe.1.1.2.2⟩
  have hsp_lt : (g.getReg .x2).toNat ≤ MEMORY_BYTES := hsp_ms.2.2
  have hF_hi : VM_HI + 48 ≤ (g.getReg .x2).toNat - 144 := by have := hsp_safe.2; omega
  have hF_hi0 : VM_HI ≤ (g.getReg .x2).toNat - 144 := by omega
  let T := fTab g u pos tab heap
  let U : Up := ⟨0, tr, lf, cr, mu.toNat⟩
  have hF_eq : T.F = (g.getReg .x2).toNat - 144 := rfl
  have htb_eq : T.tb = tab.toNat := rfl
  have hhp_eq : T.hp = 0xb0000 := by change heap.toNat = _; rw [hheap]; rfl
  have htip_eq : T.tip0 = tip0 u := rfl
  obtain ⟨ok, P, tbl⟩ := Guard.pre tab heap hu hu7 hpos htab htab8 hsp_tab htab_hi hheap hsp_ms ha0 ha1 ha2
  have upok : UpOK U := by
    have := (TopE.ht_rows 0 (by decide)).2.1
    have := (numU (l := 0) (by decide)).2.2.2.2.2.1
    exact ⟨⟨Nat.zero_le _, show 0 < 4 by decide⟩, show lf < 4096 by omega, show cr < 2 ^ 64 by omega, up.al, up.hi⟩
  have fix_g : UFix U g := by
    have me : W mu.toNat = mu := by simp [W]
    refine ⟨ub0.hdr, ub0.tree, ub0.z0, ub0.z1, ub0.carry, ub0.row.trans me.symm, ?_, up.dp⟩
    change MetaAt g (W mu.toNat) 0; rw [me]; exact up.row
  have gu : GU T U := by
    unfold StackMS at hsp_ms
    refine ⟨ok, ⟨P.w0.2.1, P.w0.2.2⟩, upok, ?_, ?_, P.hi, ?_⟩
    · change MS_TAB_END + 48 ≤ (g.getReg .x2).toNat - 144; omega
    · change (g.getReg .x2).toNat - 144 + 144 ≤ mu.toNat; have := up.lo; omega
    · change 0x5000 ≤ heap.toNat; rw [hheap]; decide
  have stg_g : Staging T tops ds g := by
    refine ⟨hdigits, fun i hi => ⟨(hpairs i hi).1, ?_⟩⟩
    rw [show qBase i + 32 = 0xc0020 + 64 * i by unfold qBase; omega]
    exact (hpairs i hi).2
  have retry : T.tip0 ≠ 412 := by have hsm := tbl.small.2.1; change T.tip0 ≤ 256 at hsm; omega
  have tight : Tight T := retry_tight (by omega : u ≠ 3) (msT_layout hu7)
  have hM_vm : TabM M_vm T := tabM_vm (Or.inr (by omega)) (Or.inr (by have := gu.tb; omega))
  obtain ⟨β, tl, tr', shape⟩ := Guard.root hu hu7
  have hroom := fts_room_emu u hu hu'
  have htw_eq : ftsTwHostC T (2 * T.tip0 - 2) 2 = ftsTwHostC (msT u 0 0 0 0#64 {}) (2 * tip0 u - 2) 2 :=
    ftsTwHostC_msT_indep u _ _ _ _ _ _ _
  have htip0 : (msT u 0 0 0 0#64 {}).tip0 = tip0 u := rfl
  have hkh_eq : ftsK_hit T = ftsK_hit (msT u 0 0 0 0#64 {}) := by
    dsimp only [ftsK_hit]; rw [htw_eq, htip_eq, htip0]
  have hch_eq : ftsC_hit T = ftsC_hit (msT u 0 0 0 0#64 {}) := by
    dsimp only [ftsC_hit]; rw [htw_eq, htip_eq, htip0]
  have hbud_s : 42 + (184344 + tryS_fts T u tl tr' (PSt.init tl) (PSt.init tr') (tl.cap + tr'.cap + 1) (mTop 4) SKIP_K) + 18 ≤ fStepH + fCost u := by
    have h1 := hroom.1
    dsimp only [ftsStepBudget] at h1; rw [shape] at h1
    dsimp only at h1
    dsimp only [tryS_fts]
    rw [hkh_eq, stStepFts, stWt_init, stStepFts, stWt_init]
    omega
  have hbud_c : 42 + 184344 + tryC_fts T u tl tr' (PSt.init tl) (PSt.init tr') (tl.cap + tr'.cap + 1) (mTop 4) SKIP_K ≤ fOwnH := by
    have h2 := hroom.2
    dsimp only [ftsCycBudget] at h2; rw [shape] at h2
    dsimp only at h2
    dsimp only [tryC_fts]
    rw [hch_eq, stCycFts, stWt_init, stCycFts, stWt_init]
    omega
  rw [shape]
  refine (TopRun.of_nat_sim_raw (idx := 222) (npc := NAT_PC_ms_search_u)
      (m := 184344 + tryS_fts T u tl tr' (PSt.init tl) (PSt.init tr') (tl.cap + tr'.cap + 1) (mTop 4) SKIP_K)
      (by rw [hpc]; decide) (by decide) (by decide) (by decide) ?_).conseq hbud_s (fun _ _ _ h _ => h)
  intro h0 h_nat hm0 hnpc hx1 hs0 hs1 hs2 hs4 hregs hmem
  have hnat_safe : ∀ a : Word, SafeWord a → h_nat.getMem a = g.getMem a := fun a hsa =>
    (hmem a).trans (hm0.memH a hsa)
  have hnat_uops : UopsAt h_nat := fun idx u hi hu => (hmem _).trans (hm0.uopsH idx u hi hu)
  have hnat_cb0 : h_nat.getMem SG_CB_REGS = 0#64 := (hmem _).trans hm0.cbZeroH
  have hnat_sp : h_nat.getReg .x2 = BitVec.ofNat 64 (T.F + 144) := (hregs .x2 (by decide)).trans P.sp
  have hnat_a0 : h_nat.getReg .x10 = BitVec.ofNat 64 T.tb := (hregs .x10 (by decide)).trans P.a0
  have hnat_a1 : h_nat.getReg .x11 = BitVec.ofNat 64 T.hp := (hregs .x11 (by decide)).trans P.a1
  have hnat_a2 : h_nat.getReg .x12 = T.x2 := (hregs .x12 (by decide)).trans P.a2
  have hnat_tab : ∀ d < 2 + T.extra, ∀ k < 8, h_nat.getMem (BitVec.ofNat 64 (T.tb + 64 * d + 8 * k)) = T.w d k := fun d hd k hk => by
    have htb0 : T.tb + 64 * (2 + T.extra) ≤ MEMORY_BYTES := ok.tb.2
    have hFtb : T.F + 144 ≤ T.tb := gu.tb
    have hsw : SafeWord (BitVec.ofNat 64 (T.tb + 64 * d + 8 * k)) :=
      Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    exact (hnat_safe _ hsw).trans (P.tab d hd k hk)
  have hnat_inp : Staged T h_nat := P.inp.frame ok fun a lo hi =>
    hnat_safe _ (Or.inl (by have := ok.stageSep; unfold VM_LO; rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
  -- 1. Run `nat_pro_emu` (184344 steps -> `nuP 42`)
  obtain ⟨h_pro, st_pro, p_pro, E_pro, A_pro, U_pro, Fexit_pro, tb_pro, z1_pro, z2_pro, ms_pro, mns_pro⟩ :=
    nat_pro_emu ok hF_hi0 gu.tb tbl.flag hnpc hnat_uops hnat_cb0 hs1 hs4
      hnat_sp hnat_a0 hnat_a1 hnat_a2 P.w0 hnat_tab hnat_inp
  -- 2. Construct `HalfF`, `Staging`, `UAt` at `h_pro`
  have hfits := tbl.sits
  rw [shape] at hfits
  have L_pro : LazyAt T h_pro (.join β (mTop 4) tl tr') 1 0 (lowTree (PSt.init (.join β (mTop 4) tl tr'))) := by
    rw [low_init]
    exact initTree ok P.cleared z1_pro (by change Zr h_pro 0x5b8000 (clearHi T); rw [clearHi, if_neg retry]; exact z2_pro) hfits le_rfl
  have H_pro : HalfF T β (mTop 4) tl tr' 1 (u + 2) 0 [] ⟨PSt.init tl, PSt.init tr', 0, []⟩ h_pro :=
    ⟨⟨L_pro, initExtras h_pro (.join β (mTop 4) tl tr') 1 (u + 2)⟩, by simp [Z.init_es], by simp [Z.init_es], even_init tl, even_init tr'⟩
  have hpro_keep : ∀ n, (UB ≤ n ∧ n < UB + 168 ∨ 0x10000 ≤ n ∧ n < 0x110000 ∨ T.F + 144 ≤ n ∧ n < 2 ^ 24) →
      gm h_pro n = gm g n := fun n hn => by
    have hF' : T.F % 8 = 0 ∧ 14495744 ≤ T.F ∧ T.F + 144 ≤ MEMORY_BYTES := ok.F
    have hF_lo : VM_HI ≤ T.F := by rw [hF_eq]; exact hF_hi0
    have hsw : SafeWord (BitVec.ofNat 64 n) := by
      unfold VM_HI at hF_lo; unfold SafeWord VM_LO VM_HI; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    rw [gm, ms_pro _ hsw (by
      rw [bv_ofNat_toNat_of_lt (by omega)]
      change ∀ rng ∈ [(T.F, T.F + 112), (0x110000, 0x130000), (0x5b8000, 0x610000)], n < rng.1 ∨ rng.2 ≤ n
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)]
    exact hnat_safe _ hsw
  have hu_pro : UAt T U (mTop 4) SKIP_K h_pro :=
    ⟨fixK gu (fun n hn => hpro_keep n (by omega)) fix_g,
     (hpro_keep _ (by omega)).trans ub0.offers,
     (hpro_keep _ (by omega)).trans ub0.refused,
     (hpro_keep _ (by omega)).trans ub0.state, tb_pro⟩
  have hstg_pro : Staging T tops ds h_pro := stg_g.frame tbl.small.2.1 fun n hn => hpro_keep n (by omega)
  have hgood : Valid (u + 2) (ftsShape u) (PSt.init (ftsShape u)) := init_shape (2 ^ u) 0 0 u
  rw [shape] at hgood
  -- 3. Run `try_fts_emu` from `h_pro` to `SG_PC_NAT_RET`
  have htry := try_fts_emu tbl gu (msT_lim hu7) tight hM_vm hF_hi hhp_eq shape
    (tl.cap + tr'.cap + 1) (mTop 4) SKIP_K ⟨PSt.init tl, PSt.init tr', 0, []⟩ h_pro
    p_pro E_pro U_pro A_pro H_pro rfl hstg_pro hu_pro Fexit_pro
    hgood.2.2.1 hgood.2.2.2 (by decide) (by decide) (by decide) (by dsimp only; omega)
  rw [fullUP]
  have hfull := SimRun.steps_then st_pro htry
  refine hfull.conseq le_rfl ?_
  rintro h_ret y c ⟨c0, ⟨p_ret, r8_ret, r9_ret, r20_ret, hvm_ret, hcb_ret, hsm_ret, hcy_ret, hbl_ret, hres_ret⟩, _, rfl⟩ _
  refine ⟨natPostGuest g h_ret, p_ret, r8_ret, r9_ret, r20_ret, ?_, ?_, ?_, ?_, ?_, hcb_ret, ?_⟩
  · intro idx u hi hu
    have hlt : (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx)).toNat < 0xfd9000 := by
      simp only [SG_VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hns : ¬SafeWord (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx)) := by
      unfold SafeWord VM_LO VM_HI; simp only [SG_VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hvm_ret _ hns (Or.inl hlt), mns_pro _ hns (Or.inl hlt)]
    exact hnat_uops idx u hi hu
  · intro reg hreg
    have hlt : (SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot reg)).toNat < 0xfd9000 := by
      have hsl : sgSlot reg < 32 := by cases reg <;> decide
      simp only [SG_VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hns : ¬SafeWord (SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot reg)) := by
      have hsl : sgSlot reg < 32 := by cases reg <;> decide
      unfold SafeWord VM_LO VM_HI; simp only [SG_VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hvm_ret _ hns (Or.inl hlt), mns_pro _ hns (Or.inl hlt), hmem, hm0.regsH reg, natPostGuest_getReg_keep hreg]
  · intro reg hreg; exact (natPostGuest_getReg_clob hreg).symm
  · rw [natPostGuest_pc, natPostGuest_getReg_keep (by decide)]
  · intro a hsa; exact (natPostGuest_getMem_safe hsa).symm
  · intro ke hke
    have hret_g : Ret g (natPostGuest g h_ret) callerClob
        (uMem ++ [(heap.toNat + 64, heap.toNat + 64 * tip0 u), (MS_STATE, RETRY_END), (0x640000, 0x740000), stk g 192]) := by
      refine ⟨natPostGuest_pc g h_ret, fun r hr => ?_, fun a ha => ?_⟩
      · have hne : r ∉ natExitClob := fun h => hr (by revert h; cases r <;> decide)
        exact natPostGuest_getReg_keep hne
      · by_cases hsa : SafeWord a
        · rw [natPostGuest_getMem_safe hsa]
          have hF' : T.F % 8 = 0 ∧ 14495744 ≤ T.F ∧ T.F + 144 ≤ MEMORY_BYTES := ok.F
          have hPsp : g.getReg .x2 = BitVec.ofNat 64 (T.F + 144) := P.sp
          have hsp_eq : (g.getReg .x2).toNat = T.F + 144 := by rw [hPsp, bv_ofNat_toNat_of_lt (by omega)]
          have hwr : ∀ rng ∈ writes T, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := fun rng hr => by
            have h1 := ha (0x1000, 0x1060) (by simp [uMem])
            have h2 := ha (0x1260, 0x1310) (by simp [uMem])
            have h3 := ha (ADDR_UB, ADDR_UB + 0xb8) (by simp [uMem])
            have h4 := ha (heap.toNat + 64, heap.toNat + 64 * tip0 u) (by simp [uMem])
            have h5 := ha (MS_STATE, RETRY_END) (by simp [uMem])
            have h6 := ha (0x640000, 0x740000) (by simp [uMem])
            have h7 := ha (stk g 192) (by simp [uMem])
            simp only [stk, hsp_eq, ADDR_UB, MS_STATE] at h1 h2 h3 h4 h5 h6 h7
            simp only [writes, RU, List.mem_cons, List.not_mem_nil, or_false] at hr
            have hhp0 : T.hp = heap.toNat := rfl
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only at *; simp only [hhp0, htip_eq] at *; omega)
          have hpro_out : ∀ rng ∈ [(T.F, T.F + 112), (0x110000, 0x130000), (0x5b8000, 0x610000)],
              a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := fun rng hr => by
            have h5 := ha (MS_STATE, RETRY_END) (by simp [uMem])
            have h7 := ha (stk g 192) (by simp [uMem])
            simp only [stk, hsp_eq, MS_STATE] at h5 h7
            have hre : RETRY_END = 0x610000 := rfl
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl <;> dsimp only at * <;> omega
          rw [hsm_ret.1 a hsa hwr, ms_pro a hsa hpro_out, hnat_safe a hsa]
        · exact natPostGuest_getMem_unsafe hsa
    have hcost : Cost ((ExecCost.mk ke ke 0 0).add (((⟨184344, 184344, 0, 0⟩ : ExecCost).add c0).add ⟨11, 11, 0, 0⟩)) fOwnH (fCost u) := by
      dsimp only [T, fTab] at hbud_c
      refine ⟨?_, ?_⟩
      · simp only [ExecCost.add, Nat.zero_add, Nat.add_zero] at *; omega
      · rw [fCost, shape, Tr.lazyHard, show u + 2 - 1 = u + 1 by omega]
        simp only [ExecCost.add, Nat.zero_add, Nat.add_zero, blocks_init] at hbl_ret ⊢
        omega
    refine ⟨hret_g, hcost, ?_⟩
    have hgx10 : (natPostGuest g h_ret).getReg .x10 = h_ret.getReg .x10 := natPostGuest_getReg_clob (by decide)
    have hgsafe : ∀ w : Word, SafeWord w → (natPostGuest g h_ret).getMem w = h_ret.getMem w :=
      fun w hw => natPostGuest_getMem_safe hw
    have heq_hp : W (msT u ((g.getReg Reg.x2).toNat - 144) tab.toNat heap.toNat (W pos) { }).hp = 0xb0000#64 := by
      unfold W; change BitVec.ofNat 64 heap.toNat = _; rw [hheap]; rfl
    rw [heq_hp] at hres_ret
    have hres_post := result_safe_lift_fts hu hu' hgsafe hgx10 hres_ret
    rw [hheap]
    rcases y with _ | ⟨p, ans⟩ <;> exact hres_post

end ShrincsGolfCandidate.S2769.Machine.Sr.UO

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.Top
open ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.Sr.UO

/-- End-to-end certified hybrid Sign bytecode VM proof (`emuSignImage`, `11,060 B`,
    `SIGN_HOST_CYC = 68,376,709,018 < 68,719,476,736 = CYCLE_LIMIT`). -/
theorem emu_sign_all {img : Program → Image} (hs : img .sign = emuSignImage) :
    ProgOkP layout69 img .sign :=
  emu_sign_all_of top_ms_search_3 top_ms_search_u top_ms_search_f
    (by decide +kernel) (by decide +kernel) hs

end ShrincsGolfCandidate.S2769.Machine
