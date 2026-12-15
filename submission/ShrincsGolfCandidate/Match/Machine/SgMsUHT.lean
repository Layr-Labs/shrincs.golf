-- PiHiker, modified 2026-12-15. Carry the queue head and parity through successful fills.
-- Based on @rayonx PR 942 and PiHiker PR 940, Layr-Labs/shrincs.golf (Apache-2.0).
import ShrincsGolfCandidate.Match.Machine.SgMsUCore
import ShrincsGolfCandidate.Match.Machine.SgColdSearch

/-!
# Native Hybrid `ms_search_u` — Shared Combinators & HT Trees 0..2 (`SgMsUHT.lean`)

Provides:
- Shared dynamic-step `SimRun` bind (`simRun_bind_dyn`), level-differentiated tree cost
  accounting (`trWt`, `stWt`, `exOverhead`), and safe-memory framing (`SameSafe`, `safeMemOut_to_env`)
- Direct-style native+hybrid simulation for HT Trees `0, 1, 2` (`next_ht_emu`, `fill_ht_emu`,
  `try_ht_emu`) using `SgMsUCore` native blocks, `SgColdSearch.ms_htip_ht_cb`,
  `ULoop.u1_offers_emu`, and `SgColdSearch.accExit_ht_hyb`
- `top_ms_search_u : SgTreeHyb.MsUTop msSU msKU`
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
open ShrincsGolfCandidate.S2769.Machine.Sr.UO.Guard (linkPair)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### 1. Generic `SimRun` combinators, tree weights & `SameSafe` framing -/

/-- Dynamic-step bind for `SimRun emuSignImage`: charges actual steps `c₁.steps` instead of static `m₁`. -/
theorem simRun_bind_dyn {s : MachineState} {α β : Type}
    {i₁ : OracleComp HashSpec α} {i₂ : α → OracleComp HashSpec β}
    {m₁ M : Nat} {P₁ : MachineState → α → ExecCost → Prop} {Q : MachineState → β → ExecCost → Prop}
    (h₁ : SimRun emuSignImage s i₁ m₁ P₁) (hm : m₁ ≤ M)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      ∃ m₂, c₁.steps + m₂ ≤ M ∧ SimRun emuSignImage t (i₂ a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) :
    SimRun emuSignImage s (i₁ >>= i₂) M Q := by
  intro fuel hfuel γ cont R hcont
  rw [bind_assoc]
  apply h₁ fuel (Nat.le_trans hm hfuel) (fun a => i₂ a >>= cont) R
  intro t a c₁ ⟨hp1, hOut1⟩ hst1
  obtain ⟨m₂, hsum, hr2⟩ := h₂ t a c₁ hp1 hst1
  apply hr2 (fuel - c₁.steps) (by omega) cont
    (fun e b tailBlks tailCalls =>
      R (e.charge c₁.cycles c₁.blocks) b (c₁.blocks + tailBlks) (c₁.calls + tailCalls))
  intro u b c₂ ⟨hq2, hOut2⟩ hst2
  have hc := hcont u b (c₁.add c₂) ⟨hq2, Out.bind hOut1 hOut2⟩ (by simp only [ExecCost.add]; omega)
  have hsub : fuel - c₁.steps - c₂.steps = fuel - (c₁.add c₂).steps := by
    simp only [ExecCost.add]; omega
  rw [hsub]
  refine ExecSim.conseq hc fun e x blks calls hR => ?_
  have hch : (e.charge c₂.cycles c₂.blocks).charge c₁.cycles c₁.blocks =
      e.charge (c₁.add c₂).cycles (c₁.add c₂).blocks := by
    simp [Execution.charge, ExecCost.add, Nat.add_left_comm, Nat.add_comm]
  rw [hch]
  simpa [ExecCost.add, Nat.add_assoc] using hR

theorem simRun_ret {s : MachineState} {α : Type} (a : α) :
    SimRun emuSignImage s (pure a) 0 (fun t b c => t = s ∧ b = a ∧ c = ⟨0, 0, 0, 0⟩) :=
  SimRun.of_steps_val a (Steps.refl s)

/-- Exhaustion overhead along a descent path to a capped node (`20 * (height + 1)`). -/
def exOverhead : Tr → Nat
  | .tip _ => 20
  | .join _ _ tl tr => 20 + max (exOverhead tl) (exOverhead tr)

/-- Weighted entry capacity of a subtree `t` at height `k` (reused by `SgMsUFts`). -/
def trWt (w : Nat → Nat) : Nat → Tr → Nat
  | k, .tip r => r * w k
  | k, .join _ n tl tr => n * w k + trWt w (k - 1) tl + trWt w (k - 1) tr

/-- Weighted count of already-produced entries in `st` at height `k` (reused by `SgMsUFts`). -/
def stWt (w : Nat → Nat) : Nat → PSt → Nat
  | k, .tip es => es.length * w k
  | k, .join es l r _ _ => es.length * w k + stWt w (k - 1) l + stWt w (k - 1) r

theorem stWt_le (w : Nat → Nat) : ∀ {t : Tr} {st : PSt} (k : Nat), Even t st → stWt w k st ≤ trWt w k t
  | .tip _, .tip _, k, h => Nat.mul_le_mul_right _ h
  | .join _ _ _ _, .join .., k, h => by
    obtain ⟨hle, _, _, hl, hr⟩ := h
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hle) (stWt_le w (k - 1) hl)) (stWt_le w (k - 1) hr)
  | .tip _, .join .., _, h => h.elim
  | .join .., .tip _, _, h => h.elim

theorem stWt_init (w : Nat → Nat) : ∀ (k : Nat) (t : Tr), stWt w k (PSt.init t) = 0
  | _, .tip _ => by simp [PSt.init, stWt]
  | k, .join _ _ l r => by simp [PSt.init, stWt, stWt_init w (k - 1) l, stWt_init w (k - 1) r]

theorem stWt_push (w : Nat → Nat) (k : Nat) (e : PEnt) : ∀ st : PSt, stWt w k (push e st) = stWt w k st + w k
  | .tip es => by simp [push, stWt, Nat.add_mul]
  | .join es l r s q => by simp [push, stWt, Nat.add_mul]; omega

theorem stWt_one_eq_have : ∀ (k : Nat) (st : PSt), stWt (fun _ => 1) k st = have' st
  | _, .tip es => by simp [stWt, have']
  | k, .join es l r _ _ => by simp [stWt, have', stWt_one_eq_have (k - 1) l, stWt_one_eq_have (k - 1) r]

theorem trWt_one_eq_most : ∀ (k : Nat) (t : Tr), trWt (fun _ => 1) k t = most t
  | _, .tip r => by simp [trWt, most]
  | k, .join _ n l r => by simp [trWt, most, trWt_one_eq_most (k - 1) l, trWt_one_eq_most (k - 1) r]

theorem trWt_eq_lazyAt (w : Nat → Nat) : ∀ (k : Nat) (t : Tr), trWt w k t = t.lazyAt w k
  | _, .tip _ => rfl
  | k, .join _ _ l r => by simp [trWt, Tr.lazyAt, trWt_eq_lazyAt w (k - 1) l, trWt_eq_lazyAt w (k - 1) r]

/-- Safe-memory analogue of `Same`: agrees on all safe addresses outside `Scr T` and `P`. -/
def SameSafe (T : Tab) (P : Nat → Prop) (s t : MachineState) : Prop :=
  ∀ a < MEMORY_BYTES, (a < VM_LO ∨ VM_HI ≤ a) → ¬Scr T a → ¬P a →
    t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)

theorem SameSafe.refl {T : Tab} {P : Nat → Prop} (s : MachineState) : SameSafe T P s s :=
  fun _ _ _ _ _ => rfl

theorem SameSafe.trans {T : Tab} {P : Nat → Prop} {s u t : MachineState}
    (h1 : SameSafe T P s u) (h2 : SameSafe T P u t) : SameSafe T P s t :=
  fun a ha hsf hscr hnp => (h2 a ha hsf hscr hnp).trans (h1 a ha hsf hscr hnp)

theorem SameSafe.mono {T : Tab} {P Q : Nat → Prop} {s t : MachineState}
    (h : SameSafe T P s t) (hPQ : ∀ a, P a → Q a) : SameSafe T Q s t :=
  fun a ha hsf hscr hnq => h a ha hsf hscr fun hp => hnq (hPQ a hp)

theorem SameSafe.of_eq {T : Tab} {P : Nat → Prop} {s t : MachineState}
    (h : ∀ a, t.getMem a = s.getMem a) : SameSafe T P s t :=
  fun _ _ _ _ _ => h _

theorem SameSafe.of_safe_eq {T : Tab} {P : Nat → Prop} {s t : MachineState}
    (h : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w) : SameSafe T P s t :=
  fun a ha hsf _ _ => h (BitVec.ofNat 64 a) (by
    have hM : MEMORY_BYTES = 2 ^ 24 := rfl
    unfold SafeWord; rw [bv_ofNat_toNat_of_lt (by omega)]; exact hsf)

theorem SameSafe.of_safe_memOut {T : Tab} {P : Nat → Prop} {rs : List (Nat × Nat)} {s g t : MachineState}
    (hsg : MemEqOutside rs s g) (hgt : ∀ w : Word, SafeWord w → t.getMem w = g.getMem w)
    (hrs : ∀ a < MEMORY_BYTES, (a < VM_LO ∨ VM_HI ≤ a) → ¬Scr T a → ¬P a →
      ∀ r ∈ rs, a < r.1 ∨ r.2 ≤ a) :
    SameSafe T P s t := fun a ha hsf hscr hnp => by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hlt : a < 2 ^ 64 := by omega
  have hsw : SafeWord (BitVec.ofNat 64 a) := by unfold SafeWord; rw [bv_ofNat_toNat_of_lt hlt]; exact hsf
  rw [hgt _ hsw]
  exact hsg _ fun r hr => by rw [bv_ofNat_toNat_of_lt hlt]; exact hrs a ha hsf hscr hnp r hr

theorem SameSafe.own {T : Tab} {P : Nat → Prop} {s t : MachineState} (h : SameSafe T P s t)
    (hT : TabOK T) {j a : Nat} (hj : j < 2 * T.tip0) (ho : Own T j a) (hnp : ¬P a)
    (htight : a < RETRY_END) :
    t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
  have h1 := own_scrZ hT hj ho
  have hre : RETRY_END ≤ VM_LO := by decide
  exact h a h1.2 (Or.inl (by omega)) h1.1 hnp

theorem safeMemOut_mono {rs₁ rs₂ : List (Nat × Nat)} {s t : MachineState}
    (h : SafeMemOut rs₁ s t) (hsub : ∀ r₁ ∈ rs₁, ∃ r₂ ∈ rs₂, r₂.1 ≤ r₁.1 ∧ r₁.2 ≤ r₂.2) :
    SafeMemOut rs₂ s t :=
  ⟨fun w hw ho => h.1 w hw fun r₁ hr₁ => by
      obtain ⟨r₂, hr₂, h1, h2⟩ := hsub r₁ hr₁
      have := ho r₂ hr₂; omega,
   h.2.1, h.2.2⟩

theorem safeMemOut_of_eq {rs : List (Nat × Nat)} {s t : MachineState}
    (hm : ∀ a, t.getMem a = s.getMem a) (hcb : s.getMem SG_CB_REGS = 0#64) :
    SafeMemOut rs s t :=
  ⟨fun w _ _ => hm w, fun w _ _ => hm w, (hm _).trans hcb⟩

theorem safeMemOut_to_env {T : Tab} {rs : List (Nat × Nat)} {s t : MachineState}
    (hT : TabOK T) (hF_hi : VM_HI ≤ T.F) (hF_tb : T.F + 144 ≤ T.tb) (hE : Env T s)
    (hreg : ∀ r ∈ [Reg.x2, .x18, .x19, .x20, .x21, .x22, .x23], t.getReg r = s.getReg r)
    (hmem : SafeMemOut rs s t)
    (htb : ∀ r ∈ rs, r.2 ≤ T.tb ∨ T.tb + 64 * (2 + T.extra) ≤ r.1)
    (hstage : ∀ r ∈ rs, r.2 ≤ 0x70000 ∨ 0x88000 ≤ r.1) :
    Env T t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hF := hT.F; have htb0 := hT.tb; have htip := hT.tip0
  have hVL : (0x110000 : Nat) ≤ VM_LO := by decide
  refine ⟨(hreg _ (by decide)).trans hE.sp, (hreg _ (by decide)).trans hE.s2,
    (hreg _ (by decide)).trans hE.s3, (hreg _ (by decide)).trans hE.s4,
    (hreg _ (by decide)).trans hE.s5, (hreg _ (by decide)).trans hE.s6,
    (hreg _ (by decide)).trans hE.s7, fun d hd k hk => ?_, ?_⟩
  · have ha : T.tb + 64 * d + 8 * k < 2 ^ 64 := by omega
    have hsw : SafeWord (BitVec.ofNat 64 (T.tb + 64 * d + 8 * k)) :=
      Or.inr (by rw [bv_ofNat_toNat_of_lt ha]; omega)
    exact (hmem.1 _ hsw fun r hr => by
      rw [bv_ofNat_toNat_of_lt ha]; rcases htb r hr with h1 | h2 <;> omega).trans (hE.tab d hd k hk)
  · apply hE.inp.frame hT
    intro a lo up
    have hsw : SafeWord (BitVec.ofNat 64 a) := Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    exact hmem.1 _ hsw fun r hr => by
      rw [bv_ofNat_toNat_of_lt (by omega)]
      rcases hstage r hr with h1 | h2 <;> omega

theorem safeMemOut_retry_env {T : Tab} {s t : MachineState}
    (hT : TabOK T) (hF_hi : VM_HI ≤ T.F) (hF_tb : T.F + 144 ≤ T.tb) (hE : Env T s)
    (hreg : ∀ r ∈ [Reg.x2, .x18, .x19, .x20, .x21, .x22, .x23], t.getReg r = s.getReg r)
    (hmem : SafeMemOut (RetryWr T) s t) : Env T t := by
  have hF := hT.F; have hre : RETRY_END ≤ VM_LO := by decide
  have hV : VM_LO < VM_HI := by decide
  refine safeMemOut_to_env hT hF_hi hF_tb hE hreg hmem ?_ ?_
  · intro r hr
    simp only [RetryWr, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> dsimp only <;> omega
  · intro r hr
    simp only [RetryWr, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> dsimp only <;> omega

theorem safeMemOut_retry_ru {T : Tab} {s t : MachineState} (h : SafeMemOut (RetryWr T) s t) :
    SafeMemOut (RU T) s t :=
  safeMemOut_mono h fun r hr => by
    simp only [RetryWr, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨(0x1000, 0x1060), by simp [RU], le_rfl, le_rfl⟩
    · exact ⟨(0x110000, RETRY_END), by simp [RU], le_rfl, le_rfl⟩
    · exact ⟨(T.F + 112, T.F + 144), by simp [RU], le_rfl, le_rfl⟩

theorem safeMemOut_u1R_ru {T : Tab} (h4 : 4 ≤ T.tip0) {s t : MachineState} (h : SafeMemOut (u1R T) s t) :
    SafeMemOut (RU T) s t :=
  safeMemOut_mono h fun r hr => by
    have hE : 0x200000 ≤ RETRY_END := by decide
    have hs : Tab.sa 1 = 0x110020 := rfl
    simp only [u1R, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(UB, UB + 0xb8), by simp [RU], by omega, by omega⟩
    · exact ⟨(UB, UB + 0xb8), by simp [RU], by omega, by omega⟩
    · exact ⟨(UB, UB + 0xb8), by simp [RU], by omega, by omega⟩
    · exact ⟨(0x1260, 0x1310), by simp [RU], le_rfl, le_rfl⟩
    · exact ⟨(0x110000, RETRY_END), by simp [RU], by omega, by omega⟩
    · exact ⟨(T.hp + 64, T.hp + 64 * T.tip0), by simp [RU], by omega, by omega⟩
    · exact ⟨(T.hp + 64, T.hp + 64 * T.tip0), by simp [RU], by omega, by omega⟩
    · exact ⟨(T.F - 48, T.F), by simp [RU], le_rfl, le_rfl⟩
    · exact ⟨(T.F + 112, T.F + 144), by simp [RU], by omega, le_rfl⟩

theorem safeMemOut_retry_keep {T : Tab} (hT : TabOK T) (hF_hi : VM_HI ≤ T.F) {s t : MachineState}
    (h : SafeMemOut (RetryWr T) s t) (n : Nat)
    (hn : 0x1060 ≤ n ∧ n < 0x110000 ∨ T.F ≤ n ∧ n < T.F + 112 ∨ T.F + 144 ≤ n ∧ n < MEMORY_BYTES) :
    gm t n = gm s n := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hF := hT.F
  have hVL : (0x110000 : Nat) ≤ VM_LO := by decide
  have hre : RETRY_END ≤ VM_LO := by decide
  have hV : VM_LO < VM_HI := by decide
  have hsw : SafeWord (BitVec.ofNat 64 n) := by
    unfold SafeWord; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  exact h.1 _ hsw fun r hr => by
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [RetryWr, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> dsimp only <;> omega

theorem safeMemOut_retry_fix {T : Tab} {U : Up} (g : GU T U) (hF_hi : VM_HI ≤ T.F) {s t : MachineState}
    (h : SafeMemOut (RetryWr T) s t) (fx : UFix U s) : UFix U t :=
  fixK g (fun n hn => safeMemOut_retry_keep g.ok hF_hi h n (by
    have hB : UB = 0x4900 := rfl
    have hM : MEMORY_BYTES = 2 ^ 24 := rfl
    omega)) fx

theorem env_of_eq' {T : Tab} (hT : TabOK T) {s t : MachineState} (hE : Env T s)
    (hreg : ∀ r ∈ [Reg.x2, .x18, .x19, .x20, .x21, .x22, .x23], t.getReg r = s.getReg r)
    (hmem : ∀ a, t.getMem a = s.getMem a) : Env T t :=
  ⟨(hreg _ (by decide)).trans hE.sp, (hreg _ (by decide)).trans hE.s2,
   (hreg _ (by decide)).trans hE.s3, (hreg _ (by decide)).trans hE.s4,
   (hreg _ (by decide)).trans hE.s5, (hreg _ (by decide)).trans hE.s6,
   (hreg _ (by decide)).trans hE.s7, fun d hd k hk => (hmem _).trans (hE.tab d hd k hk),
   hE.inp.frame hT fun _ _ _ => hmem _⟩

theorem u1HostInv_of_eq {s t : MachineState} (h : U1HostInv s) (hm : ∀ a, t.getMem a = s.getMem a) :
    U1HostInv t :=
  h.keep (fun a _ _ => hm a) ((hm _).trans h.cb0)

theorem safeMemOut_of_memEq_retry {T : Tab} (hT : TabOK T) (hF_hi : VM_HI ≤ T.F)
    {rs : List (Nat × Nat)} {s t : MachineState}
    (hm : MemEqOutside rs s t)
    (hsub : ∀ r ∈ rs, ∃ r₂ ∈ RetryWr T, r₂.1 ≤ r.1 ∧ r.2 ≤ r₂.2)
    (hcb : s.getMem SG_CB_REGS = 0#64) :
    SafeMemOut (RetryWr T) s t := by
  have hre : RETRY_END ≤ VM_LO := by decide
  have hV : (0x1060 : Nat) ≤ VM_LO := by decide
  have hrs_safe : ∀ r ∈ rs, r.2 ≤ VM_LO ∨ VM_HI ≤ r.1 := fun r hr => by
    obtain ⟨r₂, hr₂, h1, h2⟩ := hsub r hr
    simp only [RetryWr, List.mem_cons, List.not_mem_nil, or_false] at hr₂
    rcases hr₂ with rfl | rfl | rfl <;> dsimp only at h1 h2 <;> omega
  exact safeMemOut_mono (SafeMemOut.of_memEq hm hrs_safe hcb) hsub

theorem vtAt_safe_lift_sits {T : Tab} (hT : TabOK T) {s t : MachineState}
    (hm : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w) :
    ∀ {tr : Tr} {x : VT} {i : Nat}, TopE.Sits T tr i → Fit tr x →
      VTAt s (BitVec.ofNat 64 T.hp) x i → VTAt t (BitVec.ofNat 64 T.hp) x i
  | .tip _, .low _ _ _, i, hs, _, hv => by
    have hhp := hT.hp; have hVL : (0x110000 : Nat) ≤ VM_LO := by decide
    have hi : i < 2 * T.tip0 := hs.2.1
    have hsf : ∀ o ≤ 24, SafeWord (BitVec.ofNat 64 T.hp + BitVec.ofNat 64 (32 * i + o)) := fun o ho =>
      Or.inl (by rw [ad8, bv_ofNat_toNat_of_lt (by omega)]; omega)
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [← BitVec.add_zero (BitVec.ofNat 64 T.hp + BitVec.ofNat 64 (32 * i)),
          show BitVec.ofNat 64 T.hp + BitVec.ofNat 64 (32 * i) + 0#64 = BitVec.ofNat 64 T.hp + BitVec.ofNat 64 (32 * i + 0) by simp]
      exact (hm _ (hsf 0 (by decide))).trans (by simpa using hv.1.1)
    · rw [BitVec.add_assoc, ad8]; exact (hm _ (hsf 8 (by decide))).trans (by simpa [BitVec.add_assoc, ad8, Nat.add_assoc] using hv.1.2.1)
    · rw [BitVec.add_assoc, ad8]; exact (hm _ (hsf 16 (by decide))).trans (by simpa [BitVec.add_assoc, ad8, Nat.add_assoc] using hv.1.2.2)
    · exact (hm _ (hsf 24 le_rfl)).trans hv.2
  | .join _ _ tl tr, .up _ xl xr _, i, hs, hf, hv => by
    have hhp := hT.hp; have hVL : (0x110000 : Nat) ≤ VM_LO := by decide
    have hi : i < T.tip0 := hs.2.1
    have hsf : ∀ o ≤ 16, SafeWord (BitVec.ofNat 64 T.hp + BitVec.ofNat 64 (32 * i + o)) := fun o ho =>
      Or.inl (by rw [ad8, bv_ofNat_toNat_of_lt (by omega)]; omega)
    refine ⟨⟨?_, ?_, ?_⟩, vtAt_safe_lift_sits hT hm hs.2.2.2.2.2.1 hf.2.1 hv.2.1,
      vtAt_safe_lift_sits hT hm hs.2.2.2.2.2.2 hf.2.2 hv.2.2⟩
    · rw [show BitVec.ofNat 64 T.hp + BitVec.ofNat 64 (32 * i) = BitVec.ofNat 64 T.hp + BitVec.ofNat 64 (32 * i + 0) by simp]
      exact (hm _ (hsf 0 (by decide))).trans (by simpa using hv.1.1)
    · rw [BitVec.add_assoc, ad8]; exact (hm _ (hsf 8 (by decide))).trans (by simpa [BitVec.add_assoc, ad8, Nat.add_assoc] using hv.1.2.1)
    · rw [BitVec.add_assoc, ad8]; exact (hm _ (hsf 16 le_rfl)).trans (by simpa [BitVec.add_assoc, ad8, Nat.add_assoc] using hv.1.2.2)
  | .tip _, .up .., _, _, hf, _ => hf.elim
  | .join .., .low .., _, _, hf, _ => hf.elim

theorem wdigs_safe_lift {s t : MachineState} {ds : List Nat} {y : Nat} (hy : y < 4)
    (hm : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w) (hw : WDigs s ds (htL y)) :
    WDigs t ds (htL y) := fun i hi => by
  have hL : ∀ y < 4, htL y ≤ 22 := by decide
  have := hL y hy
  have hsf : SafeWord (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i)) := Or.inl (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    simp only [ADDR_WOTS_DIGS, VM_LO, BitVec.toNat_ofNat]
    omega)
  exact (hm _ hsf).trans (hw i hi)

/-! ### 2. HT Trees 0..2 Weights & Native+Hybrid Search (`next_ht_emu`, `fill_ht_emu`, `try_ht_emu`) -/

/-- HT tree step weight (`1740` per tip entry, `180` per join entry). -/
def trStepHT : Tr → Nat
  | .tip r => r * 1740
  | .join _ n tl tr => n * 180 + trStepHT tl + trStepHT tr

/-- HT state step weight. -/
def stStepHT : PSt → Nat
  | .tip es => es.length * 1740
  | .join es l r _ _ => es.length * 180 + stStepHT l + stStepHT r

/-- HT tree own-cycle weight (`1585` per tip entry, `198` per join entry). -/
def trCycHT : Tr → Nat
  | .tip r => r * 1585
  | .join _ n tl tr => n * 198 + trCycHT tl + trCycHT tr

/-- HT state own-cycle weight. -/
def stCycHT : PSt → Nat
  | .tip es => es.length * 1585
  | .join es l r _ _ => es.length * 198 + stCycHT l + stCycHT r

theorem stStepHT_le : ∀ {t : Tr} {st : PSt}, Even t st → stStepHT st ≤ trStepHT t
  | .tip _, .tip _, h => Nat.mul_le_mul_right _ h
  | .join .., .join .., h => Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ h.1) (stStepHT_le h.2.2.2.1)) (stStepHT_le h.2.2.2.2)
  | .tip _, .join .., h => h.elim
  | .join .., .tip _, h => h.elim

theorem stCycHT_le : ∀ {t : Tr} {st : PSt}, Even t st → stCycHT st ≤ trCycHT t
  | .tip _, .tip _, h => Nat.mul_le_mul_right _ h
  | .join .., .join .., h => Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ h.1) (stCycHT_le h.2.2.2.1)) (stCycHT_le h.2.2.2.2)
  | .tip _, .join .., h => h.elim
  | .join .., .tip _, h => h.elim

theorem stStepHT_init : ∀ t : Tr, stStepHT (PSt.init t) = 0
  | .tip _ => rfl
  | .join _ _ l r => by simp [PSt.init, stStepHT, stStepHT_init l, stStepHT_init r]

theorem stCycHT_init : ∀ t : Tr, stCycHT (PSt.init t) = 0
  | .tip _ => rfl
  | .join _ _ l r => by simp [PSt.init, stCycHT, stCycHT_init l, stCycHT_init r]

abbrev htK_hit (T : Tab) : Nat :=
  ((42 + 24 * (twCOf sCHyb T (2 * T.tip0 - 2) 2 + 6 * T.tip0)) + 21 * (80 * T.tip0)) + 21 * 15

abbrev htC_hit (T : Tab) : Nat :=
  357 + 21 * (twCOf sCHyb T (2 * T.tip0 - 2) 2 + 86 * T.tip0)

/-- Frame invariant preserved across native+hybrid HT `next`/`fill` steps. -/
structure HtInv (T : Tab) (i : Nat) (s u : MachineState) : Prop where
  env : Env T u
  uinv : U1HostInv u
  mem : SafeMemOut (RetryWr T) s u
  same : SameSafe T (SubO T i) s u

theorem HtInv.trans {T : Tab} {i : Nat} {s u v : MachineState}
    (h1 : HtInv T i s u) (h2 : HtInv T i u v) : HtInv T i s v :=
  ⟨h2.env, h2.uinv, h1.mem.trans h2.mem, h1.same.trans h2.same⟩

theorem HtInv.mono {T : Tab} {i j : Nat} {s u : MachineState}
    (h : HtInv T i s u) (hij : ∀ a, SubO T i a → SubO T j a) : HtInv T j s u :=
  ⟨h.env, h.uinv, h.mem, h.same.mono hij⟩

theorem HtInv.of_eq {T : Tab} {i : Nat} {s u : MachineState}
    (hE : Env T u) (hU : U1HostInv s) (hm : ∀ a, u.getMem a = s.getMem a) : HtInv T i s u :=
  ⟨hE, u1HostInv_of_eq hU hm, safeMemOut_of_eq hm hU.cb0, SameSafe.of_eq hm⟩

/-- Direct-style postcondition for HT `next_ht_emu` (`nuP 67` on `true`, `NAT_PC_ms_u_fail` on `false`). -/
def NextPostHT (T : Tab) (t : Tr) (i : Nat) (st : PSt) (s u : MachineState) (y : Bool × PSt) (c : ExecCost) : Prop :=
  Even t y.2 ∧ stStepHT st ≤ stStepHT y.2 ∧ stCycHT st ≤ stCycHT y.2 ∧
  c.blocks + have' st = have' y.2 ∧
  U1HostInv u ∧ SafeMemOut (RetryWr T) s u ∧
  if y.1 = true then
    HtInv T i s u ∧
    c.steps + 71 ≤ stStepHT y.2 - stStepHT st ∧
    c.cycles + 91 ≤ (stCycHT y.2 - stCycHT st) + ORACLE_QUERY_RISCV_CYCLES * c.blocks ∧
    ∃ st0 e, y.2 = push e st0 ∧ st0.es.length = st.es.length ∧ st.es.length < t.cap ∧
      u.pc = nuP 67 ∧ AtS T u i st.es.length ∧ ERegs u e ∧ EOk e st0 ∧ LazyAt T u t i st.es.length st0
  else
    u.pc = NAT_PC_ms_u_fail ∧ y.2.es.length = st.es.length ∧
    c.steps ≤ (stStepHT y.2 - stStepHT st) + exOverhead t ∧
    c.cycles ≤ (stCycHT y.2 - stCycHT st) + exOverhead t + ORACLE_QUERY_RISCV_CYCLES * c.blocks

/-- Direct-style postcondition for HT `fill_ht_emu` (`nuP 30` on `true`, `NAT_PC_ms_u_fail` on `false`). -/
def FillPostHT (T : Tab) (β n : Nat) (tl tr : Tr) (i rd : Nat) (es : List PEnt) (h : HalfP)
    (s u : MachineState) (y : Bool × HalfP) (c : ExecCost) : Prop :=
  Even tl y.2.l ∧ Even tr y.2.r ∧
  y.2.l.es.length = (y.2.s + 1) / 2 ∧ y.2.r.es.length = y.2.s / 2 ∧
  stStepHT h.l + stStepHT h.r ≤ stStepHT y.2.l + stStepHT y.2.r ∧
  stCycHT h.l + stCycHT h.r ≤ stCycHT y.2.l + stCycHT y.2.r ∧
  c.blocks + have' h.l + have' h.r = have' y.2.l + have' y.2.r ∧
  U1HostInv u ∧ SafeMemOut (RetryWr T) s u ∧
  if y.1 = true then
    HtInv T i s u ∧ HalfOK T β n tl tr i rd es y.2 u ∧
    (u.pc = nuP 30 ∧ QueueBits u i) ∧ y.2.q ≠ [] ∧ AtJ T u i es.length ∧
    c.steps ≤ (stStepHT y.2.l + stStepHT y.2.r) - (stStepHT h.l + stStepHT h.r) + 4 ∧
    c.cycles ≤ (stCycHT y.2.l + stCycHT y.2.r) - (stCycHT h.l + stCycHT h.r) + 4 + ORACLE_QUERY_RISCV_CYCLES * c.blocks
  else
    u.pc = NAT_PC_ms_u_fail ∧ y.2.q = [] ∧
    c.steps ≤ (stStepHT y.2.l + stStepHT y.2.r) - (stStepHT h.l + stStepHT h.r) + 8 + max (exOverhead tl) (exOverhead tr) ∧
    c.cycles ≤ (stCycHT y.2.l + stCycHT y.2.r) - (stCycHT h.l + stCycHT h.r) + 8 + max (exOverhead tl) (exOverhead tr) + ORACLE_QUERY_RISCV_CYCLES * c.blocks

def NextOKHT (T : Tab) (c : Ctx) (t : Tr) (i k x : Nat) : Prop :=
  ∀ (s : MachineState) (st : PSt),
    s.pc = nuP 120 → Env T s → U1HostInv s → AtN T s i →
    LazyAt T s t i st.es.length st → Even t st →
    SimRun emuSignImage s (nextP c t k x st)
      (trStepHT t - stStepHT st + exOverhead t)
      (NextPostHT T t i st s)

def FillOKHT (T : Tab) (c : Ctx) (β n : Nat) (tl tr : Tr) (i k x rd : Nat) (es : List PEnt) (fuel : Nat) (h : HalfP) : Prop :=
  ∀ s : MachineState,
    s.pc = nuP 26 → Env T s → U1HostInv s → AtJ T s i es.length →
    HalfOK T β n tl tr i rd es h s →
    SimRun emuSignImage s
      (fillP β (nextP c tl (k - 1) (2 * x)) (nextP c tr (k - 1) (2 * x + 1)) fuel h)
      (trStepHT tl + trStepHT tr - (stStepHT h.l + stStepHT h.r) +
        8 + max (exOverhead tl) (exOverhead tr))
      (FillPostHT T β n tl tr i rd es h s)

/-- Native+hybrid HT tip step (`next_tip_ht_emu`): `nat_chk_emu` + `nat_leaf_cb` (`ms_htip_ht_cb`) or `nat_leaf_fail_emu`. -/
theorem next_tip_ht_emu {T : Tab} {c : Ctx} (plain : Signer.Plain c)
    (hT : TabOK T) (hno412 : T.tip0 ≠ 412) (hF_hi : VM_HI ≤ T.F) (hF_tb : T.F + 144 ≤ T.tb)
    (htight : ∀ j, j < 2 * T.tip0 → ∀ a, Own T j a → a < RETRY_END)
    (hM : TabM M_vm T) {r i k x : Nat} (hF : Fits T c (.tip r) i k x) :
    NextOKHT T c (.tip r) i k x := by
  intro s st hpc hE hU hA hZ hV
  cases st with
  | join => exact hZ.elim
  | tip es =>
  obtain ⟨f1, f2, rfl, f4, f5⟩ := hF
  have htip := hT.tip0
  have hR := hT.R
  have hN := hZ.1
  have hl : es.length ≤ T.R := hV
  have hNd : T.Nd i := ⟨by omega, f2⟩
  obtain ⟨u1, k1, hk1, st1, hA1, p1, r1, m1⟩ := nat_chk_emu hT hno412 hpc hE hNd hA hN.cnt (by omega)
  rw [if_pos f1] at p1
  have hE1 : Env T u1 := env_of_eq' hT hE (fun q hq => r1 q (by revert hq; cases q <;> decide)) m1
  have hU1 : U1HostInv u1 := u1HostInv_of_eq hU m1
  have hZ1 : LazyAt T u1 (.tip T.R) i es.length (.tip es) :=
    LazyAt.frameZ hT (c := c) (k := k) (x := x) ⟨f1, f2, rfl, f4, f5⟩ (by omega) (fun _ _ _ _ _ => m1 _) hZ
  rw [nextP]
  by_cases hlt : es.length < T.R
  · rw [if_pos hlt]
    unfold Signer.Plain at plain
    simp only [tipP, bind_assoc, pure_bind, f4, plain]
    set v1 := nuLeaf0.res.toState u1
    set v2 := nuLeaf1.res.toState v1
    set v3 := nuCbTip.res.toState v2
    set g0 := cbGuestInitAt v3 SG_PC_ms_htip
    have mv3 : ∀ a, v3.getMem a = u1.getMem a := fun a =>
      (SymState.memEq_of_nil rfl v2 _ a).trans ((SymState.memEq_of_nil rfl v1 _ a).trans (SymState.memEq_of_nil rfl u1 _ a))
    have rv3 : ∀ q ∈ [Reg.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25], v3.getReg q = u1.getReg q := fun q hq =>
      (SymState.regsPreserved (clob := [.x5]) rfl v2 _ q (by revert hq; cases q <;> decide)).trans
        ((SymState.regsPreserved (clob := [.x1]) rfl v1 _ q (by revert hq; cases q <;> decide)).trans
          (SymState.regsPreserved (clob := []) rfl u1 _ q (by simp)))
    have rg0 : ∀ q ∈ [Reg.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25], g0.getReg q = u1.getReg q := fun q hq =>
      (cbGuestInit_getReg_saved v3 _ _ (by revert hq; cases q <;> decide)).trans (rv3 q hq)
    have mg0 : ∀ a, g0.getMem a = u1.getMem a := fun a => (cbGuestInit_getMem v3 _ _ a).trans (mv3 a)
    have hE0 : Env T g0 := env_of_eq' hT hE1 (fun q hq => rg0 q (by revert hq; cases q <;> decide)) mg0
    have hA0 : AtN T g0 i := ⟨(rg0 .x8 (by decide)).trans hA1.1.1, (rg0 .x9 (by decide)).trans hA1.1.2⟩
    have h25_0 : g0.getReg .x25 = BitVec.ofNat 64 es.length := (rg0 .x25 (by decide)).trans hA1.2.2
    have htip_cb := ms_htip_ht_cb (Or.inr rfl) hT hM g0 rfl hE0 f1 f2 (log2_lt hT hNd) hA0 h25_0 (f5 _ hlt)
    have hrun := nat_leaf_cb hT p1 hU1 hE1 hA1.2.2 hlt (htip_cb.conseq le_rfl fun g1 a c_in h _ =>
      ⟨h.2.2.2.1.trans (by rw [cbGuestInit_ra]; decide), h⟩)
    have hmap := SimRun.steps_then st1 (hrun.map fun a => (true, PSt.tip (es ++ [⟨merkleNodeOf a, 0, 0, 0⟩])))
    have hst_bd : k1 + (1584 + 73) ≤ trStepHT (.tip T.R) - stStepHT (.tip es) + exOverhead (.tip T.R) := by
      simp only [trStepHT, stStepHT, exOverhead]
      have : (es.length + 1) * 1740 ≤ T.R * 1740 := Nat.mul_le_mul_right _ hlt
      omega
    have hmap' := hmap
    simp only [map_eq_bind_pure_comp, Function.comp_def] at hmap'
    refine hmap'.conseq hst_bd ?_
    rintro t y c ⟨c0, ⟨a, ⟨g1, c_in, ⟨hcy_in, hbl_in, _, _, r10, r11, r12, hr_g, hm_g⟩,
      hcs, hcc, hbl, _, pt, hUt, hout, hkeep, hsafe, hvm, hcb0⟩, rfl⟩, _, rfl⟩ _
    have hF' := hT.F
    have hsm_u1t : SafeMemOut (RetryWr T) u1 t :=
      ⟨fun w hw ho => by
        rw [hsafe w hw]
        refine (hm_g w fun rng hr => ?_).trans (mg0 w)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ho (0x1000, 0x1060) (by simp [RetryWr])
        · have := ho (T.F + 112, T.F + 144) (by simp [RetryWr]); dsimp only at this ⊢; omega,
       hvm, hcb0⟩
    have hsm_st : SafeMemOut (RetryWr T) s t := (safeMemOut_of_eq m1 hU.cb0).trans hsm_u1t
    have hreg_u1t : ∀ q ∈ [Reg.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25], t.getReg q = u1.getReg q := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hout .x2 (by decide)).trans ((hr_g .x2 (by decide)).trans (rg0 .x2 (by decide)))
      · exact (hout .x8 (by decide)).trans ((hr_g .x8 (by decide)).trans (rg0 .x8 (by decide)))
      · exact (hout .x9 (by decide)).trans ((hr_g .x9 (by decide)).trans (rg0 .x9 (by decide)))
      · exact (hout .x18 (by decide)).trans ((hr_g .x18 (by decide)).trans (rg0 .x18 (by decide)))
      · exact hkeep .x19 (by decide)
      · exact (hout .x20 (by decide)).trans ((hr_g .x20 (by decide)).trans (rg0 .x20 (by decide)))
      · exact hkeep .x21 (by decide)
      · exact hkeep .x22 (by decide)
      · exact (hout .x23 (by decide)).trans ((hr_g .x23 (by decide)).trans (rg0 .x23 (by decide)))
      · exact (hout .x24 (by decide)).trans ((hr_g .x24 (by decide)).trans (rg0 .x24 (by decide)))
      · exact hkeep .x25 (by decide)
    have hEt : Env T t := safeMemOut_retry_env hT hF_hi hF_tb hE1
      (fun q hq => hreg_u1t q (by revert hq; cases q <;> decide)) hsm_u1t
    have hSS_u1t : SameSafe T (SubO T i) u1 t :=
      SameSafe.of_safe_memOut (s := u1) (g := g1) (fun w hw => (hm_g w hw).trans (mg0 w)) hsafe
        fun a _ _ hscr _ rng hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          unfold Scr at hscr
          rcases hr with rfl | rfl <;> dsimp only <;> omega
    have hSS_st : SameSafe T (SubO T i) s t := (SameSafe.of_eq m1).trans hSS_u1t
    have hAt : AtS T t i es.length :=
      ⟨⟨(hreg_u1t .x8 (by decide)).trans hA1.1.1, (hreg_u1t .x9 (by decide)).trans hA1.1.2⟩,
       (hreg_u1t .x24 (by decide)).trans hA1.2.1, (hreg_u1t .x25 (by decide)).trans hA1.2.2⟩
    have hER : ERegs t ⟨merkleNodeOf a, 0, 0, 0⟩ :=
      ⟨(hout .x10 (by decide)).trans r10, (hout .x11 (by decide)).trans r11,
       merkle_hiBit_zero (inMerkle_merkleNodeOf a), (hout .x12 (by decide)).trans r12,
       by show 0 < 2 ^ 16; decide, by show 0 < 2 ^ 16; decide⟩
    have hZt : LazyAt T t (.tip T.R) i es.length (.tip es) :=
      LazyAt.frameZ hT (c := c) (k := k) (x := x) ⟨f1, f2, rfl, f4, f5⟩ (by omega)
        (fun j _ hj2 b ho => by
          have hM24 : MEMORY_BYTES = 2 ^ 24 := rfl
          have h1 := own_scrZ hT hj2 ho
          have hre : RETRY_END ≤ VM_LO := by decide
          have hown := htight j hj2 b ho
          have hb_lt : b < 2 ^ 64 := by unfold VM_LO at hre; omega
          have hsw : SafeWord (BitVec.ofNat 64 b) := Or.inl (by rw [bv_ofNat_toNat_of_lt hb_lt]; omega)
          rw [hsafe _ hsw, hm_g _ (by
            simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
              bv_ofNat_toNat_of_lt hb_lt]
            unfold Scr at h1; omega), mg0]) hZ1
    refine ⟨by simpa [Even] using hlt, by simp [stStepHT], by simp [stCycHT],
      by simp [ExecCost.add, hbl, hbl_in, have']; omega, hUt, hsm_st, ?_⟩
    simp only [if_true]
    refine ⟨⟨hEt, hUt, hsm_st, hSS_st⟩,
      by simp only [ExecCost.add, stStepHT, List.length_append, List.length_singleton, Nat.add_mul] at *; omega,
      by simp only [ExecCost.add, stCycHT, List.length_append, List.length_singleton, Nat.add_mul, hbl, hbl_in] at *; omega,
      .tip es, ⟨merkleNodeOf a, 0, 0, 0⟩, rfl, rfl, hlt, pt, hAt, hER, ⟨rfl, rfl⟩, hZt⟩
  · rw [if_neg hlt]
    obtain ⟨u2, st2, p2, _, m2⟩ := nat_leaf_fail_emu hT p1 hE1 hA1.2.2 (by omega) (by omega)
    have hm12 : ∀ a, u2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
    refine (SimRun.of_steps_val (false, PSt.tip es) (st1.trans st2)).conseq (by simp [exOverhead]; omega) ?_
    rintro t y c ⟨rfl, rfl, rfl⟩ _
    refine ⟨hV, le_rfl, le_rfl, by simp, u1HostInv_of_eq hU hm12, safeMemOut_of_eq hm12 hU.cb0, ?_⟩
    simp only [Bool.false_eq_true, if_false]
    exact ⟨p2, trivial, by simp [exOverhead]; omega, by simp [exOverhead]; omega⟩

/-- Native HT join (`nat_pop_emu` + `nat_jpre_emu` + `nat_hjoin_emu`, `T.few = false`, `2 ≤ i < T.tip0`):
    `≤ 87` steps, `≤ 89 + ORACLE_QUERY_RISCV_CYCLES` cycles, `1` block, lands at `nuP 67`. -/
theorem ht_join_emu {T : Tab} {c : Ctx} (plain : Signer.Plain c)
    (hT : TabOK T) (hfew : T.few = false) (hF_hi : VM_HI ≤ T.F) (hF_tb : T.F + 144 ≤ T.tb)
    {s : MachineState} {i n hs' k x : Nat} {hl hr : PSt} {p : Nat × Nat} {q' : List (Nat × Nat)}
    (hpc : s.pc = nuP 30 ∧ QueueBits s i) (hE : Env T s) (hU : U1HostInv s)
    (hNd : T.Nd i) (hi_lt : i < T.tip0) (hA : AtS T s i n)
    (hask : IsAsk (c.ask k x 0) (T.hdJ i) T.x2)
    (hst : s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 hs') (hst_lt : hs' < 2 ^ 64)
    (hw : WaitAt T s i hs' (p :: q'))
    (hEL : EntsAt s (T.eb (2 * i)) hl.es) (hER : EntsAt s (T.eb (2 * i + 1)) hr.es)
    (hR1 : hl.es.length ≤ T.room (2 * i)) (hR2 : hr.es.length ≤ T.room (2 * i + 1))
    (hp1 : p.1 < hl.es.length) (hp2 : p.2 < hr.es.length)
    (hq' : ∀ z ∈ q', z.1 < hl.es.length ∧ z.2 < hr.es.length) :
    SimRun emuSignImage s (askP c k x hl hr p) 87 (fun t e cost =>
      cost.steps ≤ 87 ∧ cost.cycles ≤ 89 + ORACLE_QUERY_RISCV_CYCLES ∧ cost.blocks = 1 ∧
      t.pc = nuP 67 ∧ Env T t ∧ U1HostInv t ∧ AtS T t i n ∧ ERegs t e ∧
      e.li = p.1 ∧ e.ri = p.2 ∧ WaitAt T t i hs' q' ∧
      SafeMemOut (RetryWr T) s t ∧
      SameSafe T (fun a => Tab.sa i + 24 ≤ a ∧ a < Tab.sa i + 32) s t) := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hF := hT.F; have htip := hT.tip0
  have hi2 : 2 ≤ i := hNd.1
  have hN0 : T.Nd (2 * i) := ⟨by omega, by omega⟩
  have hN1 : T.Nd (2 * i + 1) := ⟨by omega, by omega⟩
  have hl16 : p.1 < 2 ^ 16 := lt_of_lt_of_le hp1 (hR1.trans (hT.cap _ hN0).2.2.le)
  have hr16 : p.2 < 2 ^ 16 := lt_of_lt_of_le hp2 (hR2.trans (hT.cap _ hN1).2.2.le)
  obtain ⟨e0, ps, hw0, hw1, hw2, hw3⟩ := hw
  cases ps with
  | nil => simp at hw0
  | cons y ps' =>
  simp only [List.map_cons, List.cons.injEq] at hw0
  obtain ⟨hpr, hq_map⟩ := hw0
  have hy_eq : (if hs' % 2 = 1 then p.2 else p.1) = y := by
    rw [hpr]; split_ifs <;> rfl
  have hy16 : y < 2 ^ 16 := by rw [← hy_eq]; split_ifs <;> omega
  obtain ⟨u1, k1, hk1, st1, p1, h1_10, h1_11, h1_5, hA1, r1, m1⟩ :=
    nat_pop_emu hT hpc (by omega) hi_lt hA hst hst_lt hw1 hw2 (by omega)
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
    nat_jpre_emu hT p1 hE1 hi2 hi_lt hA1 h1_10 h1_11 h1_5 ((m1 _).trans hst) hst_lt
      (hEL.congr fun _ _ _ => m1 _) (hER.congr fun _ _ _ => m1 _) hp1 hp2 hR1 hR2 hCh1
  simp only [hfew, Bool.false_eq_true, false_and, ↓reduceIte] at p2
  have hsm_12 : SafeMemOut (RetryWr T) u1 u2 := safeMemOut_of_memEq_retry hT hF_hi m2 (fun rng hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨(T.F + 112, T.F + 144), by simp [RetryWr], by omega, by omega⟩
    · exact ⟨(0x110000, RETRY_END), by simp [RetryWr], by unfold Tab.sa; omega, by unfold Tab.sa RETRY_END; omega⟩) hU1.cb0
  have hE2 : Env T u2 := safeMemOut_retry_env hT hF_hi hF_tb hE1 (fun q hq => r2 q (by revert hq; cases q <;> decide)) hsm_12
  have hU2 : U1HostInv u2 := hU1.keep hsm_12.2.1 hsm_12.2.2
  obtain ⟨kind, layer, word1, idx1, idx2, step, hhd, hw1_eq, hq_fn⟩ := hask
  have hEL1 := hEL p.1 hp1
  have hER1 := hER p.2 hp2
  have heb0 := hT.eb (2 * i) hN0
  have heb1 := hT.eb (2 * i + 1) hN1
  have hne2 : ∀ a, 0x190000 ≤ a → a < srEntHi → u2.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha1 ha2 =>
    (m2 _ fun rng hr => by
      rw [bv_ofNat_toNat_of_lt (by omega)]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · dsimp only; omega
      · dsimp only; unfold Tab.sa; omega).trans (m1 _)
  have hhj := nat_hjoin_emu hT p2 hE2 hNd hi_lt hA2 h2_10 h2_11 h2_12
    (by omega) (by omega)
    ((hne2 _ (by omega) (by omega)).trans hEL1.1.2.1) hEL1.1.2.2
    ((hne2 _ (by omega) (by omega)).trans hER1.1.1)
    ((hne2 _ (by omega) (by omega)).trans hER1.1.2.1) hER1.1.2.2
    hhd hw1_eq h2_pair
  unfold askP PSt.at'
  rw [hq_fn]
  unfold Signer.Plain at plain
  simp only [bind_assoc, pure_bind, plain]
  have hcomb := SimRun.steps_then (st1.trans st2)
    (hhj.map fun a => (⟨merkleNodeOf a, p.1, p.2, 0⟩ : PEnt))
  have hcomb' := hcomb
  simp only [map_eq_bind_pure_comp, Function.comp_def] at hcomb'
  refine hcomb'.conseq (by omega) ?_
  rintro t e cost ⟨c0, ⟨a, ⟨hcs, hcc, hbl, _, pt, r10, r11, r12, hAt, r3, m3⟩, rfl⟩, _, rfl⟩ _
  have hsm_23 : SafeMemOut (RetryWr T) u2 t := safeMemOut_of_memEq_retry hT hF_hi m3 (fun rng hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨(0x1000, 0x1060), by simp [RetryWr], le_rfl, le_rfl⟩) hU2.cb0
  have hsm_st : SafeMemOut (RetryWr T) s t := ((safeMemOut_of_eq m1 hU.cb0).trans hsm_12).trans hsm_23
  have hEt : Env T t := safeMemOut_retry_env hT hF_hi hF_tb hE2 (fun q hq => r3 q (by revert hq; cases q <;> decide)) hsm_23
  have hUt : U1HostInv t := hU2.keep hsm_23.2.1 hsm_23.2.2
  have hss : SameSafe T (fun a => Tab.sa i + 24 ≤ a ∧ a < Tab.sa i + 32) s t := by
    intro a ha hsf hscr hnp
    have hlt : a < 2 ^ 64 := by omega
    have h3 : t.getMem (BitVec.ofNat 64 a) = u2.getMem (BitVec.ofNat 64 a) := m3 _ fun rng hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [bv_ofNat_toNat_of_lt hlt]; unfold Scr at hscr; omega
    have h2 : u2.getMem (BitVec.ofNat 64 a) = u1.getMem (BitVec.ofNat 64 a) := m2 _ fun rng hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rw [bv_ofNat_toNat_of_lt hlt]
      rcases hr with rfl | rfl
      · dsimp only; unfold Scr at hscr; omega
      · dsimp only; omega
    exact h3.trans (h2.trans (m1 _))
  have hwt : WaitAt T t i hs' q' := by
    refine ⟨e0, ps', hq_map, ?_, ?_, ?_⟩
    · rw [hss (Tab.sa i + 16) (by unfold Tab.sa; omega) (Or.inl (by unfold Tab.sa VM_LO; omega))
            (by unfold Scr Tab.sa; omega) (by omega)]
      exact hw1
    · rw [m3 _ (by intro rng hr; simp only [List.mem_singleton] at hr; subst hr; rw [bv_ofNat_toNat_of_lt (by unfold Tab.sa; omega)]; unfold Tab.sa; omega)]
      exact h2_sa24
    · have hch_m : ∀ j, j < (if hs' % 2 = 1 then hr else hl).es.length →
          t.getMem (BitVec.ofNat 64 (T.eb (2 * i + hs' % 2) + 24 * j + 16)) =
          s.getMem (BitVec.ofNat 64 (T.eb (2 * i + hs' % 2) + 24 * j + 16)) := fun j hj => by
        have hlo : 0x190000 ≤ T.eb (2 * i + hs' % 2) + 24 * j + 16 := by
          rcases Nat.mod_two_eq_zero_or_one hs' with hpar | hpar <;> simp only [hpar, Nat.add_zero] <;> omega
        have hhi : T.eb (2 * i + hs' % 2) + 24 * j + 16 < srEntHi := by
          rcases Nat.mod_two_eq_zero_or_one hs' with hpar | hpar
          · simp only [hpar, Nat.add_zero, zero_ne_one, ite_false] at hj ⊢; omega
          · simp only [hpar, ite_true] at hj ⊢; omega
        exact hss _ (by omega) (Or.inl (by unfold VM_LO; omega)) (by unfold Scr; omega) (by unfold Tab.sa; omega)
      have hps'_lt : ∀ z ∈ ps', z < (if hs' % 2 = 1 then hr else hl).es.length := fun z hz => by
        have hzm := hq' (prU hs' e0 z) (by rw [hq_map]; exact List.mem_map_of_mem hz)
        unfold prU at hzm; split_ifs at hzm ⊢ <;> [exact hzm.2; exact hzm.1]
      exact Chain.frameZ hch_m ps' hps'_lt hw3.2
  refine ⟨by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega, by simp [ExecCost.add, hbl],
    pt, hEt, hUt, hAt, ⟨r10, r11, merkle_hiBit_zero (inMerkle_merkleNodeOf a), r12, hl16, hr16⟩,
    rfl, rfl, hwt, hsm_st, hss⟩

/-- One step of `fill_ht_emu` (`nat_look_emu` + `nat_down_emu` + child `next_ht_emu` + `nat_put_emu`). -/
theorem fill_step_ht_emu {T : Tab} {c : Ctx}
    (hT : TabOK T) (hno412 : T.tip0 ≠ 412) (hF_hi : VM_HI ≤ T.F) (hF_tb : T.F + 144 ≤ T.tb)
    (htight : ∀ j, j < 2 * T.tip0 → ∀ a, Own T j a → a < RETRY_END)
    {β n : Nat} {tl tr : Tr} {i k x rd : Nat} {es : List PEnt}
    (hF : Fits T c (.join β n tl tr) i k x)
    (hL : NextOKHT T c tl (2 * i) (k - 1) (2 * x))
    (hR : NextOKHT T c tr (2 * i + 1) (k - 1) (2 * x + 1))
    (fuel : Nat) (h : HalfP)
    (hIH : ∀ h', h'.s = h.s + 1 → FillOKHT T c β n tl tr i k x rd es fuel h') :
    FillOKHT T c β n tl tr i k x rd es (fuel + 1) h := by
  intro s hpc hE hU hA H
  have hF' := hF
  obtain ⟨i1, i2, -, f4, -, fl, fr⟩ := hF
  obtain ⟨n', hA', hn'⟩ := hA
  obtain ⟨z1, z2, ⟨e0', ps, w0, w1, w2, w3⟩, z4, z5, z6, z7⟩ := H.lazy
  have hll := H.ll; have hlr := H.lr
  have htip := hT.tip0
  have hhs_lt : h.s + 1 < 2 ^ 64 := by
    have := (z6.nodeZ (by omega)).room
    have := (hT.cap (2 * i) ⟨by omega, by omega⟩).2.2
    omega
  have zl : LazyAt T s tl (2 * i) h.l.es.length h.l := by
    rwa [show min ((h.s + 1) / 2) h.l.es.length = h.l.es.length by omega] at z6
  have zr : LazyAt T s tr (2 * i + 1) h.r.es.length h.r := by
    rwa [show min (h.s / 2) h.r.es.length = h.r.es.length by omega] at z7
  have hstL := stStepHT_le H.el
  have hstR := stStepHT_le H.er
  have hh : hd1 ps < 2 ^ 64 := by
    cases ps with
    | nil => decide
    | cons j ps =>
      have := z5 _ (by rw [w0]; exact List.mem_cons_self)
      simp only [hd1]
      split_ifs at this <;> dsimp only at this <;> omega
  obtain ⟨t1, st1, p1, bits, hA1, r1, m1⟩ := nat_look_emu hT hpc i1 i2 hA' w2 hh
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
    exact ⟨HtInv.of_eq hE1 hU m1,
      ⟨LazyAt.frameZ hT hF' i1 (fun _ _ _ _ _ => m1 _) H.lazy, hll, hlr, H.el, H.er⟩,
      ⟨by rw [p1, if_neg (by simp [hd1])], bits⟩, hq, ⟨n', hA1, hn'⟩, by omega, by omega⟩
  | nil =>
    have hq : h.q = [] := w0
    obtain ⟨t2, st2, p2, hA2, r2, m2⟩ := nat_down_emu hT (by rw [p1]; rfl) bits i1 i2 hA1 ((m1 _).trans z2) (by omega)
    have hm12 : ∀ a, t2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
    have hE2 : Env T t2 := env_of_eq' hT hE1 (fun q hq => r2 q (by revert hq; cases q <;> decide)) m2
    have hU2 : U1HostInv t2 := u1HostInv_of_eq hU1 m2
    have hI2 : HtInv T i s t2 := HtInv.of_eq hE2 hU hm12
    rw [fillP, if_neg (by simp [hq])]
    rcases Nat.mod_two_eq_zero_or_one h.s with hs | hs
    · -- Left child (`h.s % 2 = 0`)
      have e0 : h.s % 2 = 0 := by omega
      have e1 : (h.s + 1) % 2 = 1 := by omega
      rw [e0, Nat.add_zero] at hA2
      simp only [e0, if_true]
      have hG := SimRun.steps_then (st1.trans st2)
        (hL t2 h.l p2 hE2 hU2 hA2 (LazyAt.frameZ hT fl (by omega) (fun _ _ _ _ _ => hm12 _) zl) H.el)
      refine simRun_bind_dyn hG (by omega) ?_
      rintro u ⟨ok, l'⟩ c1 ⟨c1_0, ⟨hl_ev, hl_ws, hl_wc, hl_bl, hUu, hsm_2u, hres⟩, _, rfl⟩ hc1s
      dsimp only at hl_ev hl_ws hl_wc hl_bl hres ⊢
      have hsm_su : SafeMemOut (RetryWr T) s u := (safeMemOut_of_eq hm12 hU.cb0).trans hsm_2u
      have hstL' := stStepHT_le hl_ev
      have hcyL' := stCycHT_le hl_ev
      cases ok with
      | false =>
        simp only [Bool.false_eq_true, if_false] at hres ⊢
        obtain ⟨pu, hlen', hcs, hcc⟩ := hres
        have hmaxL : exOverhead tl ≤ max (exOverhead tl) (exOverhead tr) := Nat.le_max_left _ _
        refine ⟨0, by simp only [ExecCost.add] at *; omega, ?_⟩
        refine (simRun_ret (false, { h with l := l' })).conseq le_rfl ?_
        rintro v y c2 ⟨rfl, rfl, rfl⟩ _
        unfold FillPostHT; dsimp only at *
        refine ⟨hl_ev, H.er, by omega, hlr, by omega, by omega, by simp [ExecCost.add]; omega, hUu, hsm_su, ?_⟩
        simp only [Bool.false_eq_true, if_false]
        exact ⟨pu, hq, by simp only [ExecCost.add, Nat.zero_add, Nat.add_zero] at *; omega,
          by simp only [ExecCost.add, Nat.zero_add, Nat.add_zero] at *; omega⟩
      | true =>
        simp only [if_true] at hres ⊢
        obtain ⟨hIu0, hcs, hcc, st0, e, rfl, hlen0, hcap0, pu, hAu, hERu, hEOk, hZu⟩ := hres
        rw [← hlen0] at hAu hZu hcap0
        have hIu : HtInv T i s u := hI2.trans (hIu0.mono fun a ⟨j, hj1, hj2⟩ => ⟨j, Sub.upZ (e := 0) (by omega) hj1, hj2⟩)
        have nS : ∀ j, ¬Sub (2 * i) j → 1 ≤ j → j < 2 * T.tip0 → ∀ a, Own T j a →
            u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun j hns hj1 hj2 a ho =>
          (hIu0.same.own hT hj2 ho (SubO.not hT (by omega) hj1 hj2 ho hns) (htight j hj2 a ho)).trans (hm12 _)
        have nI := nS i (fun h => by have := h.geZ; omega) i1 (by omega)
        have nO : ∀ j, Sub (2 * i + 1) j → j < 2 * T.tip0 → ∀ a, Own T j a →
            u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun j hj =>
          nS j (fun h => Sub.neZ i1 h hj) ((by omega : 1 ≤ 2 * i + 1).trans hj.geZ)
        have Yu : LazyAt T u tr (2 * i + 1) h.r.es.length h.r := LazyAt.frameZ hT fr (by omega) nO zr
        obtain ⟨n2, hn2, hn2'⟩ : ∃ n2, u.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 n2 ∧ (i ≠ 1 → n2 = es.length) := by
          by_cases h1 : i = 1
          · exact ⟨(u.getMem (BitVec.ofNat 64 (Tab.sa i))).toNat, by simp, fun h => absurd h1 h⟩
          · exact ⟨es.length, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans (z1 h1).cnt, fun _ => rfl⟩
        obtain ⟨v, kp, cp, hkp, hcp, stp, pv, hAv, hNv_c, hNv_d, hnp_v, hst_v, hWv, rp, mp⟩ :=
          nat_put_emu hT hno412 hF_tb pu hIu0.env i1 i2 (by rwa [e0, Nat.add_zero])
            hERu.1 hERu.2.1 hERu.2.2.2.1 hERu.2.2.1 hERu.2.2.2.2.1 hERu.2.2.2.2.2
            (by rw [e0, Nat.add_zero]; exact lt_of_lt_of_le hcap0 (cap_room hT fl (by omega)))
            (by rw [e0, Nat.add_zero]; exact hZu.nodeZ (by omega))
            (by rw [e1]; exact Yu.nodeZ (by omega)) hn2 ((nI _ (Or.inl ⟨by omega, by omega⟩)).trans z2) hhs_lt
        simp only [e0, Nat.add_zero] at hNv_c mp
        rw [e1] at hNv_d
        rw [e0, Nat.add_zero, e1] at hWv
        have hsm_uv : SafeMemOut (RetryWr T) u v := safeMemOut_of_memEq_retry hT hF_hi mp (fun rng hr => by
          have hM : MEMORY_BYTES = 2 ^ 24 := rfl; have hF := hT.F
          have heb := hT.eb (2 * i) ⟨by omega, by omega⟩
          have hlb := hT.lb (2 * i) ⟨by omega, by omega⟩
          have heb1 := heb.2.2.1; have hlb1 := hlb.2.2.1
          have hrm := lt_of_lt_of_le hcap0 (cap_room hT fl (by omega))
          have hhi_e : T.eb (2 * i) + 24 * (st0.es.length + 1) ≤ RETRY_END := by
            have := htight (2 * i) (by omega) (T.eb (2 * i) + 24 * (st0.es.length + 1) - 1)
              (Or.inr ⟨⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩); omega
          have hhi_l : T.lb (2 * i) + 8 * 2 ^ T.bt (2 * i) ≤ RETRY_END := by
            have hpos : 0 < 2 ^ T.bt (2 * i) := Nat.two_pow_pos _
            have := htight (2 * i) (by omega) (T.lb (2 * i) + 8 * 2 ^ T.bt (2 * i) - 1)
              (Or.inr ⟨⟨by omega, by omega⟩, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩); omega
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl
          · exact ⟨(T.F + 112, T.F + 144), by simp [RetryWr], by omega, by omega⟩
          · exact ⟨(0x110000, RETRY_END), by simp [RetryWr], by omega, hhi_e⟩
          · exact ⟨(0x110000, RETRY_END), by simp [RetryWr], by omega, hhi_l⟩
          · exact ⟨(0x110000, RETRY_END), by simp [RetryWr], by unfold Tab.sa; omega, by unfold Tab.sa RETRY_END; omega⟩
          · exact ⟨(0x110000, RETRY_END), by simp [RetryWr], by unfold Tab.sa; omega, by unfold Tab.sa RETRY_END; omega⟩) hUu.cb0
        have hEv : Env T v := safeMemOut_retry_env hT hF_hi hF_tb hIu0.env
          (fun q hq => rp q (by revert hq; cases q <;> decide)) hsm_uv
        have hUv : U1HostInv v := hUu.keep hsm_uv.2.1 hsm_uv.2.2
        have hSS_uv : SameSafe T (fun a => (Own T (2 * i) a ∧ ¬(Tab.sa (2 * i) + 8 ≤ a ∧ a < Tab.sa (2 * i) + 32)) ∨
            (Tab.sa i + 8 ≤ a ∧ a < Tab.sa i + 32)) u v := fun a ha _ hscr hnp => by
          have hM : MEMORY_BYTES = 2 ^ 24 := rfl
          have hrm := lt_of_lt_of_le hcap0 (cap_room hT fl (by omega))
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
        have sP : ∀ j, j ≠ i → j ≠ 2 * i → 1 ≤ j → j < 2 * T.tip0 → ∀ a, Own T j a →
            v.getMem (BitVec.ofNat 64 a) = u.getMem (BitVec.ofNat 64 a) := fun j h1 h2 h3 h4 a ho =>
          hSS_uv.own hT h4 ho (by
            rintro (⟨h5, _⟩ | h5)
            · exact h2 (hT.sep j (2 * i) a h3 h4 (by omega) (by omega) ho h5)
            · exact h1 (hT.sep j i a h3 h4 i1 (by omega) ho (Or.inl ⟨by omega, by omega⟩))) (htight j h4 a ho)
        have Lv : LazyAt T v tl (2 * i) (st0.es.length + 1) (push e st0) :=
          lazy_push hT fl (by omega) hZu hEOk hcap0 hNv_c
            (fun a h1 h2 => hSS_uv.own hT (j := 2 * i) (by omega) (Or.inl ⟨by omega, h2⟩) (by
              rintro (⟨_, h5⟩ | h5); exact h5 ⟨h1, h2⟩; unfold Tab.sa at h1 h2 h5; omega)
              (htight (2 * i) (by omega) a (Or.inl ⟨by omega, h2⟩)))
            (fun j h1 h2 h3 => sP j (by have := h1.geZ; omega) h2 ((by omega : 1 ≤ 2 * i).trans h1.geZ) h3)
        have Yv : LazyAt T v tr (2 * i + 1) h.r.es.length h.r :=
          LazyAt.frameZ hT fr (by omega) (fun j h1 h2 => sP j (by have := h1.geZ; omega)
            (fun h3 => by subst h3; exact absurd h1.geZ (by omega))
            ((by omega : 1 ≤ 2 * i + 1).trans h1.geZ) h2) Yu
        have Nv : i ≠ 1 → NodeL T v i rd es := fun h1 =>
          NodeL.frameW hT ⟨by omega, by omega⟩ (fun a ho hs' => (hSS_uv.own hT (by omega) ho (by
            rintro (⟨h5, _⟩ | h5)
            · have := hT.sep i (2 * i) a i1 (by omega) (by omega) (by omega) ho h5; omega
            · exact hs' h5) (htight i (by omega) a ho)).trans (nI a ho)) (z1 h1)
        have hbt_eq : T.bt (2 * i + 1) = T.bt (2 * i) := by
          have := (hT.bt (2 * i) ⟨by omega, by omega⟩).2.1
          rwa [show (2 * i) ^^^ 1 = 2 * i + 1 by
            apply Nat.eq_of_testBit_eq; intro b; cases b <;> simp [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_succ]] at this
        have hQ_eq : WaitAt T v i (h.s + 1) (newP β (push e st0).es h.r.es h.s) := by
          rw [push_es, newP_eq _ _ _ _ (by rw [if_pos e0]; simp; omega)]
          have hget : (st0.es ++ [e]).getD (h.s / 2) default = e := by
            rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega)]
            simp [show h.s / 2 - st0.es.length = 0 by omega]
          simp only [e0, if_true]
          rw [show min (h.s / 2) h.r.es.length = h.r.es.length by omega, hget, show h.s / 2 = st0.es.length by omega]
          simpa only [Nat.add_zero, if_true, hbt_eq, f4] using hWv
        have hIv : HtInv T i s v := hIu.trans ⟨hEv, hUv, hsm_uv, hSS_uv.mono (by
          rintro a (⟨h5, _⟩ | h5)
          · exact ⟨2 * i, Sub.upZ (e := 0) (by omega) (Sub.reflZ _), by omega, h5⟩
          · exact ⟨i, Sub.reflZ _, by omega, Or.inl ⟨by omega, by omega⟩⟩)⟩
        have lp : (push e st0).es.length = st0.es.length + 1 := by rw [push_es, List.length_append]; rfl
        have hstL' := stStepHT_le hl_ev
        have hIH_run := SimRun.steps_then stp (hIH ⟨push e st0, h.r, h.s + 1, newP β (push e st0).es h.r.es h.s⟩ rfl
          v pv hEv hUv ⟨n2, hAv, hn2'⟩
          ⟨⟨Nv, hst_v, hQ_eq, fun y hy => by have := z4 y hy; dsimp only; rw [lp]; omega,
            fun y hy => (mem_newP hy).2,
            by rw [show min ((h.s + 1 + 1) / 2) (push e st0).es.length = st0.es.length + 1 by omega]; exact Lv,
            by rw [show min ((h.s + 1) / 2) h.r.es.length = h.r.es.length by omega]; exact Yv⟩,
           by dsimp only; omega, by dsimp only; omega, hl_ev, H.er⟩)
        refine ⟨kp + (trStepHT tl + trStepHT tr - (stStepHT (push e st0) + stStepHT h.r) + 8 + max (exOverhead tl) (exOverhead tr)),
          by simp [ExecCost.add]; omega, ?_⟩
        refine hIH_run.conseq le_rfl ?_
        rintro w ⟨ok2, h'⟩ c2 ⟨c2_0, ⟨j1, j2, jll, jlr, j3, j4, j5, jU, jsm, jres⟩, _, rfl⟩ _
        unfold FillPostHT; dsimp only at j1 j2 jll jlr j3 j4 j5 jres ⊢
        refine ⟨j1, j2, jll, jlr, by omega, by omega, by simp [ExecCost.add]; omega, jU, hIv.mem.trans jsm, ?_⟩
        cases ok2 with
        | false =>
          simp only [Bool.false_eq_true, if_false] at jres ⊢
          exact ⟨jres.1, jres.2.1, by simp only [ExecCost.add, Nat.zero_add, Nat.add_zero] at *; omega,
            by simp only [ExecCost.add, Nat.zero_add, Nat.add_zero, Nat.mul_add] at *; omega⟩
        | true =>
          simp only [if_true] at jres ⊢
          exact ⟨hIv.trans jres.1, jres.2.1, jres.2.2.1, jres.2.2.2.1, jres.2.2.2.2.1,
            by simp only [ExecCost.add, Nat.zero_add, Nat.add_zero] at *; omega,
            by simp only [ExecCost.add, Nat.zero_add, Nat.add_zero, Nat.mul_add] at *; omega⟩
    · -- Right child (`h.s % 2 = 1`)
      have e0 : h.s % 2 = 1 := by omega
      have e1 : (h.s + 1) % 2 = 0 := by omega
      rw [e0] at hA2
      simp only [e0, one_ne_zero, if_false]
      have hG := SimRun.steps_then (st1.trans st2)
        (hR t2 h.r p2 hE2 hU2 hA2 (LazyAt.frameZ hT fr (by omega) (fun _ _ _ _ _ => hm12 _) zr) H.er)
      refine simRun_bind_dyn hG (by omega) ?_
      rintro u ⟨ok, r'⟩ c1 ⟨c1_0, ⟨hr_ev, hr_ws, hr_wc, hr_bl, hUu, hsm_2u, hres⟩, _, rfl⟩ hc1s
      dsimp only at hr_ev hr_ws hr_wc hr_bl hres ⊢
      have hsm_su : SafeMemOut (RetryWr T) s u := (safeMemOut_of_eq hm12 hU.cb0).trans hsm_2u
      have hstR' := stStepHT_le hr_ev
      have hcyR' := stCycHT_le hr_ev
      cases ok with
      | false =>
        simp only [Bool.false_eq_true, if_false] at hres ⊢
        obtain ⟨pu, hlen', hcs, hcc⟩ := hres
        have hmaxR : exOverhead tr ≤ max (exOverhead tl) (exOverhead tr) := Nat.le_max_right _ _
        refine ⟨0, by simp only [ExecCost.add] at *; omega, ?_⟩
        refine (simRun_ret (false, { h with r := r' })).conseq le_rfl ?_
        rintro v y c2 ⟨rfl, rfl, rfl⟩ _
        unfold FillPostHT; dsimp only at *
        refine ⟨H.el, hr_ev, hll, by omega, by omega, by omega, by simp [ExecCost.add]; omega, hUu, hsm_su, ?_⟩
        simp only [Bool.false_eq_true, if_false]
        exact ⟨pu, hq, by simp only [ExecCost.add, Nat.zero_add, Nat.add_zero] at *; omega,
          by simp only [ExecCost.add, Nat.zero_add, Nat.add_zero] at *; omega⟩
      | true =>
        simp only [if_true] at hres ⊢
        obtain ⟨hIu0, hcs, hcc, st0, e, rfl, hlen0, hcap0, pu, hAu, hERu, hEOk, hZu⟩ := hres
        rw [← hlen0] at hAu hZu hcap0
        have hIu : HtInv T i s u := hI2.trans (hIu0.mono fun a ⟨j, hj1, hj2⟩ => ⟨j, Sub.upZ (e := 1) (by omega) hj1, hj2⟩)
        have nS : ∀ j, ¬Sub (2 * i + 1) j → 1 ≤ j → j < 2 * T.tip0 → ∀ a, Own T j a →
            u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun j hns hj1 hj2 a ho =>
          (hIu0.same.own hT hj2 ho (SubO.not hT (by omega) hj1 hj2 ho hns) (htight j hj2 a ho)).trans (hm12 _)
        have nI := nS i (fun h => by have := h.geZ; omega) i1 (by omega)
        have nO : ∀ j, Sub (2 * i) j → j < 2 * T.tip0 → ∀ a, Own T j a →
            u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun j hj =>
          nS j (fun h => Sub.neZ i1 hj h) ((by omega : 1 ≤ 2 * i).trans hj.geZ)
        have Yu : LazyAt T u tl (2 * i) h.l.es.length h.l := LazyAt.frameZ hT fl (by omega) nO zl
        obtain ⟨n2, hn2, hn2'⟩ : ∃ n2, u.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 n2 ∧ (i ≠ 1 → n2 = es.length) := by
          by_cases h1 : i = 1
          · exact ⟨(u.getMem (BitVec.ofNat 64 (Tab.sa i))).toNat, by simp, fun h => absurd h1 h⟩
          · exact ⟨es.length, (nI _ (Or.inl ⟨by omega, by omega⟩)).trans (z1 h1).cnt, fun _ => rfl⟩
        obtain ⟨v, kp, cp, hkp, hcp, stp, pv, hAv, hNv_c, hNv_d, hnp_v, hst_v, hWv, rp, mp⟩ :=
          nat_put_emu hT hno412 hF_tb pu hIu0.env i1 i2 (by rwa [e0])
            hERu.1 hERu.2.1 hERu.2.2.2.1 hERu.2.2.1 hERu.2.2.2.2.1 hERu.2.2.2.2.2
            (by rw [e0]; exact lt_of_lt_of_le hcap0 (cap_room hT fr (by omega)))
            (by rw [e0]; exact hZu.nodeZ (by omega))
            (by rw [e1, Nat.add_zero]; exact Yu.nodeZ (by omega)) hn2 ((nI _ (Or.inl ⟨by omega, by omega⟩)).trans z2) hhs_lt
        simp only [e0] at hNv_c mp
        rw [e1, Nat.add_zero] at hNv_d
        rw [e0, e1, Nat.add_zero] at hWv
        have hsm_uv : SafeMemOut (RetryWr T) u v := safeMemOut_of_memEq_retry hT hF_hi mp (fun rng hr => by
          have hM : MEMORY_BYTES = 2 ^ 24 := rfl; have hF := hT.F
          have heb := hT.eb (2 * i + 1) ⟨by omega, by omega⟩
          have hlb := hT.lb (2 * i + 1) ⟨by omega, by omega⟩
          have heb1 := heb.2.2.1; have hlb1 := hlb.2.2.1
          have hrm := lt_of_lt_of_le hcap0 (cap_room hT fr (by omega))
          have hhi_e : T.eb (2 * i + 1) + 24 * (st0.es.length + 1) ≤ RETRY_END := by
            have := htight (2 * i + 1) (by omega) (T.eb (2 * i + 1) + 24 * (st0.es.length + 1) - 1)
              (Or.inr ⟨⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩); omega
          have hhi_l : T.lb (2 * i + 1) + 8 * 2 ^ T.bt (2 * i + 1) ≤ RETRY_END := by
            have hpos : 0 < 2 ^ T.bt (2 * i + 1) := Nat.two_pow_pos _
            have := htight (2 * i + 1) (by omega) (T.lb (2 * i + 1) + 8 * 2 ^ T.bt (2 * i + 1) - 1)
              (Or.inr ⟨⟨by omega, by omega⟩, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩); omega
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl
          · exact ⟨(T.F + 112, T.F + 144), by simp [RetryWr], by omega, by omega⟩
          · exact ⟨(0x110000, RETRY_END), by simp [RetryWr], by omega, hhi_e⟩
          · exact ⟨(0x110000, RETRY_END), by simp [RetryWr], by omega, hhi_l⟩
          · exact ⟨(0x110000, RETRY_END), by simp [RetryWr], by unfold Tab.sa; omega, by unfold Tab.sa RETRY_END; omega⟩
          · exact ⟨(0x110000, RETRY_END), by simp [RetryWr], by unfold Tab.sa; omega, by unfold Tab.sa RETRY_END; omega⟩) hUu.cb0
        have hEv : Env T v := safeMemOut_retry_env hT hF_hi hF_tb hIu0.env
          (fun q hq => rp q (by revert hq; cases q <;> decide)) hsm_uv
        have hUv : U1HostInv v := hUu.keep hsm_uv.2.1 hsm_uv.2.2
        have hSS_uv : SameSafe T (fun a => (Own T (2 * i + 1) a ∧ ¬(Tab.sa (2 * i + 1) + 8 ≤ a ∧ a < Tab.sa (2 * i + 1) + 32)) ∨
            (Tab.sa i + 8 ≤ a ∧ a < Tab.sa i + 32)) u v := fun a ha _ hscr hnp => by
          have hM : MEMORY_BYTES = 2 ^ 24 := rfl
          have hrm := lt_of_lt_of_le hcap0 (cap_room hT fr (by omega))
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
        have sP : ∀ j, j ≠ i → j ≠ 2 * i + 1 → 1 ≤ j → j < 2 * T.tip0 → ∀ a, Own T j a →
            v.getMem (BitVec.ofNat 64 a) = u.getMem (BitVec.ofNat 64 a) := fun j h1 h2 h3 h4 a ho =>
          hSS_uv.own hT h4 ho (by
            rintro (⟨h5, _⟩ | h5)
            · exact h2 (hT.sep j (2 * i + 1) a h3 h4 (by omega) (by omega) ho h5)
            · exact h1 (hT.sep j i a h3 h4 i1 (by omega) ho (Or.inl ⟨by omega, by omega⟩))) (htight j h4 a ho)
        have Lv : LazyAt T v tr (2 * i + 1) (st0.es.length + 1) (push e st0) :=
          lazy_push hT fr (by omega) hZu hEOk hcap0 hNv_c
            (fun a h1 h2 => hSS_uv.own hT (j := 2 * i + 1) (by omega) (Or.inl ⟨by omega, h2⟩) (by
              rintro (⟨_, h5⟩ | h5); exact h5 ⟨h1, h2⟩; unfold Tab.sa at h1 h2 h5; omega)
              (htight (2 * i + 1) (by omega) a (Or.inl ⟨by omega, h2⟩)))
            (fun j h1 h2 h3 => sP j (by have := h1.geZ; omega) h2 ((by omega : 1 ≤ 2 * i + 1).trans h1.geZ) h3)
        have Yv : LazyAt T v tl (2 * i) h.l.es.length h.l :=
          LazyAt.frameZ hT fl (by omega) (fun j h1 h2 => sP j (by have := h1.geZ; omega)
            (fun h3 => by subst h3; exact Sub.neZ i1 h1 (Sub.reflZ _))
            ((by omega : 1 ≤ 2 * i).trans h1.geZ) h2) Yu
        have Nv : i ≠ 1 → NodeL T v i rd es := fun h1 =>
          NodeL.frameW hT ⟨by omega, by omega⟩ (fun a ho hs' => (hSS_uv.own hT (by omega) ho (by
            rintro (⟨h5, _⟩ | h5)
            · have := hT.sep i (2 * i + 1) a i1 (by omega) (by omega) (by omega) ho h5; omega
            · exact hs' h5) (htight i (by omega) a ho)).trans (nI a ho)) (z1 h1)
        have hbt_eq : T.bt (2 * i + 1) = T.bt (2 * i) := by
          have := (hT.bt (2 * i) ⟨by omega, by omega⟩).2.1
          rwa [show (2 * i) ^^^ 1 = 2 * i + 1 by
            apply Nat.eq_of_testBit_eq; intro b; cases b <;> simp [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_succ]] at this
        have hQ_eq : WaitAt T v i (h.s + 1) (newP β h.l.es (push e st0).es h.s) := by
          rw [push_es, newP_eq _ _ _ _ (by rw [if_neg (by omega : h.s % 2 ≠ 0)]; simp; omega)]
          have hget : (st0.es ++ [e]).getD (h.s / 2) default = e := by
            rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega)]
            simp [show h.s / 2 - st0.es.length = 0 by omega]
          simp only [e0, Nat.one_ne_zero, if_false]
          rw [show min (h.s / 2 + 1) h.l.es.length = h.l.es.length by omega, hget, show h.s / 2 = st0.es.length by omega]
          simpa only [Nat.add_zero, Nat.zero_ne_one, if_false, hbt_eq, f4] using hWv
        have hIv : HtInv T i s v := hIu.trans ⟨hEv, hUv, hsm_uv, hSS_uv.mono (by
          rintro a (⟨h5, _⟩ | h5)
          · exact ⟨2 * i + 1, Sub.upZ (e := 1) (by omega) (Sub.reflZ _), by omega, h5⟩
          · exact ⟨i, Sub.reflZ _, by omega, Or.inl ⟨by omega, by omega⟩⟩)⟩
        have lp : (push e st0).es.length = st0.es.length + 1 := by rw [push_es, List.length_append]; rfl
        have hstR' := stStepHT_le hr_ev
        have hIH_run := SimRun.steps_then stp (hIH ⟨h.l, push e st0, h.s + 1, newP β h.l.es (push e st0).es h.s⟩ rfl
          v pv hEv hUv ⟨n2, hAv, hn2'⟩
          ⟨⟨Nv, hst_v, hQ_eq, fun y hy => by have := z4 y hy; dsimp only; rw [lp]; omega,
            fun y hy => (mem_newP hy).2,
            by rw [show min ((h.s + 1 + 1) / 2) h.l.es.length = h.l.es.length by omega]; exact Yv,
            by rw [show min ((h.s + 1) / 2) (push e st0).es.length = st0.es.length + 1 by omega]; exact Lv⟩,
           by dsimp only; omega, by dsimp only; omega, H.el, hr_ev⟩)
        refine ⟨kp + (trStepHT tl + trStepHT tr - (stStepHT h.l + stStepHT (push e st0)) + 8 + max (exOverhead tl) (exOverhead tr)),
          by simp [ExecCost.add]; omega, ?_⟩
        refine hIH_run.conseq le_rfl ?_
        rintro w ⟨ok2, h'⟩ c2 ⟨c2_0, ⟨j1, j2, jll, jlr, j3, j4, j5, jU, jsm, jres⟩, _, rfl⟩ _
        unfold FillPostHT; dsimp only at j1 j2 jll jlr j3 j4 j5 jres ⊢
        refine ⟨j1, j2, jll, jlr, by omega, by omega, by simp [ExecCost.add]; omega, jU, hIv.mem.trans jsm, ?_⟩
        cases ok2 with
        | false =>
          simp only [Bool.false_eq_true, if_false] at jres ⊢
          exact ⟨jres.1, jres.2.1, by simp only [ExecCost.add, Nat.zero_add, Nat.add_zero] at *; omega,
            by simp only [ExecCost.add, Nat.zero_add, Nat.add_zero, Nat.mul_add] at *; omega⟩
        | true =>
          simp only [if_true] at jres ⊢
          exact ⟨hIv.trans jres.1, jres.2.1, jres.2.2.1, jres.2.2.2.1, jres.2.2.2.2.1,
            by simp only [ExecCost.add, Nat.zero_add, Nat.add_zero] at *; omega,
            by simp only [ExecCost.add, Nat.zero_add, Nat.add_zero, Nat.mul_add] at *; omega⟩

/-- Full `fill_ht_emu` by induction on `fuel`. -/
theorem fill_ht_emu {T : Tab} {c : Ctx}
    (hT : TabOK T) (hno412 : T.tip0 ≠ 412) (hF_hi : VM_HI ≤ T.F) (hF_tb : T.F + 144 ≤ T.tb)
    (htight : ∀ j, j < 2 * T.tip0 → ∀ a, Own T j a → a < RETRY_END)
    {β n : Nat} {tl tr : Tr} {i k x rd : Nat} {es : List PEnt}
    (hF : Fits T c (.join β n tl tr) i k x)
    (hL : NextOKHT T c tl (2 * i) (k - 1) (2 * x))
    (hR : NextOKHT T c tr (2 * i + 1) (k - 1) (2 * x + 1)) :
    ∀ (fuel : Nat) (h : HalfP), tl.cap + tr.cap ≤ fuel + h.s → FillOKHT T c β n tl tr i k x rd es fuel h
  | 0, h, hs => by
    intro s hpc hE hU hA H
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
    refine fill_step_ht_emu hT hno412 hF_hi hF_tb htight hF hL hR 0 h (fun h' hs' s' _ _ _ _ H' => ?_) s hpc hE hU hA H
    have := Even.capZ H'.el; have := Even.capZ H'.er; have := H'.ll; have := H'.lr; omega
  | fuel + 1, h, hs =>
    fill_step_ht_emu hT hno412 hF_hi hF_tb htight hF hL hR fuel h fun h' hs' =>
      fill_ht_emu hT hno412 hF_hi hF_tb htight hF hL hR fuel h' (by omega)

/-- Join step `next_join_ht_emu` (`nat_chk_emu` + `fill_ht_emu` + `ht_join_emu`). -/
theorem next_join_ht_emu {T : Tab} {c : Ctx} (plain : Signer.Plain c)
    (hT : TabOK T) (hfew : T.few = false) (hno412 : T.tip0 ≠ 412)
    (hF_hi : VM_HI ≤ T.F) (hF_tb : T.F + 144 ≤ T.tb)
    (htight : ∀ j, j < 2 * T.tip0 → ∀ a, Own T j a → a < RETRY_END)
    {β n : Nat} {tl tr : Tr} {i k x : Nat}
    (hF : Fits T c (.join β n tl tr) i k x) (hi : 2 ≤ i)
    (hL : NextOKHT T c tl (2 * i) (k - 1) (2 * x))
    (hR : NextOKHT T c tr (2 * i + 1) (k - 1) (2 * x + 1)) :
    NextOKHT T c (.join β n tl tr) i k x := by
  intro s st hpc hE hU hA hZ hV
  cases st with
  | tip => exact hZ.elim
  | join es l r hs q =>
  have hF' := hF
  obtain ⟨_, f2, f3, _, _, fl, fr⟩ := hF
  obtain ⟨f3, f3'⟩ := f3 (by omega)
  obtain ⟨v1, v2, v3, v4, v5⟩ := hV
  have htip := hT.tip0
  have hNd : T.Nd i := ⟨hi, by omega⟩
  have hN := hZ.1 (by omega)
  have hlen16 : es.length < 2 ^ 16 := lt_of_le_of_lt hN.room (hT.cap i hNd).2.2
  obtain ⟨u1, k1, hk1, st1, hA1, p1, r1, m1⟩ := nat_chk_emu hT hno412 hpc hE hNd hA hN.cnt hlen16
  rw [if_neg (by omega : ¬T.tip0 ≤ i)] at p1
  have hE1 : Env T u1 := env_of_eq' hT hE (fun q hq => r1 q (by revert hq; cases q <;> decide)) m1
  have hU1 : U1HostInv u1 := u1HostInv_of_eq hU m1
  have hI1 : HtInv T i s u1 := HtInv.of_eq hE1 hU m1
  have hZ1 : LazyAt T u1 (.join β n tl tr) i es.length (.join es l r hs q) :=
    LazyAt.frameZ hT hF' (by omega) (fun _ _ _ _ _ => m1 _) hZ
  have hstL := stStepHT_le v4
  have hstR := stStepHT_le v5
  rw [nextP]
  by_cases hlt : es.length < n
  · rw [if_pos hlt]
    rw [if_neg (by omega : ¬T.cap i ≤ es.length)] at p1
    have hfill := SimRun.steps_then st1
      (fill_ht_emu hT hno412 hF_hi hF_tb htight hF' hL hR (rd := es.length) (es := es)
        (tl.cap + tr.cap) ⟨l, r, hs, q⟩ (by omega) u1 p1 hE1 hU1 ⟨_, hA1, fun _ => rfl⟩ ⟨hZ1, v2, v3, v4, v5⟩)
    have hle_fill : k1 + (trStepHT tl + trStepHT tr - (stStepHT l + stStepHT r) + 8 + max (exOverhead tl) (exOverhead tr)) ≤
        trStepHT (.join β n tl tr) - stStepHT (.join es l r hs q) + exOverhead (.join β n tl tr) := by
      simp only [trStepHT, stStepHT, exOverhead]
      have : (es.length + 1) * 180 ≤ n * 180 := Nat.mul_le_mul_right _ hlt
      omega
    refine simRun_bind_dyn hfill hle_fill ?_
    rintro u ⟨ok, h⟩ c1 ⟨c1_0, ⟨hel, her, hll', hlr', hws, hwc, hbl, hUu, hsm_1u, hres⟩, _, rfl⟩ hc1s
    dsimp only at hel her hll' hlr' hws hwc hbl hres ⊢
    have hsm_su : SafeMemOut (RetryWr T) s u := (safeMemOut_of_eq m1 hU.cb0).trans hsm_1u
    have hstL' := stStepHT_le hel
    have hstR' := stStepHT_le her
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, if_false] at hres ⊢
      obtain ⟨pu, _, hcs, hcc⟩ := hres
      refine ⟨0, ?_, ?_⟩
      · simp only [ExecCost.add, trStepHT, stStepHT, exOverhead] at *
        have : (es.length + 1) * 180 ≤ n * 180 := Nat.mul_le_mul_right _ hlt
        omega
      refine (simRun_ret (false, PSt.join es h.l h.r h.s h.q)).conseq le_rfl ?_
      rintro v y c2 ⟨rfl, rfl, rfl⟩ _
      refine ⟨⟨v1, hll', hlr', hel, her⟩, by simp [stStepHT]; omega, by simp [stCycHT]; omega,
        by simp [ExecCost.add, have']; omega, hUu, hsm_su, ?_⟩
      simp only [Bool.false_eq_true, if_false]
      exact ⟨pu, rfl, by simp [ExecCost.add, stStepHT, exOverhead]; omega, by simp [ExecCost.add, stCycHT, exOverhead]; omega⟩
    | true =>
      simp only [if_true] at hres
      obtain ⟨hIu0, hH, pu, hqne, ⟨n', hAu, hn'⟩, hcs, hcc⟩ := hres
      obtain rfl := hn' (by omega)
      have hIu : HtInv T i s u := hI1.trans hIu0
      obtain ⟨hl, hr, hs', hq⟩ := h
      cases hq with
      | nil => exact absurd rfl hqne
      | cons p q' =>
      dsimp only at hel her hll' hlr' hws hwc hbl hH hcs hcc ⊢
      obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := hH.lazy
      have n6 := z6.nodeZ (by omega)
      have n7 := z7.nodeZ (by omega)
      have zp := z5 p List.mem_cons_self
      have hhs'_lt : hs' < 2 ^ 64 := by
        have hM24 : MEMORY_BYTES = 2 ^ 24 := rfl
        have hll0 : hl.es.length = (hs' + 1) / 2 := hH.ll
        have hrm0 : hl.es.length ≤ T.room (2 * i) := n6.room
        have heb0 : T.eb (2 * i) + 24 * T.room (2 * i) ≤ srEntHi := (hT.eb (2 * i) ⟨by omega, by omega⟩).2.2.2
        have hse : srEntHi ≤ MEMORY_BYTES := by decide
        omega
      have hj := ht_join_emu plain hT hfew hF_hi hF_tb pu hIu0.env hUu hNd f2 hAu f3' z2 hhs'_lt z3
        n6.ents n7.ents n6.room n7.room zp.1 zp.2 (fun z hz => z5 z (List.mem_cons_of_mem _ hz))
      have hle_j : ((⟨k1, k1, 0, 0⟩ : ExecCost).add c1_0).steps + 87 ≤
          trStepHT (.join β n tl tr) - stStepHT (.join es l r hs q) + exOverhead (.join β n tl tr) := by
        simp only [ExecCost.add, trStepHT, stStepHT, exOverhead]
        have : (es.length + 1) * 180 ≤ n * 180 := Nat.mul_le_mul_right _ hlt
        have hstL'' : stStepHT hl ≤ trStepHT tl := stStepHT_le hel
        have hstR'' : stStepHT hr ≤ trStepHT tr := stStepHT_le her
        have hstL0 := stStepHT_le v4; have hstR0 := stStepHT_le v5
        omega
      refine ⟨87, hle_j, ?_⟩
      have hjm := hj.map fun e => (true, PSt.join (es ++ [e]) hl hr hs' q')
      simp only [map_eq_bind_pure_comp, Function.comp_def] at hjm
      refine hjm.conseq le_rfl ?_
      rintro w y c2 ⟨e, ⟨hcs2, hcc2, hbl2, pw, hEw, hUw, hAw, hERw, hli, hri, hWw, hsm_uw, hSS_uw⟩, rfl⟩ _
      have oth : ∀ j, j ≠ i → 1 ≤ j → j < 2 * T.tip0 → ∀ a, Own T j a →
          w.getMem (BitVec.ofNat 64 a) = u.getMem (BitVec.ofNat 64 a) := fun j h1 h2 h3 a ho =>
        hSS_uw.own hT h3 ho (fun h4 => h1 (hT.sep j i a h2 h3 (by omega) (by omega) ho (Or.inl ⟨by omega, by omega⟩)))
          (htight j h3 a ho)
      have hIw : HtInv T i s w := hIu.trans ⟨hEw, hUw, hsm_uw, hSS_uw.mono fun a ha => ⟨i, Sub.reflZ _, by omega, Or.inl ⟨by omega, by omega⟩⟩⟩
      refine ⟨⟨by simpa using hlt, hH.ll, hH.lr, hel, her⟩,
        by simp [stStepHT, List.length_append, List.length_singleton, Nat.add_mul]; omega,
        by simp [stCycHT, List.length_append, List.length_singleton, Nat.add_mul]; omega,
        by simp [ExecCost.add, hbl2, have']; omega, hUw, hIw.mem, ?_⟩
      simp only [if_true]
      refine ⟨hIw,
        by simp only [ExecCost.add, stStepHT, List.length_append, List.length_singleton, Nat.add_mul] at *; omega,
        by simp only [ExecCost.add, stCycHT, List.length_append, List.length_singleton, Nat.add_mul, hbl2, Nat.zero_add, Nat.mul_add, Nat.mul_one] at *; omega,
        .join es hl hr hs' q', e, rfl, rfl, hlt, pw, hAw, hERw, ⟨by rw [hli]; exact zp.1, by rw [hri]; exact zp.2⟩,
        ⟨fun h1 => NodeL.frameW hT hNd (fun a ho h2 => hSS_uw.own hT (by omega) ho (fun h3 => h2 ⟨by omega, h3.2⟩) (htight i (by omega) a ho)) (z1 h1),
         (hSS_uw.own hT (j := i) (by omega) (Or.inl ⟨by omega, by omega⟩) (by omega) (htight i (by omega) _ (Or.inl ⟨by omega, by omega⟩))).trans z2,
         hWw, z4, fun y hy => z5 y (List.mem_cons_of_mem _ hy),
         LazyAt.frameZ hT fl (by omega) (fun j h1 h2 => oth j (by have := h1.geZ; omega) (by have := h1.geZ; omega) h2) z6,
         LazyAt.frameZ hT fr (by omega) (fun j h1 h2 => oth j (by have := h1.geZ; omega) (by have := h1.geZ; omega) h2) z7⟩⟩
  · rw [if_neg hlt]
    rw [if_pos (by omega : T.cap i ≤ es.length)] at p1
    refine (SimRun.of_steps_val (false, PSt.join es l r hs q) st1).conseq (by simp [exOverhead]; omega) ?_
    rintro t y c ⟨rfl, rfl, rfl⟩ _
    refine ⟨⟨v1, v2, v3, v4, v5⟩, le_rfl, le_rfl, by simp, hU1, safeMemOut_of_eq m1 hU.cb0, ?_⟩
    simp only [Bool.false_eq_true, if_false]
    exact ⟨p1, trivial, by simp [exOverhead]; omega, by simp [exOverhead]; omega⟩

/-- Recursive `next_ht_emu` for any subtree `t` below the root (`2 ≤ i`). -/
theorem next_ht_emu {T : Tab} {c : Ctx} (plain : Signer.Plain c)
    (hT : TabOK T) (hfew : T.few = false) (hno412 : T.tip0 ≠ 412)
    (hF_hi : VM_HI ≤ T.F) (hF_tb : T.F + 144 ≤ T.tb)
    (htight : ∀ j, j < 2 * T.tip0 → ∀ a, Own T j a → a < RETRY_END)
    (hM : TabM M_vm T) :
    ∀ (t : Tr) (i k x : Nat), Fits T c t i k x → 2 ≤ i → NextOKHT T c t i k x
  | .tip _, _, _, _, hF, _ => next_tip_ht_emu plain hT hno412 hF_hi hF_tb htight hM hF
  | .join _ _ tl tr, _, _, _, hF, hi =>
    next_join_ht_emu plain hT hfew hno412 hF_hi hF_tb htight hF hi
      (next_ht_emu plain hT hfew hno412 hF_hi hF_tb htight hM tl _ _ _ hF.2.2.2.2.2.1 (by omega))
      (next_ht_emu plain hT hfew hno412 hF_hi hF_tb htight hM tr _ _ _ hF.2.2.2.2.2.2 (by omega))

/-! ### 3. Top-level HT retry loop (`try_ht_emu`) & `top_ms_search_u : SgTreeHyb.MsUTop msSU msKU` -/

/-- Host step budget for `try_ht_emu`. -/
def tryS_ht (T : Tab) (tl tr : Tr) (l r : PSt) (f n j : Nat) : Nat :=
  (trStepHT tl + trStepHT tr - (stStepHT l + stStepHT r)) +
  430 * f + 38 * n + cWdHyb * (j + 1) +
  (38 * tl.cap + 8 + max (exOverhead tl) (exOverhead tr) + max (21 * 21 + htK_hit T) (21 * 17))

/-- Host own-cycle budget for `try_ht_emu`. -/
def tryC_ht (T : Tab) (tl tr : Tr) (l r : PSt) (f n j : Nat) : Nat :=
  (trCycHT tl + trCycHT tr - (stCycHT l + stCycHT r)) +
  408 * f + 55 * n + cWdHyb * (j + 1) +
  (8 + max (exOverhead tl) (exOverhead tr) + max (900 + htC_hit T) (395 + 20 * 17 + 17))

/-- Postcondition of `try_ht_emu` upon returning to `SG_PC_NAT_RET`. -/
def TryPostHT (T : Tab) (U : Up) (tl tr : Tr) (l r : PSt) (C_own n : Nat) (s t : MachineState)
    (y : Option ((VT × VT) × BitVec 256)) (c : ExecCost) : Prop :=
  t.pc = SG_PC_NAT_RET ∧
  t.getReg .x8 = 0xfce000#64 ∧ t.getReg .x9 = SG_VM_REGS ∧ t.getReg .x20 = SG_PC_S4_BASE ∧
  HostVmKeep s t ∧ t.getMem SG_CB_REGS = 0#64 ∧
  SafeMemOut (RU T) s t ∧
  c.cycles ≤ C_own + ORACLE_QUERY_RISCV_CYCLES * c.blocks ∧
  c.blocks + have' l + have' r ≤ most tl + most tr + n ∧
  match y with
  | none => t.getReg .x10 = 0#64
  | some ((t1, t2), ans) =>
      t.getReg .x10 = 1#64 ∧ FitPair (.join 0 0 tl tr) (t1, t2) ∧
      VTAt t (BitVec.ofNat 64 T.hp) t1 2 ∧ VTAt t (BitVec.ofNat 64 T.hp) t2 3 ∧
      ∃ ds', decodeHWotsTarget U.y U.cr ans = some ds' ∧ WDigs t ds' (htL U.y)

theorem try_ht_emu {T : Tab} {U : Up} {c : Ctx} {β N k : Nat} {tl tr : Tr}
    (J : GJ T U c β N k tl tr) (plain : Signer.Plain c)
    (hfew : T.few = false) (hno412 : T.tip0 ≠ 412)
    (hF_hi : VM_HI + 48 ≤ T.F) (hM : TabM M_vm T) :
    ∀ (f n j : Nat) (h : HalfP) (s : MachineState),
      s.pc = nuP 26 → Env T s → U1HostInv s → AtJ T s 1 0 →
      HalfOK T β N tl tr 1 0 [] h s → h.q = [] → UAt T U n j s →
      s.getMem (BitVec.ofNat 64 T.F) = SG_CB_EXIT_PC →
      Wf tl h.l → Wf tr h.r → 1 ≤ n → n < 2 ^ 32 → j < 2 ^ 32 → tl.cap + tr.cap < f + h.s →
      SimRun emuSignImage s (tryP c (accU (skipOK U.y) U.y U.cr) β tl tr k f n j h)
        (tryS_ht T tl tr h.l h.r f n j)
        (TryPostHT T U tl tr h.l h.r (tryC_ht T tl tr h.l h.r f n j) n s)
  | 0, n, j, h, s, _, _, _, _, H, _, _, _, _, _, _, _, _, hf => by
    have := H.ll; have := H.lr; have := Even.capZ H.el; have := Even.capZ H.er; omega
  | f + 1, n, j, h, s, hpc, hE, hU, hA, H, hq, hu, hFexit, wl, wr, n1, n2, j2, hf => by
    have hT := J.g.ok
    have hF_hi0 : VM_HI ≤ T.F := by omega
    have hF_tb : T.F + 144 ≤ T.tb := J.g.tb
    have hF_safe : T.F + 144 ≤ VM_LO ∨ VM_HI ≤ T.F := Or.inr hF_hi0
    have htb_safe : T.tb + 32 ≤ VM_LO ∨ VM_HI ≤ T.tb := Or.inr (by omega)
    have hB : UB = 0x4900 := rfl
    have hM24 : MEMORY_BYTES = 2 ^ 24 := rfl
    have hF' := hT.F
    have fc : tl.cap = tr.cap := J.f.2.2.2.2.1
    have fl := J.f.2.2.2.2.2.1
    have fr := J.f.2.2.2.2.2.2
    have hL := next_ht_emu plain hT hfew hno412 hF_hi0 hF_tb J.tight hM tl _ _ _ fl (by decide)
    have hR := next_ht_emu plain hT hfew hno412 hF_hi0 hF_tb J.tight hM tr _ _ _ fr (by decide)
    have hfill := fill_ht_emu hT hno412 hF_hi0 hF_tb J.tight J.f hL hR (rd := 0) (es := [])
      (tl.cap + tr.cap) h (by omega) s hpc hE hU hA H
    have hwf := fill_wf (b := β) (next_wf c plain tl (k - 1) 0) (next_wf c plain tr (k - 1) 1)
      (tl.cap + tr.cap) h h ⟨wl, wr, le_rfl, le_rfl, by simp [hq]⟩
    have hadv := fill_advance (β := β) (nl := nextP c tl (k - 1) 0) (nr := nextP c tr (k - 1) 1) (tl.cap + tr.cap) h
    have hfill' := (hfill.inv hwf).inv hadv
    rw [tryP]
    refine simRun_bind_dyn hfill' (by unfold tryS_ht; omega) ?_
    rintro s1 ⟨ok, h'⟩ c1 ⟨⟨⟨hel', her', _, _, hws', hwc', hbl', hU1, hsm1, hres⟩, hwf'⟩, hadv'⟩ hc1s
    dsimp only at hel' her' hws' hwc' hbl' hres hwf' hadv' ⊢
    have hstL' := stStepHT_le hel'; have hstR' := stStepHT_le her'
    have hcyL' := stCycHT_le hel'; have hcyR' := stCycHT_le her'
    have hmL' := Even.mostZ hel'; have hmR' := Even.mostZ her'
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, if_false] at hres ⊢
      obtain ⟨p1, _, hcs1, hcc1⟩ := hres
      obtain ⟨t_f, stf, ptf, r10f, r8f, r9f, r20f, mf⟩ := nat_fail_emu s1 p1
      rw [hU1.vmRegs] at r9f; rw [hU1.s4Base] at r20f
      refine ⟨6, by unfold tryS_ht; omega, ?_⟩
      refine (SimRun.of_steps_val (none : Option ((VT × VT) × BitVec 256)) stf).conseq le_rfl ?_
      rintro v y c2 ⟨rfl, rfl, rfl⟩ _
      have hsm_fin : SafeMemOut (RU T) s v :=
        (safeMemOut_retry_ru hsm1).trans (safeMemOut_of_eq mf hU1.cb0)
      refine ⟨ptf, r8f, r9f, r20f, hsm_fin.2.1, hsm_fin.2.2, hsm_fin,
        by unfold tryC_ht; simp [ExecCost.add]; omega,
        by simp [ExecCost.add]; omega, r10f⟩
    | true =>
      simp only [if_true] at hres ⊢
      obtain ⟨hI1, hH1, p1, hqne, hA1, hcs1, hcc1⟩ := hres
      have hFexit1 : s1.getMem (BitVec.ofNat 64 T.F) = SG_CB_EXIT_PC :=
        (safeMemOut_retry_keep hT hF_hi0 hsm1 T.F (by omega)).trans hFexit
      have hu1 : UAt T U n j s1 :=
        ⟨safeMemOut_retry_fix J.g hF_hi0 hsm1 hu.fix,
         (safeMemOut_retry_keep hT hF_hi0 hsm1 _ (by omega)).trans hu.n,
         (safeMemOut_retry_keep hT hF_hi0 hsm1 _ (by omega)).trans hu.j,
         (safeMemOut_retry_keep hT hF_hi0 hsm1 _ (by omega)).trans hu.w,
         (safeMemOut_retry_keep hT hF_hi0 hsm1 _ (by omega)).trans hu.tb⟩
      have hqlen : h'.q.length ≤ tl.cap := wait_len hH1.lazy.2.2.1 fun p hp => by
        have := hH1.lazy.2.2.2.2.1 p hp; have := Even.capZ hel'; have := Even.capZ her'; omega
      have hs'_gt := hadv'.2 hq hqne
      obtain ⟨n1', hA1', _⟩ := hA1
      obtain ⟨e0, ps, hw0, hw1, hw2, hw3⟩ := hH1.lazy.2.2.1
      cases ps with
      | nil => exact absurd hw0 hqne
      | cons y0 ps' =>
      have hhs1_lt : h'.s < 2 ^ 64 := by
        have hrm := (hH1.lazy.2.2.2.2.2.1.nodeZ (by decide)).room
        have hcp := (hT.cap 2 ⟨by decide, by have := J.h4; omega⟩).2.2
        have hll1 := hH1.ll
        change h'.l.es.length ≤ T.room 2 at hrm
        omega
      have hy0_lt : y0 + 1 < 2 ^ 64 := by
        have hmem := hH1.lazy.2.2.2.2.1 (prU h'.s e0 y0) (by rw [hw0]; exact List.mem_cons_self)
        have hcL := Even.capZ hel'; have hcR := Even.capZ her'
        have hrl : tl.cap ≤ T.room 2 := cap_room hT fl (by decide)
        have hrr : tr.cap ≤ T.room 3 := cap_room hT fr (by decide)
        have hcp2 := (hT.cap 2 ⟨by decide, by have := J.h4; omega⟩).2.2
        have hcp3 := (hT.cap 3 ⟨by decide, by have := J.h4; omega⟩).2.2
        unfold prU at hmem; split_ifs at hmem <;> omega
      obtain ⟨s2, kp, hkp, stp, p2, firstReg, _, parityReg, hA2, rp, mp⟩ :=
        nat_pop_emu hT p1 le_rfl (by have := J.h4; omega) hA1' hH1.lazy.2.1 hhs1_lt hw1 hw2 hy0_lt
      rw [if_pos rfl] at p2
      have offerInputs : OfferInputs s2 h'.s := by
        refine ⟨parityReg, ?_⟩
        intro hodd
        rw [mp, hw1, firstReg]
        simp [prU, hodd]
      have hE2 : Env T s2 := env_of_eq' hT hI1.env (fun q hq => rp q (by revert hq; cases q <;> decide)) mp
      have hU2 : U1HostInv s2 := u1HostInv_of_eq hU1 mp
      have hH2 : HalfOK T β N tl tr 1 0 [] h' s2 :=
        ⟨LazyAt.frameZ hT J.f le_rfl (fun _ _ _ _ _ => mp _) hH1.lazy, hH1.ll, hH1.lr, hel', her'⟩
      have hu2 : UAt T U n j s2 :=
        ⟨fixK J.g (fun _ _ => mp _) hu1.fix, (mp _).trans hu1.n, (mp _).trans hu1.j,
         (mp _).trans hu1.w, (mp _).trans hu1.tb⟩
      have hFexit2 : s2.getMem (BitVec.ofNat 64 T.F) = SG_CB_EXIT_PC := (mp _).trans hFexit1
      -- Invoke native `u1_offers_emu` with `accExit_ht_hyb` and `failS_cold`
      have hHit_u1 : ∀ (p : Nat × Nat) (a : BitVec 256) (ds : List Nat) (g_hit : MachineState),
          p ∈ h'.q → decodeHWotsTarget U.y U.cr a = some ds → skipOK U.y ds = true →
          g_hit.pc = ad SG_PC_ms_search 69 → Env T g_hit →
          LazyAt T g_hit (.join β N tl tr) 1 0 (.join [] h'.l h'.r h'.s h'.q) →
          ub g_hit 144 = 1#64 →
          g_hit.getMem (BitVec.ofNat 64 (T.F + 104)) = BitVec.ofNat 64 T.tb →
          g_hit.getReg .x9 = BitVec.ofNat 64 T.tb →
          g_hit.getMem (BitVec.ofNat 64 (T.hp + 88)) = BitVec.ofNat 64 p.1 →
          g_hit.getMem (BitVec.ofNat 64 (T.hp + 120)) = BitVec.ofNat 64 p.2 →
          WDigs g_hit ds (htL U.y) →
          (∀ w : Word, SafeWord w → (∀ rng ∈ u1R T, w.toNat < rng.1 ∨ rng.2 ≤ w.toNat) → g_hit.getMem w = s2.getMem w) →
          HybRunAt SG_CB_REGS g_hit (pure ()) (htK_hit T) (fun g_end _ c_hit =>
            c_hit.cycles ≤ htC_hit T ∧ c_hit.blocks = 0 ∧ c_hit.calls = 0 ∧
            g_end.pc = SG_CB_EXIT_PC ∧
            (∀ w : Word, SafeWord w → (∀ rng ∈ RU T, w.toNat < rng.1 ∨ rng.2 ≤ w.toNat) → g_end.getMem w = s2.getMem w) ∧
            match (if h'.l.twins || h'.r.twins then none else some ((h'.l.pick p.1, h'.r.pick p.2), a)) with
            | none => g_end.getReg .x10 = 0#64
            | some ((t1, t2), ans) =>
                g_end.getReg .x10 = 1#64 ∧ FitPair (.join 0 0 tl tr) (t1, t2) ∧
                VTAt g_end (BitVec.ofNat 64 T.hp) t1 2 ∧ VTAt g_end (BitVec.ofNat 64 T.hp) t2 3 ∧
                ∃ ds', decodeHWotsTarget U.y U.cr ans = some ds' ∧ WDigs g_end ds' (htL U.y)) := by
        intro p a ds g_hit hp hdec _ hpc_h hE_h hL_h hw_h htb_h h9_h hw1_h hw2_h hwd_h hmem_h
        have hF_gh : g_hit.getMem (BitVec.ofNat 64 T.F) = SG_CB_EXIT_PC := by
          have hsw : SafeWord (BitVec.ofNat 64 T.F) := Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
          exact (hmem_h _ hsw (by
            rw [bv_ofNat_toNat_of_lt (by omega)]
            have hE0 : 0x200000 ≤ RETRY_END := by decide
            have hs1 : Tab.sa 1 = 0x110020 := rfl
            have hnums := J.g.nums; have hGF := J.g.F
            simp only [u1R, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)).trans hFexit2
        have hacc := accExit_ht_hyb J hfew hM hF_safe htb_safe hpc_h
          ⟨hE_h, htb_h, J.fl⟩ h9_h hL_h hel' her' hwf'.l hwf'.r hp hw_h hw1_h hw2_h hdec hwd_h
        refine hacc.conseq le_rfl fun g_end _ ch ⟨hcy, hbl, hcl, hpc_e, _, hmem_e, hres_e⟩ _ => ?_
        have hpc_exit : g_end.pc = SG_CB_EXIT_PC := hpc_e.trans (by rw [hF_gh]; decide)
        have hmem_s2 : ∀ w : Word, SafeWord w → (∀ rng ∈ RU T, w.toNat < rng.1 ∨ rng.2 ≤ w.toNat) → g_end.getMem w = s2.getMem w :=
          fun w hw ho => (hmem_e w ho).trans (hmem_h w hw (fun rng hr => by
            have hE0 : 0x200000 ≤ RETRY_END := by decide
            have hs1 : Tab.sa 1 = 0x110020 := rfl
            have h4 := J.h4
            simp only [u1R, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · have := ho (UB, UB + 0xb8) (by simp [RU]); dsimp only at this ⊢; omega
            · have := ho (UB, UB + 0xb8) (by simp [RU]); dsimp only at this ⊢; omega
            · have := ho (UB, UB + 0xb8) (by simp [RU]); dsimp only at this ⊢; omega
            · exact ho (0x1260, 0x1310) (by simp [RU])
            · have := ho (0x110000, RETRY_END) (by simp [RU]); dsimp only at this ⊢; omega
            · have := ho (T.hp + 64, T.hp + 64 * T.tip0) (by simp [RU]); dsimp only at this ⊢; omega
            · have := ho (T.hp + 64, T.hp + 64 * T.tip0) (by simp [RU]); dsimp only at this ⊢; omega
            · exact ho (T.F - 48, T.F) (by simp [RU])
            · have := ho (T.F + 112, T.F + 144) (by simp [RU]); dsimp only at this ⊢; omega))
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
            have hnums := J.g.nums; have hGF := J.g.F
            simp only [u1R, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)).trans hFexit2
        obtain ⟨g_end, st_f, pc_f, _, x10_f, m_f⟩ :=
          failS_cold hF'.1 (by omega) hF_safe hpc_f hsp_f
        exact ⟨g_end, 17, 17, le_rfl, le_rfl, st_f, pc_f.trans (by rw [hF_gf]; decide), x10_f, m_f⟩
      have hu1_run := SimRun.steps_then stp
        (u1_offers_emu J.g hF_hi p2 hU2 offerInputs J.f.sits J.ask hE2 ⟨n1', hA2, fun h => absurd rfl h⟩
          hH2 hqne hu2 n1 n2 j2 hHit_u1 hFail_u1)
      have hsm_s2 : SafeMemOut (RU T) s s2 := (safeMemOut_retry_ru hsm1).trans (safeMemOut_of_eq mp hU1.cb0)
      have hstep_u1_le : c1.steps + (kp + (410 + 38 * h'.q.length + cWdHyb * (j + 1) + max (21 * 21 + htK_hit T) (21 * 17))) ≤
          tryS_ht T tl tr h.l h.r (f + 1) n j := by
        unfold tryS_ht
        have : 38 * h'.q.length ≤ 38 * tl.cap := Nat.mul_le_mul_left 38 hqlen
        omega
      refine ⟨tryS_ht T tl tr h.l h.r (f + 1) n j - c1.steps, by omega, ?_⟩
      refine simRun_bind_dyn hu1_run (by omega) ?_
      rintro s3 y c2 ⟨c2_0, ⟨hbl2, hca2, hvm2, hcb2, hrest2⟩, _, rfl⟩ hc2s
      rcases y with (_ | ⟨p', a⟩) | ⟨n', j'⟩
      · -- Exhausted (`.inl none`): already at `SG_PC_NAT_RET`
        obtain ⟨p3, r10_3, r8_3, r9_3, r20_3, hsm_23, hcy2⟩ := hrest2
        refine ⟨0, by omega, ?_⟩
        refine (simRun_ret (none : Option ((VT × VT) × BitVec 256))).conseq le_rfl ?_
        rintro v r c3 ⟨rfl, rfl, rfl⟩ _
        have hsm_all : SafeMemOut (RU T) s v := hsm_s2.trans (safeMemOut_u1R_ru J.h4 hsm_23)
        refine ⟨p3, r8_3, r9_3, r20_3, hsm_all.2.1, hsm_all.2.2, hsm_all,
          by unfold tryC_ht; simp only [ExecCost.add, hbl2, Nat.mul_add, Nat.zero_add, Nat.add_zero] at *; omega,
          by simp only [ExecCost.add, hbl2] at *; omega, r10_3⟩
      · -- Accepted (`.inl (some (p', a))`): already at `SG_PC_NAT_RET`
        obtain ⟨p3, r8_3, r9_3, r20_3, ⟨g_end, ⟨hmem_g, hres_g⟩, r10_3, hsafe_3⟩, hcy2⟩ := hrest2
        refine ⟨0, by omega, ?_⟩
        refine (simRun_ret (if h'.l.twins || h'.r.twins then none else some ((h'.l.pick p'.1, h'.r.pick p'.2), a))).conseq le_rfl ?_
        rintro v r c3 ⟨rfl, rfl, rfl⟩ _
        have hsm_23 : SafeMemOut (RU T) s2 v :=
          ⟨fun w hw ho => (hsafe_3 w hw).trans (hmem_g w hw ho), hvm2, hcb2⟩
        have hsm_all : SafeMemOut (RU T) s v := hsm_s2.trans hsm_23
        refine ⟨p3, r8_3, r9_3, r20_3, hsm_all.2.1, hsm_all.2.2, hsm_all,
          by unfold tryC_ht; simp only [ExecCost.add, hbl2, Nat.mul_add, Nat.zero_add, Nat.add_zero] at *; omega,
          by simp only [ExecCost.add, hbl2] at *; omega, ?_⟩
        cases htw : (h'.l.twins || h'.r.twins) with
        | true => rw [htw] at hres_g; simp only [ite_true]; exact r10_3.trans hres_g
        | false =>
          rw [htw] at hres_g; simp only [Bool.false_eq_true, ite_false] at hres_g ⊢
          obtain ⟨gx10, gfit, gvt1, gvt2, ds', hdec', gwd⟩ := hres_g
          exact ⟨r10_3.trans gx10, gfit,
            vtAt_safe_lift_sits hT hsafe_3 J.f.sits.2.2.2.2.2.1 gfit.1 gvt1,
            vtAt_safe_lift_sits hT hsafe_3 J.f.sits.2.2.2.2.2.2 gfit.2 gvt2,
            ds', hdec', wdigs_safe_lift J.g.up.y.2 hsafe_3 gwd⟩
      · -- Continue (`.inr (n', j')`): recurse on `try_ht_emu`!
        obtain ⟨p3, hU3, _, hsm_23, hE3, hA3, hH3, hu3, hn1', hnc, hclen, hjj', hst2, hcy2⟩ := hrest2
        have hFexit3 : s3.getMem (BitVec.ofNat 64 T.F) = SG_CB_EXIT_PC := by
          have hsw : SafeWord (BitVec.ofNat 64 T.F) := Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
          exact (hsm_23.1 _ hsw (by
            rw [bv_ofNat_toNat_of_lt (by omega)]
            have hE0 : 0x200000 ≤ RETRY_END := by decide
            have hs1 : Tab.sa 1 = 0x110020 := rfl
            have hnums := J.g.nums; have hGF := J.g.F
            simp only [u1R, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)).trans hFexit2
        have hrec := try_ht_emu J plain hfew hno412 hF_hi hM f n' j' { h' with q := [] } s3
          p3 hE3 hU3 hA3 hH3 rfl hu3 hFexit3 hwf'.l hwf'.r hn1' (by omega) (by omega) (by dsimp only; omega)
        have hj_eq : cWdHyb * (j' + 1) + cWdHyb * (j - j') = cWdHyb * (j + 1) := by
          rw [← Nat.mul_add]; congr 1; omega
        have hrec_le : ((⟨kp, kp, 0, 0⟩ : ExecCost).add c2_0).steps + tryS_ht T tl tr h'.l h'.r f n' j' ≤
            tryS_ht T tl tr h.l h.r (f + 1) n j - c1.steps := by
          unfold tryS_ht; simp only [ExecCost.add] at *; omega
        refine ⟨tryS_ht T tl tr h'.l h'.r f n' j', hrec_le, ?_⟩
        refine hrec.conseq le_rfl ?_
        rintro v r c3 ⟨pv, r8v, r9v, r20v, hvm3, hcb3, hsm_3v, hcy3, hbl3, hres3⟩ _
        have hsm_all : SafeMemOut (RU T) s v := (hsm_s2.trans (safeMemOut_u1R_ru J.h4 hsm_23)).trans hsm_3v
        refine ⟨pv, r8v, r9v, r20v, hsm_all.2.1, hsm_all.2.2, hsm_all,
          by unfold tryC_ht at hcy3 ⊢; simp only [ExecCost.add, hbl2, Nat.mul_add, Nat.zero_add, Nat.add_zero] at *; omega,
          by simp only [ExecCost.add, hbl2] at *; omega, hres3⟩

/-- Concrete native+hybrid `ms_search` step budgets for HT trees `0, 1, 2`. -/
def msSU : Nat → Nat
  | 0 => 115_000_000
  | 1 => 115_000_000
  | 2 => 125_000_000
  | _ => 0

/-- Concrete native+hybrid `ms_search` own-cycle budgets for HT trees `0, 1, 2`. -/
def msKU : Nat → Nat
  | 0 => 112_990_000
  | 1 => 114_510_000
  | 2 => 120_260_000
  | _ => 0

def htStepBudget (l : Nat) : Nat :=
  match htShape l with
  | .join _ n tl tr =>
    42 + 245782 +
    (trStepHT tl + trStepHT tr + 430 * (tl.cap + tr.cap + 1) + 38 * n + cWdHyb * (SKIP_K + 1) +
      38 * tl.cap + 8 + max (exOverhead tl) (exOverhead tr) +
      max (21 * 21 + ((42 + 24 * (twCOf sCHyb (msT l 0 0 0 0#64 (TopE.htInputs [])) (2 * tip0 l - 2) 2 + 6 * tip0 l)) + 21 * (80 * tip0 l)) + 21 * 15) (21 * 17)) + 18
  | .tip _ => 0

def htCycBudget (l : Nat) : Nat :=
  match htShape l with
  | .join _ n tl tr =>
    42 + 245782 +
    (trCycHT tl + trCycHT tr + 408 * (tl.cap + tr.cap + 1) + 55 * n + cWdHyb * (SKIP_K + 1) +
      8 + max (exOverhead tl) (exOverhead tr) +
      max (900 + (357 + 21 * (twCOf sCHyb (msT l 0 0 0 0#64 (TopE.htInputs [])) (2 * tip0 l - 2) 2 + 86 * tip0 l))) (395 + 20 * 17 + 17))
  | .tip _ => 0

private theorem ht_room_emu (l : Nat) (hl : l < 3) :
    htStepBudget l ≤ msSU l ∧ htCycBudget l ≤ msKU l := by
  interval_cases l <;> decide +kernel

private theorem twCOf_sCHyb_msT_indep (l F tb hp : Nat) (x2 : Word) (inp : Inputs) :
    ∀ n i, twCOf sCHyb (msT l F tb hp x2 inp) n i = twCOf sCHyb (msT l 0 0 0 0#64 (TopE.htInputs [])) n i
  | 0, _ => rfl
  | n + 1, i => by
    rw [twCOf, twCOf, twCOf_sCHyb_msT_indep l F tb hp x2 inp n (i + 1)]
    rfl

/-- **Top-level native+hybrid `ms_search_u` spec for HT Trees `0, 1, 2`** (`SgTreeHyb.MsUTop msSU msKU`). -/
theorem top_ms_search_u : SgTreeHyb.MsUTop msSU msKU := by
  intro g l tree tr lf cr ends mu tab heap hpc hl htree htr hlf hcr hub hup htab htab8 hsp_tab htab_hi
    hheap hends hsp_ms hsp_vm ha0 ha1 ha2
  have hl4 : l < 4 := by omega
  have hl7 : l < 7 := by omega
  have h3 : l ≠ 3 := by omega
  have hy : l + 1 < 4 := by omega
  have hM24 : MEMORY_BYTES = 2 ^ 24 := rfl
  have hB : UB = 0x4900 := rfl
  have hsp_lt : (g.getReg .x2).toNat ≤ MEMORY_BYTES := hsp_ms.2.2
  have hF_hi : VM_HI + 48 ≤ (g.getReg .x2).toNat - 144 := by omega
  have hF_hi0 : VM_HI ≤ (g.getReg .x2).toNat - 144 := by omega
  have sf := hsp_ms
  unfold StackMS at sf
  have stack : StackMS g 144 := ⟨sf.1, by omega, sf.2.2⟩
  let T := msT l ((g.getReg .x2).toNat - 144) tab.toNat heap.toNat (BitVec.ofNat 64 tree) (TopE.htInputs ends)
  let U : Up := ⟨l + 1, tr, lf, cr, mu.toNat⟩
  let c := upCtx (htCtx l tree ends) (htHeight l) (l + 1) tr lf
  have hF_eq : T.F = (g.getReg .x2).toNat - 144 := rfl
  have htb_eq : T.tb = tab.toNat := rfl
  have htip_eq : T.tip0 = tip0 l := rfl
  have plain : Signer.Plain c := fun _ _ _ => rfl
  have few : T.few = false := by
    change (tN l 0 2 == 127) = false
    rw [(TopE.hdr_ht l hl4).1]; rfl
  have retry : T.tip0 ≠ 412 := fun h => h3 ((TopE.by_tip l hl7).1.mp h)
  obtain ⟨ok, P⟩ := TopE.ht_pre hl4 htab htab8 hsp_tab htab_hi (Or.inr hheap) hends stack ha0 ha1 ha2
  have facts : 4 ≤ tip0 l ∧ 0 < htHeight l ∧ 1 ≤ mTop l ∧ mTop l < 2 ^ 32 := by
    interval_cases l <;> decide
  have upok : UpOK U := by
    have := (TopE.ht_rows _ hy).2.1
    have := (numU hy).2.2.2.2.2.1
    exact ⟨⟨Nat.zero_le _, hy⟩, show lf < 4096 by omega, show cr < 2 ^ 64 by omega, hup.al, hup.hi⟩
  have fix_g : UFix U g := by
    have me : BitVec.ofNat 64 mu.toNat = mu := by simp
    refine ⟨hub.hdr, hub.tree, hub.z0, hub.z1, hub.carry, hub.row.trans me.symm, ?_, hup.dp⟩
    change MetaAt g (BitVec.ofNat 64 mu.toNat) (l + 1)
    rw [me]; exact hup.row
  obtain ⟨β, tl, tr', ht⟩ := htRoot hl
  have fits : Fits T (htCtx l tree ends) (htShape l) 1 (htHeight l) 0 := TopE.ht_fits hl4 hends.size
  rw [ht] at fits
  have J : GJ T U c β (mTop l) (htHeight l) tl tr' := by
    refine ⟨⟨ok, ⟨P.w0.2.1, P.w0.2.2⟩, upok, ?_, ?_, P.hi, ?_⟩, msT_lim hl7, facts.1,
      fitsUp facts.2.1 fits, fun v w => if_pos rfl, ?_, retry_tight h3 (msT_layout hl7)⟩
    · change MS_TAB_END + 48 ≤ (g.getReg .x2).toNat - 144; omega
    · change (g.getReg .x2).toNat - 144 + 144 ≤ mu.toNat; have := hup.lo; omega
    · change 0x5000 ≤ heap.toNat; rw [hheap]; decide
    · exact (flag_tab l hl7).trans (if_neg h3)
  have hM_vm : TabM M_vm T := tabM_vm (Or.inr (by omega)) (Or.inr (by have := J.g.tb; omega))
  have hroom := ht_room_emu l hl
  have htw_eq : twCOf sCHyb T (2 * T.tip0 - 2) 2 = twCOf sCHyb (msT l 0 0 0 0#64 (TopE.htInputs [])) (2 * tip0 l - 2) 2 :=
    twCOf_sCHyb_msT_indep l _ _ _ _ _ _ _
  have hbud_s : 42 + (245782 + tryS_ht T tl tr' (PSt.init tl) (PSt.init tr') (tl.cap + tr'.cap + 1) (mTop l) SKIP_K) + 18 ≤ msSU l := by
    have h1 := hroom.1; simp only [htStepBudget, ht] at h1
    simp only [tryS_ht, htK_hit, stStepHT_init, Nat.add_zero, Nat.sub_zero]
    rw [htw_eq, htip_eq]
    omega
  have hbud_c : 42 + 245782 + tryC_ht T tl tr' (PSt.init tl) (PSt.init tr') (tl.cap + tr'.cap + 1) (mTop l) SKIP_K ≤ msKU l := by
    have h2 := hroom.2; simp only [htCycBudget, ht] at h2
    simp only [tryC_ht, htC_hit, stCycHT_init, Nat.add_zero, Nat.sub_zero]
    rw [htw_eq, htip_eq]
    omega
  rw [ht]
  refine (TopRun.of_nat_sim_raw (idx := 222) (npc := NAT_PC_ms_search_u)
      (m := 245782 + tryS_ht T tl tr' (PSt.init tl) (PSt.init tr') (tl.cap + tr'.cap + 1) (mTop l) SKIP_K)
      (by rw [hpc]; decide) (by decide) (by decide) (by decide) ?_).conseq hbud_s (fun _ _ _ h _ => h)
  intro h0 h_nat hm0 hnpc hx1 hs0 hs1 hs2 hs4 hregs hmem
  have hnat_safe : ∀ a : Word, SafeWord a → h_nat.getMem a = g.getMem a := fun a hsa =>
    (hmem a).trans (hm0.memH a hsa)
  have hnat_uops : UopsAt h_nat := fun idx u hi hu => (hmem _).trans (hm0.uopsH idx u hi hu)
  have hnat_cb0 : h_nat.getMem SG_CB_REGS = 0#64 := (hmem _).trans hm0.cbZeroH
  have hnat_sp : h_nat.getReg .x2 = BitVec.ofNat 64 (T.F + 144) :=
    (hregs .x2 (by decide)).trans P.sp
  have hnat_a0 : h_nat.getReg .x10 = BitVec.ofNat 64 T.tb := (hregs .x10 (by decide)).trans P.a0
  have hnat_a1 : h_nat.getReg .x11 = BitVec.ofNat 64 T.hp := (hregs .x11 (by decide)).trans P.a1
  have hnat_a2 : h_nat.getReg .x12 = T.x2 := (hregs .x12 (by decide)).trans P.a2
  have hnat_tab : ∀ d < 2 + T.extra, ∀ k < 8, h_nat.getMem (BitVec.ofNat 64 (T.tb + 64 * d + 8 * k)) = T.w d k := fun d hd k hk => by
    have htb0 : T.tb + 64 * (2 + T.extra) ≤ MEMORY_BYTES := ok.tb.2
    have hFtb : T.F + 144 ≤ T.tb := J.g.tb
    have hsw : SafeWord (BitVec.ofNat 64 (T.tb + 64 * d + 8 * k)) :=
      Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    exact (hnat_safe _ hsw).trans (P.tab d hd k hk)
  have hnat_inp : Staged T h_nat := P.inp.frame ok fun a lo hi =>
    hnat_safe _ (Or.inl (by have := ok.stageSep; unfold VM_LO; rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
  -- 1. Run `nat_pro_emu` (245782 steps -> `nuP 26`)
  obtain ⟨h_pro, st_pro, p_pro, E_pro, A_pro, U_pro, Fexit_pro, tb_pro, z1_pro, z2_pro, ms_pro, mns_pro⟩ :=
    nat_pro_emu ok (by rw [hF_eq]; exact hF_hi0) J.g.tb J.fl hnpc hnat_uops hnat_cb0 hs1 hs4
      hnat_sp hnat_a0 hnat_a1 hnat_a2 P.w0 hnat_tab hnat_inp
  -- 2. Construct `HalfOK` and `UAt` at `h_pro`
  have L_pro : LazyAt T h_pro (.join β (mTop l) tl tr') 1 0 (PSt.init (.join β (mTop l) tl tr')) :=
    lazy_init ok P.cleared z1_pro (by
      change Zr h_pro 0x5b8000 (clearHi T)
      rw [clearHi, if_neg retry]; exact z2_pro) J.f le_rfl
  have H_pro : HalfOK T β (mTop l) tl tr' 1 0 [] ⟨PSt.init tl, PSt.init tr', 0, []⟩ h_pro :=
    ⟨L_pro, by simp [Z.init_es], by simp [Z.init_es], even_init tl, even_init tr'⟩
  have hpro_keep : ∀ n, (UB ≤ n ∧ n < UB + 152 ∨ 0x10000 ≤ n ∧ n < 0x110000 ∨ T.F + 144 ≤ n ∧ n < 2 ^ 24) →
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
  have hu_pro : UAt T U (mTop l) SKIP_K h_pro :=
    ⟨fixK J.g (fun n hn => hpro_keep n (by omega)) fix_g,
     (hpro_keep _ (by omega)).trans hub.offers,
     (hpro_keep _ (by omega)).trans hub.refused,
     (hpro_keep _ (by omega)).trans hub.state, tb_pro⟩
  -- 3. Run `try_ht_emu` from `h_pro` to `SG_PC_NAT_RET`
  have htry := try_ht_emu J plain few retry (by omega) hM_vm (tl.cap + tr'.cap + 1) (mTop l) SKIP_K
    ⟨PSt.init tl, PSt.init tr', 0, []⟩ h_pro p_pro E_pro U_pro A_pro H_pro rfl hu_pro Fexit_pro
    (wf_init tl) (wf_init tr') facts.2.2.1 facts.2.2.2 (by decide) (by dsimp only; omega)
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
        (uMem ++ [(heap.toNat + 64, heap.toNat + 64 * tip0 l), (MS_STATE, RETRY_END), stk g 192]) := by
      refine ⟨natPostGuest_pc g h_ret, fun r hr => ?_, fun a ha => ?_⟩
      · have hne : r ∉ natExitClob := fun h => hr (by revert h; cases r <;> decide)
        exact natPostGuest_getReg_keep hne
      · by_cases hsa : SafeWord a
        · rw [natPostGuest_getMem_safe hsa]
          have hF' : T.F % 8 = 0 ∧ 14495744 ≤ T.F ∧ T.F + 144 ≤ MEMORY_BYTES := ok.F
          have hhp_eq : T.hp = heap.toNat := rfl
          have hPsp : g.getReg .x2 = BitVec.ofNat 64 (T.F + 144) := P.sp
          have hsp_eq : (g.getReg .x2).toNat = T.F + 144 := by rw [hPsp, bv_ofNat_toNat_of_lt (by omega)]
          have hru : ∀ rng ∈ RU T, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := fun rng hr => by
            have h1 := ha (0x1000, 0x1060) (by simp [uMem])
            have h2 := ha (0x1260, 0x1310) (by simp [uMem])
            have h3 := ha (ADDR_UB, ADDR_UB + 0xb8) (by simp [uMem])
            have h4 := ha (heap.toNat + 64, heap.toNat + 64 * tip0 l) (by simp [uMem])
            have h5 := ha (MS_STATE, RETRY_END) (by simp [uMem])
            have h6 := ha (stk g 192) (by simp [uMem])
            simp only [stk, hsp_eq, ADDR_UB, MS_STATE] at h1 h2 h3 h4 h5 h6
            simp only [RU, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at * <;> omega
          have hpro_out : ∀ rng ∈ [(T.F, T.F + 112), (0x110000, 0x130000), (0x5b8000, 0x610000)],
              a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := fun rng hr => by
            have h5 := ha (MS_STATE, RETRY_END) (by simp [uMem])
            have h6 := ha (stk g 192) (by simp [uMem])
            simp only [stk, hsp_eq, MS_STATE] at h5 h6
            have hre : RETRY_END = 0x610000 := rfl
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl <;> dsimp only at * <;> omega
          rw [hsm_ret.1 a hsa hru, ms_pro a hsa hpro_out, hnat_safe a hsa]
        · exact natPostGuest_getMem_unsafe hsa
    have hcost : Cost ((ExecCost.mk ke ke 0 0).add (((⟨245782, 245782, 0, 0⟩ : ExecCost).add c0).add ⟨11, 11, 0, 0⟩)) (msKU l)
        (mTop l + (Tr.join β (mTop l) tl tr').lazyHard (fun _ => 1) (htHeight l)) := by
      refine ⟨?_, ?_⟩
      · simp only [ExecCost.add, Nat.zero_add, Nat.add_zero] at *; omega
      · rw [Tr.lazyHard, ← most_lazy, ← most_lazy]
        simp only [ExecCost.add, Nat.zero_add, Nat.add_zero, have_init] at hbl_ret ⊢
        omega
    refine ⟨hret_g, hcost, ?_⟩
    have hgx10 : (natPostGuest g h_ret).getReg .x10 = h_ret.getReg .x10 := natPostGuest_getReg_clob (by decide)
    have hgsafe : ∀ w : Word, SafeWord w → (natPostGuest g h_ret).getMem w = h_ret.getMem w :=
      fun w hw => natPostGuest_getMem_safe hw
    have eh : BitVec.ofNat 64 T.hp = heap := by change BitVec.ofNat 64 heap.toNat = heap; simp
    rcases y with _ | ⟨⟨t1, t2⟩, ans⟩
    · exact hgx10.trans hres_ret
    · obtain ⟨rx10, rfit, rvt1, rvt2, ds', hdec', rwd⟩ := hres_ret
      refine ⟨hgx10.trans rx10, ⟨rfit, ?_, ?_⟩, ?_⟩
      · rw [← eh]; exact vtAt_safe_lift_sits ok hgsafe J.f.sits.2.2.2.2.2.1 rfit.1 rvt1
      · rw [← eh]; exact vtAt_safe_lift_sits ok hgsafe J.f.sits.2.2.2.2.2.2 rfit.2 rvt2
      · rw [hdec']; exact wdigs_safe_lift hy hgsafe rwd

end ShrincsGolfCandidate.S2769.Machine.Sr.UO
