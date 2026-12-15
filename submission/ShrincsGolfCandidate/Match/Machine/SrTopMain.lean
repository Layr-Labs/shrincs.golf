-- PiHiker, modified 2026-12-15. Use the existing NodeL invariant to bound the high field before sorting.
-- Based on @rayonx PR 942 and PiHiker PR 940, Layr-Labs/shrincs.golf (Apache-2.0).
import ShrincsGolfCandidate.Match.Machine.SrGo
import ShrincsGolfCandidate.Match.Machine.SrRead

section E1SrTopRun

/-! # Tree search, part 6 (`SrTopRun.lean`): entry and clearing loops, the twin check, the chosen tree, the first pair below the root -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Top

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {M : MemPred} {image : Image} {b : Word} {T : Tab}

/-! ### Memory -/

/-- The word at the number `a`. -/
abbrev gm (s : MachineState) (a : Nat) : Word := s.getMem (BitVec.ofNat 64 a)

theorem out_at {rs : List (Nat × Nat)} {s t : MachineState} (h : MemEqOutside rs s t) {a : Nat} (ha : a ≤ MEMORY_BYTES) (hd : ∀ r ∈ rs, a < r.1 ∨ r.2 ≤ a) : gm t a = gm s a :=
  h _ fun r hr => by rw [tn ha]; exact hd r hr

/-- Writes at numbers. -/
theorem out_of {rs : List (Nat × Nat)} {s t : MachineState} {ws : List Nat} (h : ∀ a, (∀ w ∈ ws, a ≠ BitVec.ofNat 64 w) → t.getMem a = s.getMem a)
    (hw : ∀ w ∈ ws, w ≤ MEMORY_BYTES ∧ ∃ r ∈ rs, r.1 ≤ w ∧ w < r.2) : MemEqOutside rs s t := fun a ha => h a fun w hm e => by
  obtain ⟨h1, r, hr, h2, h3⟩ := hw w hm
  have := ha r hr
  rw [e, tn h1] at this
  omega

theorem out_sub {r₁ r₂ : List (Nat × Nat)} {s t : MachineState} (h : MemEqOutside r₁ s t) (hs : ∀ x ∈ r₁, ∃ y ∈ r₂, y.1 ≤ x.1 ∧ x.2 ≤ y.2) : MemEqOutside r₂ s t := fun a ha => h a fun x hx => by
  obtain ⟨y, hy, h1, h2⟩ := hs x hx
  have := ha y hy
  omega

/-! ### Clearing loops -/

/-- All words from `x` to `y` are 0. -/
def Zr (s : MachineState) (x y : Nat) : Prop := ∀ a, x ≤ a → a < y → a % 8 = 0 → gm s a = 0#64

theorem Zr.out {s t : MachineState} {x y : Nat} {rs : List (Nat × Nat)} (h : Zr s x y) (ho : MemEqOutside rs s t) (hy : y ≤ MEMORY_BYTES) (hd : ∀ r ∈ rs, y ≤ r.1 ∨ r.2 ≤ x) : Zr t x y :=
  fun a h1 h2 h3 => (out_at ho (by omega) fun r hr => by have := hd r hr; omega).trans (h a h1 h2 h3)

/-- **`ms_zstate`** (`MSteps`). -/
theorem z1SM (hc : CodeAt1 image b (CODE_ms_search.take 42)) (hlo : LoM M) : ∀ (m : Nat) {s : MachineState} {a : Nat}, s.pc = ad b 24 → s.getReg .x5 = BitVec.ofNat 64 a → s.getReg .x6 = BitVec.ofNat 64 (a + 8 * (m + 1)) →
    a % 8 = 0 → a + 8 * (m + 1) ≤ srTabHi → ∃ t, StpM M image b (3 * (m + 1)) 27 [.x5] s t ∧ Zr t a (a + 8 * (m + 1)) ∧ MemEqOutside [(a, a + 8 * (m + 1))] s t := by
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  intro m
  induction m with
  | zero =>
    intro s a hpc r5 r6 h8 hb
    obtain ⟨t, h, e5, m1⟩ := tZ1M (M := M) hc s hpc (by rw [r5]; exact okM_lo hlo h8 (by omega))
    rw [r5, r6, ad8, tn (by omega), if_neg (by omega)] at h
    rw [r5] at m1
    refine ⟨t, h, fun x h1 h2 h3 => ?_, out_of (ws := [a]) (fun x hx => by rw [m1, if_neg (hx _ (by simp))]) (by simp; omega)⟩
    obtain rfl : x = a := by omega
    show t.getMem _ = _
    rw [m1, if_pos rfl]
  | succ m ih =>
    intro s a hpc r5 r6 h8 hb
    obtain ⟨t, h, e5, m1⟩ := tZ1M (M := M) hc s hpc (by rw [r5]; exact okM_lo hlo h8 (by omega))
    rw [r5, r6, ad8, tn (by omega), tn (by omega), if_pos (by omega)] at h
    rw [r5] at m1 e5
    rw [ad8] at e5
    obtain ⟨u, h', w', o'⟩ := ih (a := a + 8) h.pc e5 (by rw [h.keep .x6, r6]; congr 1; ring) (by omega) (by omega)
    have o : MemEqOutside [(a, a + 8 * (m + 1 + 1))] s t := out_of (ws := [a]) (fun x hx => by rw [m1, if_neg (hx _ (by simp))]) (by simp; omega)
    refine ⟨u, by have := h.trans h' [.x5]; rwa [show 3 + 3 * (m + 1) = 3 * (m + 1 + 1) by ring] at this, fun x h1 h2 h3 => ?_, o.trans (out_sub o' (by simp; omega))⟩
    by_cases hx : x = a
    · rw [hx, out_at o' (by omega) (by simp)]; show t.getMem _ = _; rw [m1, if_pos rfl]
    · exact w' x (by omega) (by omega) h3

/-- **`ms_ztab`** (`MSteps`). -/
theorem z3SM (hc : CodeAt1 image b (CODE_ms_search.take 42)) (hlo : LoM M) : ∀ (m : Nat) {s : MachineState} {a : Nat}, s.pc = ad b 29 → s.getReg .x5 = BitVec.ofNat 64 a → s.getReg .x6 = BitVec.ofNat 64 (a + 64 * (m + 1)) →
    a % 8 = 0 → a + 64 * (m + 1) ≤ srTabHi → ∃ t, StpM M image b (10 * (m + 1)) 39 [.x5] s t ∧ Zr t a (a + 64 * (m + 1)) ∧ MemEqOutside [(a, a + 64 * (m + 1))] s t := by
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  have step : ∀ {s : MachineState} {a : Nat}, s.pc = ad b 29 → s.getReg .x5 = BitVec.ofNat 64 a → a % 8 = 0 → a + 64 ≤ srTabHi →
      ∃ t, StpM M image b 10 (if (BitVec.ofNat 64 (a + 64)).toNat < (s.getReg .x6).toNat then 29 else 39) [.x5] s t ∧ t.getReg .x5 = BitVec.ofNat 64 (a + 64) ∧ Zr t a (a + 64) ∧ MemEqOutside [(a, a + 64)] s t := by
    intro s a hpc r5 h8 hb
    obtain ⟨t, h, e5, m1⟩ := tZ3M (M := M) hc s hpc (by rw [r5]; exact okM_lo hlo h8 (by omega)) (by rw [r5, ad8]; exact okM_lo hlo (by omega) (by omega)) (by rw [r5, ad8]; exact okM_lo hlo (by omega) (by omega))
      (by rw [r5, ad8]; exact okM_lo hlo (by omega) (by omega)) (by rw [r5, ad8]; exact okM_lo hlo (by omega) (by omega)) (by rw [r5, ad8]; exact okM_lo hlo (by omega) (by omega))
      (by rw [r5, ad8]; exact okM_lo hlo (by omega) (by omega)) (by rw [r5, ad8]; exact okM_lo hlo (by omega) (by omega))
    simp only [r5, ad8] at h e5 m1
    refine ⟨t, h, e5, fun x h1 h2 h3 => ?_, out_of (ws := [a, a + 8, a + 16, a + 24, a + 32, a + 40, a + 48, a + 56]) (fun x hx => ?_) (by simp; omega)⟩
    · show t.getMem _ = _
      rw [m1]
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : x = a ∨ x = a + 8 ∨ x = a + 16 ∨ x = a + 24 ∨ x = a + 32 ∨ x = a + 40 ∨ x = a + 48 ∨ x = a + 56 := by omega
      all_goals simp
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx
      obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ := hx
      rw [m1, if_neg x7, if_neg x6, if_neg x5, if_neg x4, if_neg x3, if_neg x2, if_neg x1, if_neg x0]
  intro m
  induction m with
  | zero =>
    intro s a hpc r5 r6 h8 hb
    obtain ⟨t, h, -, z, o⟩ := step hpc r5 h8 (by omega)
    rw [r6, tn (by omega), if_neg (by omega)] at h
    exact ⟨t, h, z, o⟩
  | succ m ih =>
    intro s a hpc r5 r6 h8 hb
    obtain ⟨t, h, e5, z, o⟩ := step hpc r5 h8 (by omega)
    rw [r6, tn (by omega), tn (by omega), if_pos (by omega)] at h
    obtain ⟨u, h', w', o'⟩ := ih (a := a + 64) h.pc e5 (by rw [h.keep .x6, r6]; congr 1; ring) (by omega) (by omega)
    refine ⟨u, by have := h.trans h' [.x5]; rwa [show 10 + 10 * (m + 1) = 10 * (m + 1 + 1) by ring] at this, fun x h1 h2 h3 => ?_,
      (out_sub o (by simp)).trans (out_sub o' (by simp; omega))⟩
    by_cases hx : x < a + 64
    · rw [out_at o' (by omega) (by simp; omega)]; exact z x h1 hx h3
    · exact w' x (by omega) (by omega) h3

/-! ### Entry -/

/-- The frame of `ms_search`: saved registers of the caller `s`, and the table. -/
def Sav (T : Tab) (s u : MachineState) : Prop :=
  gm u (T.F + 104) = BitVec.ofNat 64 T.tb ∧ ∀ p ∈ [(0, Reg.x1), (8, .x8), (16, .x9), (24, .x18), (32, .x19), (40, .x20), (48, .x21), (56, .x22), (64, .x23), (72, .x24), (80, .x25), (88, .x26), (96, .x27)],
    gm u (T.F + p.1) = s.getReg p.2

theorem Sav.out {s u v : MachineState} (h : Sav T s u) (hT : TabOK T) {rs : List (Nat × Nat)} (ho : MemEqOutside rs u v) (hd : ∀ r ∈ rs, T.F + 112 ≤ r.1 ∨ r.2 ≤ T.F) : Sav T s v := by
  have := hT.F
  refine ⟨(out_at ho (by omega) fun r hr => by have := hd r hr; omega).trans h.1, fun p hp => (out_at ho ?_ fun r hr => ?_).trans (h.2 p hp)⟩
  all_goals have : p.1 ≤ 96 := by revert p; decide
  · omega
  · have := hd r hr; omega

/-- Tree 3 can use all the bucket space. Lower searches stop before the cache. -/
def clearHi (T : Tab) := if T.tip0 = 412 then srTabHi else 0x610000

theorem clearSetupM {dead : Prop} (hc : CodeAt1 image b (CODE_ms_search.take 42)) (hb : SrCold image b dead) (hT : TabOK T) (hdead : T.tip0 ≠ 412 → dead)
    (s : MachineState) (hp : s.pc = ad b 27) (h20 : s.getReg .x20 = BitVec.ofNat 64 T.tip0) :
    ∃ t, StpM M image b 7 29 [.x1,.x5,.x6] s t ∧ t.getReg .x5 = BitVec.ofNat 64 srTabLo ∧
      t.getReg .x6 = BitVec.ofNat 64 (clearHi T) ∧ ∀ x, t.getMem x = s.getMem x := by
  obtain ⟨u,h,e,m⟩ := tZ2M (M := M) hc s hp
  have hop : Row.Hop M image b 410 0 := by hopProof hb 14 410
  obtain ⟨v,r,p,ra,g,n⟩ := Row.enter1 (M := M) (i := 28) (r := .x1) hc (by decide) rfl rfl (Or.inl rfl) hop (by unfold ad; rw [BitVec.add_assoc]; rfl) u h.pc
  obtain ⟨t,z,q,k,o,w⟩ := Row.clearEnd (M := M) hb.fix v p (by rw [g .x20 (by decide), h.keep .x20, h20, tn (by have := hT.tip0; unfold MEMORY_BYTES; omega)]; exact hdead)
  rw [g .x20 (by decide), h.keep .x20, h20, tn (by have := hT.tip0; unfold MEMORY_BYTES; omega)] at w
  have v6 : t.getReg .x6 = BitVec.ofNat 64 (clearHi T) := by
    unfold clearHi; split <;> exact w.trans (by split <;> first | rfl | contradiction)
  exact ⟨t, ⟨h.run.trans (r.trans z), by rw [q, ra, adEven1 hc],
    h.regs.trans (g.trans (c := [.x1,.x6]) k (by decide) (by decide)) (by decide) (by decide)⟩,
    (k _ (by decide)).trans ((g _ (by decide)).trans e), v6, fun x => (o x).trans ((n x).trans (m x))⟩

theorem clearSetup (hc : CodeAt image b (CODE_ms_search.take 42)) (hb : SrShared image b) (hT : TabOK T)
    (s : MachineState) (hp : s.pc = ad b 27) (h20 : s.getReg .x20 = BitVec.ofNat 64 T.tip0) :
    ∃ t, Stp image b 7 29 [.x1,.x5,.x6] s t ∧ t.getReg .x5 = BitVec.ofNat 64 srTabLo ∧
      t.getReg .x6 = BitVec.ofNat 64 (clearHi T) ∧ ∀ x, t.getMem x = s.getMem x := by
  obtain ⟨t, h, r⟩ := clearSetupM (M := M_any) (CodeAt.toCodeAt1 hc) hb.toSrCold hT (fun _ => trivial) s hp h20; exact ⟨t, h.toStp, r⟩

def clearCount (T : Tab) := if T.tip0 = 412 then 132799 else 5631

theorem clearCount_eq (T : Tab) : srTabLo + 64 * (clearCount T + 1) = clearHi T := by
  unfold clearCount clearHi; split <;> rfl

theorem clearBound (T : Tab) : clearHi T ≤ srTabHi := by
  unfold clearHi; split <;> decide

/-- What the caller gives. -/
structure Pre (T : Tab) (s : MachineState) : Prop where
  sp : s.getReg .x2 = BitVec.ofNat 64 (T.F + 144)
  a0 : s.getReg .x10 = BitVec.ofNat 64 T.tb
  a1 : s.getReg .x11 = BitVec.ofNat 64 T.hp
  a2 : s.getReg .x12 = T.x2
  tab : ∀ d < 2 + T.extra, ∀ k < 8, gm s (T.tb + 64 * d + 8 * k) = T.w d k
  inp : Staged T s
  w0 : T.w 0 0 = BitVec.ofNat 64 T.tip0 ∧ T.w 0 1 = BitVec.ofNat 64 T.R ∧ T.w 0 2 = if T.few then 127#64 else 0#64
  hi : T.F + 144 ≤ T.tb
  cleared : ∀ i, T.Nd i → T.lb i + 8 * 2 ^ T.bt i ≤ clearHi T

/-- Caller state right after `ms_search[0]` (`ADDI sp, sp, -144`), entering at `ad b 1`
with `sp = T.F`. -/
structure PreBody (T : Tab) (s : MachineState) : Prop where
  sp : s.getReg .x2 = BitVec.ofNat 64 T.F
  a0 : s.getReg .x10 = BitVec.ofNat 64 T.tb
  a1 : s.getReg .x11 = BitVec.ofNat 64 T.hp
  a2 : s.getReg .x12 = T.x2
  tab : ∀ d < 2 + T.extra, ∀ k < 8, gm s (T.tb + 64 * d + 8 * k) = T.w d k
  inp : Staged T s
  w0 : T.w 0 0 = BitVec.ofNat 64 T.tip0 ∧ T.w 0 1 = BitVec.ofNat 64 T.R ∧ T.w 0 2 = if T.few then 127#64 else 0#64
  hi : T.F + 144 ≤ T.tb
  cleared : ∀ i, T.Nd i → T.lb i + 8 * 2 ^ T.bt i ≤ clearHi T

theorem nodeAt_out {s t : MachineState} {rs : List (Nat × Nat)} (ho : MemEqOutside rs s t) {a : Nat} {v : Node} (h : NodeAt s (BitVec.ofNat 64 a) v) (ha : a + 24 ≤ MEMORY_BYTES)
    (hd : ∀ r ∈ rs, a + 24 ≤ r.1 ∨ r.2 ≤ a) : NodeAt t (BitVec.ofNat 64 a) v := by
  obtain ⟨h0, h1, h2⟩ := h
  rw [ad8] at h1 h2
  refine ⟨?_, ?_, ?_⟩ <;> (try rw [ad8])
  · exact (out_at ho (by omega) fun r hr => by have := hd r hr; omega).trans h0
  · exact (out_at ho (by omega) fun r hr => by have := hd r hr; omega).trans h1
  · exact (out_at ho (by omega) fun r hr => by have := hd r hr; omega).trans h2

theorem Env.out {s t : MachineState} {rs : List (Nat × Nat)} (h : Env T s) (hT : TabOK T) (hr : ∀ r ∈ [Reg.x2, .x18, .x19, .x20, .x21, .x22, .x23], t.getReg r = s.getReg r)
    (ho : MemEqOutside rs s t) (h1 : ∀ r ∈ rs, T.tb + 64 * (2 + T.extra) ≤ r.1 ∨ r.2 ≤ T.tb) (h2 : ∀ r ∈ rs, 0x88000 ≤ r.1 ∨ r.2 ≤ 0x70000) : Env T t := by
  have := hT.tb
  have := hT.hp
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  refine ⟨(hr _ (by simp)).trans h.sp, (hr _ (by simp)).trans h.s2, (hr _ (by simp)).trans h.s3, (hr _ (by simp)).trans h.s4, (hr _ (by simp)).trans h.s5, (hr _ (by simp)).trans h.s6,
    (hr _ (by simp)).trans h.s7, fun d hd k hk => (out_at ho (by omega) fun r hr => by have := h1 r hr; omega).trans (h.tab d hd k hk), h.inp.frame hT ?_⟩
  exact fun a lo up => out_at ho (by omega) fun r hr => by have := h2 r hr; omega

theorem spk {v : Word} {F k l : Nat} (h : v = BitVec.ofNat 64 (F + 144)) (_ : F < 2 ^ 60) (hl : l = 2 ^ 64 - 144 + k) (_ : k < 144) : v + BitVec.ofNat 64 l = BitVec.ofNat 64 (F + k) := by
  subst h hl
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- **Entry of `ms_search` from `ad b 1`** (after `ADDI sp, sp, -144`), to `m1_look` at the root (`MSteps`). -/
theorem entryBodyPrefixM {dead : Prop} (hc : CodeAt1 image b (CODE_ms_search.take 42)) (hb : SrCold image b dead) (hT : TabOK T) (hM : TabM M T) (hdead : T.tip0 ≠ 412 → dead) {s : MachineState} (hpc : s.pc = ad b 1) (P : PreBody T s) :
    ∃ t, StpM M image b (49185 + 10 * (clearCount T + 1)) 48 allClob s t ∧ Env T t ∧ t.getReg .x8 = 1#64 ∧ t.getReg .x9 = BitVec.ofNat 64 T.tb ∧ t.getReg .x24 = BitVec.ofNat 64 (Tab.sa 1) ∧ Sav T s t ∧
      Zr t 0x110000 0x130000 ∧ Zr t srTabLo (clearHi T) ∧ MemEqOutside [(T.F, T.F + 112), (0x110000, clearHi T)] s t := by
  obtain ⟨F8, F0, F1⟩ := hT.F
  obtain ⟨b8, b1⟩ := hT.tb
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  have cb := clearBound T
  have low : 0x130000 ≤ clearHi T := by unfold clearHi; split <;> decide
  have stageSep := hT.stageSep
  have hp := hT.hp
  have hpo := hT.hpo
  have ht := hT.tip0
  obtain ⟨s1, h1, e9, e18, e19, m1⟩ := tE1M (M := M) hc s hpc
    (by rw [P.sp]; exact hM.okF hT (o := 0) (by decide) (by decide))
    (by rw [P.sp, ad8]; exact hM.okF hT (by decide) (by decide))
    (by rw [P.sp, ad8]; exact hM.okF hT (by decide) (by decide))
    (by rw [P.sp, ad8]; exact hM.okF hT (by decide) (by decide))
    (by rw [P.sp, ad8]; exact hM.okF hT (by decide) (by decide))
    (by rw [P.sp, ad8]; exact hM.okF hT (by decide) (by decide))
    (by rw [P.sp, ad8]; exact hM.okF hT (by decide) (by decide))
    (by rw [P.sp, ad8]; exact hM.okF hT (by decide) (by decide))
    (by rw [P.sp, ad8]; exact hM.okF hT (by decide) (by decide))
    (by rw [P.sp, ad8]; exact hM.okF hT (by decide) (by decide))
    (by rw [P.sp, ad8]; exact hM.okF hT (by decide) (by decide))
    (by rw [P.sp, ad8]; exact hM.okF hT (by decide) (by decide))
    (by rw [P.sp, ad8]; exact hM.okF hT (by decide) (by decide))
    (by rw [P.sp, ad8]; exact hM.okF hT (by decide) (by decide))
  simp only [P.sp, ad8] at m1
  have e2 : s1.getReg .x2 = BitVec.ofNat 64 T.F := (h1.keep .x2).trans P.sp
  have o1 : MemEqOutside [(T.F, T.F + 112), (0x110000, clearHi T)] s s1 := out_of (ws := [T.F, T.F + 8, T.F + 16, T.F + 24, T.F + 32, T.F + 40, T.F + 48, T.F + 56, T.F + 64, T.F + 72, T.F + 80, T.F + 88, T.F + 96, T.F + 104]) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx
      obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13⟩ := hx
      rw [m1, if_neg x13, if_neg x12, if_neg x11, if_neg x10, if_neg x9, if_neg x8, if_neg x7, if_neg x6, if_neg x5, if_neg x4, if_neg x3, if_neg x2, if_neg x1, if_neg x0]) (by simp; omega)
  have sv : Sav T s s1 := by
    have g : ∀ x y, x ≤ 104 → y ≤ 104 → x ≠ y → BitVec.ofNat 64 (T.F + x) ≠ BitVec.ofNat 64 (T.F + y) := fun x y _ _ h => ne' (by omega) (by omega) (by omega)
    refine ⟨?_, ?_⟩
    · show s1.getMem _ = _; rw [m1, if_pos rfl, P.a0]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show s1.getMem _ = _; rw [m1, if_neg (g 0 104 (by decide) (by decide) (by decide)), if_neg (g 0 96 (by decide) (by decide) (by decide)), if_neg (g 0 88 (by decide) (by decide) (by decide)), if_neg (g 0 80 (by decide) (by decide) (by decide)), if_neg (g 0 72 (by decide) (by decide) (by decide)), if_neg (g 0 64 (by decide) (by decide) (by decide)), if_neg (g 0 56 (by decide) (by decide) (by decide)), if_neg (g 0 48 (by decide) (by decide) (by decide)), if_neg (g 0 40 (by decide) (by decide) (by decide)), if_neg (g 0 32 (by decide) (by decide) (by decide)), if_neg (g 0 24 (by decide) (by decide) (by decide)), if_neg (g 0 16 (by decide) (by decide) (by decide)), if_neg (g 0 8 (by decide) (by decide) (by decide)), Nat.add_zero, if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 8 104 (by decide) (by decide) (by decide)), if_neg (g 8 96 (by decide) (by decide) (by decide)), if_neg (g 8 88 (by decide) (by decide) (by decide)), if_neg (g 8 80 (by decide) (by decide) (by decide)), if_neg (g 8 72 (by decide) (by decide) (by decide)), if_neg (g 8 64 (by decide) (by decide) (by decide)), if_neg (g 8 56 (by decide) (by decide) (by decide)), if_neg (g 8 48 (by decide) (by decide) (by decide)), if_neg (g 8 40 (by decide) (by decide) (by decide)), if_neg (g 8 32 (by decide) (by decide) (by decide)), if_neg (g 8 24 (by decide) (by decide) (by decide)), if_neg (g 8 16 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 16 104 (by decide) (by decide) (by decide)), if_neg (g 16 96 (by decide) (by decide) (by decide)), if_neg (g 16 88 (by decide) (by decide) (by decide)), if_neg (g 16 80 (by decide) (by decide) (by decide)), if_neg (g 16 72 (by decide) (by decide) (by decide)), if_neg (g 16 64 (by decide) (by decide) (by decide)), if_neg (g 16 56 (by decide) (by decide) (by decide)), if_neg (g 16 48 (by decide) (by decide) (by decide)), if_neg (g 16 40 (by decide) (by decide) (by decide)), if_neg (g 16 32 (by decide) (by decide) (by decide)), if_neg (g 16 24 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 24 104 (by decide) (by decide) (by decide)), if_neg (g 24 96 (by decide) (by decide) (by decide)), if_neg (g 24 88 (by decide) (by decide) (by decide)), if_neg (g 24 80 (by decide) (by decide) (by decide)), if_neg (g 24 72 (by decide) (by decide) (by decide)), if_neg (g 24 64 (by decide) (by decide) (by decide)), if_neg (g 24 56 (by decide) (by decide) (by decide)), if_neg (g 24 48 (by decide) (by decide) (by decide)), if_neg (g 24 40 (by decide) (by decide) (by decide)), if_neg (g 24 32 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 32 104 (by decide) (by decide) (by decide)), if_neg (g 32 96 (by decide) (by decide) (by decide)), if_neg (g 32 88 (by decide) (by decide) (by decide)), if_neg (g 32 80 (by decide) (by decide) (by decide)), if_neg (g 32 72 (by decide) (by decide) (by decide)), if_neg (g 32 64 (by decide) (by decide) (by decide)), if_neg (g 32 56 (by decide) (by decide) (by decide)), if_neg (g 32 48 (by decide) (by decide) (by decide)), if_neg (g 32 40 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 40 104 (by decide) (by decide) (by decide)), if_neg (g 40 96 (by decide) (by decide) (by decide)), if_neg (g 40 88 (by decide) (by decide) (by decide)), if_neg (g 40 80 (by decide) (by decide) (by decide)), if_neg (g 40 72 (by decide) (by decide) (by decide)), if_neg (g 40 64 (by decide) (by decide) (by decide)), if_neg (g 40 56 (by decide) (by decide) (by decide)), if_neg (g 40 48 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 48 104 (by decide) (by decide) (by decide)), if_neg (g 48 96 (by decide) (by decide) (by decide)), if_neg (g 48 88 (by decide) (by decide) (by decide)), if_neg (g 48 80 (by decide) (by decide) (by decide)), if_neg (g 48 72 (by decide) (by decide) (by decide)), if_neg (g 48 64 (by decide) (by decide) (by decide)), if_neg (g 48 56 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 56 104 (by decide) (by decide) (by decide)), if_neg (g 56 96 (by decide) (by decide) (by decide)), if_neg (g 56 88 (by decide) (by decide) (by decide)), if_neg (g 56 80 (by decide) (by decide) (by decide)), if_neg (g 56 72 (by decide) (by decide) (by decide)), if_neg (g 56 64 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 64 104 (by decide) (by decide) (by decide)), if_neg (g 64 96 (by decide) (by decide) (by decide)), if_neg (g 64 88 (by decide) (by decide) (by decide)), if_neg (g 64 80 (by decide) (by decide) (by decide)), if_neg (g 64 72 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 72 104 (by decide) (by decide) (by decide)), if_neg (g 72 96 (by decide) (by decide) (by decide)), if_neg (g 72 88 (by decide) (by decide) (by decide)), if_neg (g 72 80 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 80 104 (by decide) (by decide) (by decide)), if_neg (g 80 96 (by decide) (by decide) (by decide)), if_neg (g 80 88 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 88 104 (by decide) (by decide) (by decide)), if_neg (g 88 96 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 96 104 (by decide) (by decide) (by decide)), if_pos rfl]
  have q10 : s1.getReg .x10 = BitVec.ofNat 64 T.tb := (h1.keep .x10).trans P.a0
  have tb1 : ∀ d < 2 + T.extra, ∀ k < 8, gm s1 (T.tb + 64 * d + 8 * k) = T.w d k := fun d hd k hk => by
    have := P.hi
    exact (out_at o1 (by omega) (by simp; omega)).trans (P.tab d hd k hk)
  obtain ⟨s2, h2, e20, e21, e23, e22, e5, e6, m2⟩ := tE2M (M := M) hc s1 h1.pc
    (by rw [q10]; exact hM.okTb hT (o := 0) (by decide) (by omega))
    (by rw [q10, ad8]; exact hM.okTb hT (by decide) (by omega))
    (by rw [q10, ad8]; exact hM.okTb hT (by decide) (by omega))
  rw [q10] at e20 e21 e23
  rw [ad8] at e21 e23
  obtain ⟨s3, h3, z3, o3⟩ := z1SM (M := M) hc hM.lo 16383 (a := 0x110000) h2.pc e5 e6 (by decide) (by decide)
  have q20 : s3.getReg .x20 = BitVec.ofNat 64 T.tip0 := by
    rw [h3.keep .x20, e20, ← P.w0.1]; exact tb1 0 (by omega) 0 (by decide)
  obtain ⟨s4, h4, f5, f6, m4⟩ := clearSetupM (M := M) hc hb hT hdead s3 h3.pc q20
  obtain ⟨s5, h5, z5, o5⟩ := z3SM (M := M) hc hM.lo (clearCount T) (a := srTabLo) h4.pc f5
    (by rwa [clearCount_eq]) (by decide) (by rw [clearCount_eq]; exact cb)
  rw [clearCount_eq] at z5 o5
  obtain ⟨s6, h6, g8, g24, m6⟩ := tLM (M := M) hc s5 h5.pc
  have kk : ∀ r ∈ [Reg.x2, .x18, .x19, .x20, .x21, .x22, .x23, .x9], s6.getReg r = s2.getReg r := fun r hr => by
    have n1 : r ∉ [Reg.x8, .x24] := by revert r; decide
    have n2 : r ∉ [Reg.x5] := by revert r; decide
    have n3 : r ∉ [Reg.x1, .x5, .x6] := by revert r; decide
    rw [h6.regs r n1, h5.regs r n2, h4.regs r n3, h3.regs r n2]
  have o2 : MemEqOutside [(0x110000, clearHi T)] s1 s6 := fun a ha => by
    rw [m6, out_sub o5 (by simp) a ha, m4, out_sub o3 (by simp; omega) a ha, m2]
  have oo : MemEqOutside [(T.F, T.F + 112), (0x110000, clearHi T)] s s6 := o1.trans (out_sub o2 (by simp))
  have run := ((((h1.trans h2 allClob).trans h3 allClob).trans h4 allClob).trans h5 allClob).trans h6 allClob
  rw [show 17 + 6 + 3 * (16383 + 1) + 7 + 10 * (clearCount T + 1) + 3 = 49185 + 10 * (clearCount T + 1) by omega] at run
  refine ⟨s6, run, ?_, g8, ?_, ?_, sv.out hT o2 (by simp; omega), ?_, ?_, oo⟩
  · have := P.hi
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun d hd k hk => (out_at o2 (by omega) (by simp; omega)).trans (tb1 d hd k hk), P.inp.frame hT ?_⟩
    · rw [kk _ (by simp), h2.keep .x2, e2]
    · rw [kk _ (by simp), h2.keep .x18, e18, P.a2]
    · rw [kk _ (by simp), h2.keep .x19, e19, P.a1]
    · rw [kk _ (by simp), e20, ← P.w0.1]; exact tb1 0 (by omega) 0 (by decide)
    · rw [kk _ (by simp), e21, ← P.w0.2.1]; exact tb1 0 (by omega) 1 (by decide)
    · rw [kk _ (by simp), e22]
    · rw [kk _ (by simp), e23, ← P.w0.2.2]; exact tb1 0 (by omega) 2 (by decide)
    · exact fun a lo up => out_at oo (by omega) (by simp; omega)
  · rw [kk _ (by simp), h2.keep .x9, e9, P.a0]
  · rw [g24, h5.keep .x22, h4.keep .x22, h3.keep .x22, e22]; rfl
  · exact fun a h1 h2 h3 => by show s6.getMem _ = _; rw [m6]; exact (out_at o5 (by omega) (by simp; omega)).trans ((m4 _).trans (z3 a h1 h2 h3))
  · exact fun a h1 h2 h3 => by show s6.getMem _ = _; rw [m6]; exact z5 a h1 h2 h3

/-- **Entry of `ms_search`**, to `m1_look` at the root (`MSteps`). -/
theorem entryPrefixM (hc : CodeAt image b (CODE_ms_search.take 42)) (hb : SrShared image b) (hT : TabOK T) (hM : TabM M T) {s : MachineState} (hpc : s.pc = ad b 0) (P : Pre T s) :
    ∃ t, StpM M image b (49186 + 10 * (clearCount T + 1)) 48 (.x2 :: allClob) s t ∧ Env T t ∧ t.getReg .x8 = 1#64 ∧ t.getReg .x9 = BitVec.ofNat 64 T.tb ∧ t.getReg .x24 = BitVec.ofNat 64 (Tab.sa 1) ∧ Sav T s t ∧
      Zr t 0x110000 0x130000 ∧ Zr t srTabLo (clearHi T) ∧ MemEqOutside [(T.F, T.F + 112), (0x110000, clearHi T)] s t := by
  have hF := hT.F
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨s0, h0, e2, m0⟩ := tE0M (M := M) hc s hpc
  have e2' : s0.getReg .x2 = BitVec.ofNat 64 T.F := by
    rw [e2]; exact spk (k := 0) P.sp (by change T.F < 2 ^ 60; omega) rfl (by decide)
  have P0 : PreBody T s0 := ⟨e2', (h0.keep .x10).trans P.a0, (h0.keep .x11).trans P.a1, (h0.keep .x12).trans P.a2,
    fun d hd k hk => (m0 _).trans (P.tab d hd k hk),
    P.inp.frame hT (fun a _ _ => m0 _), P.w0, P.hi, P.cleared⟩
  obtain ⟨t, hB, E, r8, r9, r24, sv, z1, z2, oo⟩ := entryBodyPrefixM (CodeAt.toCodeAt1 hc) hb.toSrCold hT hM (fun _ => trivial) h0.pc P0
  have run := h0.trans hB (.x2 :: allClob)
  rw [show 1 + (49185 + 10 * (clearCount T + 1)) = 49186 + 10 * (clearCount T + 1) by omega] at run
  refine ⟨t, run, E, r8, r9, r24, ⟨sv.1, fun p hp => (sv.2 p hp).trans (h0.regs p.2 (by revert p; decide))⟩, z1, z2,
    fun a ha => (oo a ha).trans (m0 a)⟩

theorem entryPrefix (hc : CodeAt image b (CODE_ms_search.take 42)) (hb : SrShared image b) (hT : TabOK T) {s : MachineState} (hpc : s.pc = ad b 0) (P : Pre T s) :
    ∃ t, Stp image b (49186 + 10 * (clearCount T + 1)) 48 (.x2 :: allClob) s t ∧ Env T t ∧ t.getReg .x8 = 1#64 ∧ t.getReg .x9 = BitVec.ofNat 64 T.tb ∧ t.getReg .x24 = BitVec.ofNat 64 (Tab.sa 1) ∧ Sav T s t ∧
      Zr t 0x110000 0x130000 ∧ Zr t srTabLo (clearHi T) ∧ MemEqOutside [(T.F, T.F + 112), (0x110000, clearHi T)] s t := by
  obtain ⟨t, h, r⟩ := entryPrefixM hc hb hT (tabM_any T) hpc P; exact ⟨t, h.toStp, r⟩

theorem entryBodySM {dead : Prop} (hc : CodeAt1 image b (CODE_ms_search.take 101)) (hb : SrCold image b dead) (hT : TabOK T) (hM : TabM M T) (hdead : T.tip0 ≠ 412 → dead) {s : MachineState} (hpc : s.pc = ad b 1) (P : PreBody T s) :
    ∃ t, StpM M image b (49185 + 10 * (clearCount T + 1)) 48 allClob s t ∧ Env T t ∧ t.getReg .x8 = 1#64 ∧ t.getReg .x9 = BitVec.ofNat 64 T.tb ∧ t.getReg .x24 = BitVec.ofNat 64 (Tab.sa 1) ∧ Sav T s t ∧
      Zr t 0x110000 0x130000 ∧ Zr t srTabLo (clearHi T) ∧ MemEqOutside [(T.F, T.F + 112), (0x110000, srTabHi)] s t := by
  have code42 : CodeAt1 image b (CODE_ms_search.take 42) := by
    have h := hc.take 42
    simpa [List.take_take] using h
  obtain ⟨t,run,e,v,w,u,sav,z,y,out⟩ := entryBodyPrefixM code42 hb hT hM hdead hpc P
  exact ⟨t,run,e,v,w,u,sav,z,y,out_sub out (by simp; have := clearBound T; omega)⟩

theorem entrySM (hc : CodeAt image b (CODE_ms_search.take 101)) (hb : SrShared image b) (hT : TabOK T) (hM : TabM M T) {s : MachineState} (hpc : s.pc = ad b 0) (P : Pre T s) :
    ∃ t, StpM M image b (49186 + 10 * (clearCount T + 1)) 48 (.x2 :: allClob) s t ∧ Env T t ∧ t.getReg .x8 = 1#64 ∧ t.getReg .x9 = BitVec.ofNat 64 T.tb ∧ t.getReg .x24 = BitVec.ofNat 64 (Tab.sa 1) ∧ Sav T s t ∧
      Zr t 0x110000 0x130000 ∧ Zr t srTabLo (clearHi T) ∧ MemEqOutside [(T.F, T.F + 112), (0x110000, srTabHi)] s t := by
  have code42 := CodeAt.sub hc 0 42 (by decide)
  rw [Nat.mul_zero, BitVec.add_zero, List.drop_zero] at code42
  obtain ⟨t,run,e,v,w,u,sav,z,y,out⟩ := entryPrefixM code42 hb hT hM hpc P
  exact ⟨t,run,e,v,w,u,sav,z,y,out_sub out (by simp; have := clearBound T; omega)⟩

theorem entryS (hc : CodeAt image b (CODE_ms_search.take 101)) (hb : SrShared image b) (hT : TabOK T) {s : MachineState} (hpc : s.pc = ad b 0) (P : Pre T s) :
    ∃ t, Stp image b (49186 + 10 * (clearCount T + 1)) 48 (.x2 :: allClob) s t ∧ Env T t ∧ t.getReg .x8 = 1#64 ∧ t.getReg .x9 = BitVec.ofNat 64 T.tb ∧ t.getReg .x24 = BitVec.ofNat 64 (Tab.sa 1) ∧ Sav T s t ∧
      Zr t 0x110000 0x130000 ∧ Zr t srTabLo (clearHi T) ∧ MemEqOutside [(T.F, T.F + 112), (0x110000, srTabHi)] s t := by
  obtain ⟨t, h, r⟩ := entrySM hc hb hT (tabM_any T) hpc P; exact ⟨t, h.toStp, r⟩

/-- Only the common first 42 words run before the signer enters its offer loop (`MSteps`). -/
theorem entrySignM (hc : SrAtSign image b) (hT : TabOK T) (hM : TabM M T) {s : MachineState} (hpc : s.pc = ad b 0) (P : Pre T s) (retry : T.tip0 ≠ 412) :
    ∃ t, StpM M image b 105506 48 (.x2 :: allClob) s t ∧ Env T t ∧ t.getReg .x8 = 1#64 ∧ t.getReg .x9 = BitVec.ofNat 64 T.tb ∧ t.getReg .x24 = BitVec.ofNat 64 (Tab.sa 1) ∧ Sav T s t ∧
      Zr t 0x110000 0x130000 ∧ Zr t srTabLo RETRY_END ∧ MemEqOutside [(T.F, T.F + 112), (0x110000, RETRY_END)] s t := by
  have code42 := CodeAt.sub hc.search 0 42 (by decide)
  rw [Nat.mul_zero, BitVec.add_zero] at code42
  have r := entryPrefixM (image := image) (b := b) code42 hc.toSrShared hT hM hpc P
  simp only [clearCount,clearHi,if_neg retry] at r
  exact r

/-- Only the common first 42 words run before the signer enters its offer loop. -/
theorem entrySign (hc : SrAtSign image b) (hT : TabOK T) {s : MachineState} (hpc : s.pc = ad b 0) (P : Pre T s) (retry : T.tip0 ≠ 412) :
    ∃ t, Stp image b 105506 48 (.x2 :: allClob) s t ∧ Env T t ∧ t.getReg .x8 = 1#64 ∧ t.getReg .x9 = BitVec.ofNat 64 T.tb ∧ t.getReg .x24 = BitVec.ofNat 64 (Tab.sa 1) ∧ Sav T s t ∧
      Zr t 0x110000 0x130000 ∧ Zr t srTabLo RETRY_END ∧ MemEqOutside [(T.F, T.F + 112), (0x110000, RETRY_END)] s t := by
  obtain ⟨t, h, r⟩ := entrySignM hc hT (tabM_any T) hpc P retry; exact ⟨t, h.toStp, r⟩

end ShrincsGolfCandidate.S2769.Machine.Sr.Top

end E1SrTopRun

section E1SrTopTree

/-! # Tree search, part 6 (`SrTopTree.lean`): all nodes of a memory, the empty start, and the twin check `m1_found`

`AtE st i j es`: node `j` has the list `es`, if `st` sits at node `i`. `Mkd`: the memory of all nodes is the same, except for new twin bits at twins.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Top

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {M : MemPred} {image : Image} {b : Word} {T : Tab}

/-! ### Nodes of a memory -/

def AtE : PSt → Nat → Nat → List PEnt → Prop
  | .tip es, i, j, e => j = i ∧ e = es
  | .join es l r _ _, i, j, e => (j = i ∧ e = es) ∨ AtE l (2 * i) j e ∨ AtE r (2 * i + 1) j e

theorem AtE.root : ∀ (st : PSt) (i : Nat), AtE st i i st.es
  | .tip _, _ => ⟨rfl, rfl⟩
  | .join .., _ => .inl ⟨rfl, rfl⟩

/-- Nodes of the subtree are in the heap. -/
theorem AtE.nd {c : Ctx} : ∀ {t : Tr} {st : PSt} {i k x rd j : Nat} {es : List PEnt} {s : MachineState}, Fits T c t i k x → LazyAt T s t i rd st → AtE st i j es → i ≤ j ∧ j < 2 * T.tip0 ∧ Sub i j
  | .tip _, .tip _, _, _, _, _, _, _, _, f, _, h => by obtain ⟨rfl, rfl⟩ := h; exact ⟨le_rfl, f.2.1, 0, by simp⟩
  | .join .., .join .., i, _, _, _, j, _, _, f, l, h => by
    obtain ⟨f1, f2, -, -, -, fl, fr⟩ := f
    obtain ⟨-, -, -, -, -, ll, lr⟩ := l
    rcases h with ⟨rfl, rfl⟩ | h | h
    · exact ⟨le_rfl, by omega, 0, by simp⟩
    · obtain ⟨a, a', k, e⟩ := AtE.nd fl ll h
      exact ⟨by omega, a', k + 1, by rw [pow_succ, ← Nat.div_div_eq_div_mul, e]; omega⟩
    · obtain ⟨a, a', k, e⟩ := AtE.nd fr lr h
      exact ⟨by omega, a', k + 1, by rw [pow_succ, ← Nat.div_div_eq_div_mul, e]; omega⟩
  | .tip _, .join .., _, _, _, _, _, _, _, _, l, _ => l.elim
  | .join .., .tip _, _, _, _, _, _, _, _, _, l, _ => l.elim

/-- Every heap node below `i` is in the memory. -/
theorem AtE.ex {c : Ctx} : ∀ {t : Tr} {st : PSt} {i k x rd j : Nat} {s : MachineState}, Fits T c t i k x → LazyAt T s t i rd st → Sub i j → j < 2 * T.tip0 → ∃ es, AtE st i j es
  | .tip _, .tip es, i, _, _, _, j, _, f, _, ⟨k, hk⟩, hj => by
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
  | .join .., .join es l r _ _, i, _, _, _, j, _, f, la, ⟨k, hk⟩, hj => by
    obtain ⟨f1, f2, -, -, -, fl, fr⟩ := f
    obtain ⟨-, -, -, -, -, ll, lr⟩ := la
    cases k with
    | zero => exact ⟨es, .inl ⟨by simpa using hk, rfl⟩⟩
    | succ k =>
      rw [pow_succ, ← Nat.div_div_eq_div_mul] at hk
      rcases Nat.mod_two_eq_zero_or_one (j / 2 ^ k) with h | h
      · obtain ⟨e, he⟩ := AtE.ex fl ll ⟨k, by omega⟩ hj; exact ⟨e, .inr (.inl he)⟩
      · obtain ⟨e, he⟩ := AtE.ex fr lr ⟨k, by omega⟩ hj; exact ⟨e, .inr (.inr he)⟩
  | .tip _, .join .., _, _, _, _, _, _, _, l, _, _ => l.elim
  | .join .., .tip _, _, _, _, _, _, _, _, l, _, _ => l.elim

theorem sub_one : ∀ j, 1 ≤ j → Sub 1 j := fun j hj => ⟨j.log2, by
  have h1 := Nat.log2_self_le (by omega : j ≠ 0)
  have h2 := Nat.lt_log2_self (n := j)
  rw [pow_succ] at h2
  exact Nat.div_eq_of_lt_le (by omega) (by omega)⟩

theorem LazyAt.node : ∀ {t : Tr} {st : PSt} {i rd j : Nat} {es : List PEnt} {s : MachineState}, 1 ≤ i → LazyAt T s t i rd st → AtE st i j es → j ≠ 1 → ∃ rd', NodeL T s j rd' es
  | .tip _, .tip _, _, rd, _, _, _, _, l, h, _ => by obtain ⟨rfl, rfl⟩ := h; exact ⟨rd, l.1⟩
  | .join .., .join .., _, rd, _, _, _, i1, l, h, hj => by
    rcases h with ⟨rfl, rfl⟩ | h | h
    · exact ⟨rd, l.1 hj⟩
    · exact LazyAt.node (by omega) l.2.2.2.2.2.1 h hj
    · exact LazyAt.node (by omega) l.2.2.2.2.2.2 h hj
  | .tip _, .join .., _, _, _, _, _, _, l, _, _ => l.elim
  | .join .., .tip _, _, _, _, _, _, _, l, _, _ => l.elim

/-! ### The empty start -/

theorem init_es (t : Tr) : (PSt.init t).es = [] := by cases t <;> rfl

theorem lazy_init {c : Ctx} (hT : TabOK T) (bound : ∀ i, T.Nd i → T.lb i + 8 * 2 ^ T.bt i ≤ clearHi T) {s : MachineState} (z1 : Zr s 0x110000 0x130000) (z2 : Zr s srTabLo (clearHi T)) : ∀ {t : Tr} {i k x : Nat}, Fits T c t i k x → 1 ≤ i →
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
    intro i k x f i1
    obtain ⟨f1, f2, -, -, -, fl, fr⟩ := f
    have h0 := hT.tip0
    refine ⟨fun h => nl i ⟨by omega, by omega⟩, z1 _ (by unfold Tab.sa; omega) (by unfold Tab.sa; omega) (by unfold Tab.sa; omega), ⟨0, [], rfl, z1 _ (by unfold Tab.sa; omega) (by unfold Tab.sa; omega)
      (by unfold Tab.sa; omega), z1 _ (by unfold Tab.sa; omega) (by unfold Tab.sa; omega) (by unfold Tab.sa; omega), trivial⟩, by simp, by simp, ?_, ?_⟩
    · rw [init_es]; exact hl fl (by omega)
    · rw [init_es]; exact hr fr (by omega)

/-! ### Twin marks -/

theorem or_tbit (w : Word) : (w ||| tbit).toNat = if w.toNat / 2 ^ 48 % 2 = 1 then w.toNat else w.toNat + 2 ^ 48 := by
  have ht : tbit.toNat = 2 ^ 48 := rfl
  rw [BitVec.toNat_or, ht]
  split_ifs with h
  · apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hk : 48 = k
    · subst hk
      have : w.toNat.testBit 48 = true := by rw [Nat.testBit_eq_decide_div_mod_eq]; simpa using h
      simp [this]
    · simp [hk]
  · have h' : w.toNat.testBit 48 = false := by rw [Nat.testBit_eq_decide_div_mod_eq]; simpa using h
    rw [Nat.or_comm]
    have := Nat.two_pow_add_eq_or_of_lt (i := 48) (b := w.toNat % 2 ^ 48) (Nat.mod_lt _ (by decide)) (w.toNat / 2 ^ 48)
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hk : 48 = k
    · subst hk
      rw [h', Nat.testBit_eq_decide_div_mod_eq, show (w.toNat + 2 ^ 48) / 2 ^ 48 = w.toNat / 2 ^ 48 + 1 by omega]
      simp; omega
    · simp only [hk, decide_false, Bool.false_or]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      rcases lt_or_gt_of_ne hk with hk | hk
      · obtain ⟨m, rfl⟩ : ∃ m, k = 48 + 1 + m := ⟨k - 49, by omega⟩
        rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, show (w.toNat + 2 ^ 48) / 2 ^ (48 + 1) = w.toNat / 2 ^ (48 + 1) by omega]
      · obtain ⟨m, hm⟩ : ∃ m, 48 = k + 1 + m := ⟨47 - k, by omega⟩
        rw [hm, pow_add, pow_succ, show w.toNat + 2 ^ k * 2 * 2 ^ m = w.toNat + 2 ^ k * (2 * 2 ^ m) by ring, Nat.add_mul_div_left _ _ (by positivity)]
        congr 1; simp only [eq_iff_iff]; omega

theorem fldG (f : Nat) (s : MachineState) (eb j : Nat) : fld f s eb j = (gm s (eb + 24 * j + 16)).toNat / 2 ^ f % 2 ^ 16 := rfl

/-- The last word of an entry after a mark. -/
def LwM (es : List PEnt) (x : Nat) (w w' : Word) : Prop := w' = w ∨ w' = w ||| tbit ∧ Twin es x

theorem LwM.f32 {es : List PEnt} {x : Nat} {w w' : Word} (h : LwM es x w w') : w'.toNat / 2 ^ 32 % 2 ^ 16 = w.toNat / 2 ^ 32 % 2 ^ 16 ∧ w'.toNat % 2 ^ 32 = w.toNat % 2 ^ 32 := by
  rcases h with rfl | ⟨rfl, -⟩
  · exact ⟨rfl, rfl⟩
  · rw [or_tbit]; split_ifs <;> omega

theorem LwM.f48 {es : List PEnt} {x : Nat} {w w' : Word} (h : LwM es x w w') (h0 : w.toNat / 2 ^ 48 % 2 ^ 16 = 0 ∨ w.toNat / 2 ^ 48 % 2 ^ 16 = 1 ∧ Twin es x) :
    w'.toNat / 2 ^ 48 % 2 ^ 16 = 0 ∨ w'.toNat / 2 ^ 48 % 2 ^ 16 = 1 ∧ Twin es x := by
  rcases h with rfl | ⟨rfl, t⟩
  · exact h0
  · right; refine ⟨?_, t⟩; rw [or_tbit]; split_ifs <;> omega

theorem chain_of {f : Nat} {s t : MachineState} {eb : Nat} : ∀ {l : List Nat}, (∀ k ∈ l, fld f t eb k = fld f s eb k) → Chain f s eb l → Chain f t eb l
  | [], _, _ => trivial
  | j :: l, h, c => ⟨(h j (List.mem_cons_self ..)).trans c.1, chain_of (fun k hk => h k (List.mem_cons_of_mem _ hk)) c.2⟩

/-- Node `j` with the list `es`: the same memory, except for new twin bits. -/
structure MkN (T : Tab) (s u : MachineState) (j : Nat) (es : List PEnt) : Prop where
  v : ∀ x < es.length, gm u (T.eb j + 24 * x) = gm s (T.eb j + 24 * x) ∧ gm u (T.eb j + 24 * x + 8) = gm s (T.eb j + 24 * x + 8)
  l : ∀ x < es.length, LwM es x (gm s (T.eb j + 24 * x + 16)) (gm u (T.eb j + 24 * x + 16))
  b : ∀ y < 2 ^ T.bt j, gm u (T.lb j + 8 * y) = gm s (T.lb j + 8 * y)

def Mkd (T : Tab) (s u : MachineState) (st : PSt) (i : Nat) : Prop := ∀ j es, AtE st i j es → (∀ k < 4, gm u (Tab.sa j + 8 * k) = gm s (Tab.sa j + 8 * k)) ∧ (j ≠ 1 → MkN T s u j es)

theorem EntsAt.mark {s u : MachineState} {j : Nat} {es : List PEnt} (h : EntsAt s (T.eb j) es) (m : MkN T s u j es) : EntsAt u (T.eb j) es := fun x hx => by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := h x hx
  exact ⟨⟨(m.v x hx).1.trans h1, (m.v x hx).2.trans h2, h3⟩, (m.l x hx).f32.2.trans h4, h5⟩

theorem NodeL.mark {s u : MachineState} {j rd : Nat} {es : List PEnt} (h : NodeL T s j rd es) (h0 : gm u (Tab.sa j) = gm s (Tab.sa j)) (m : MkN T s u j es) : NodeL T u j rd es where
  cnt := h0.trans h.cnt
  room := h.room
  le := h.le
  ents := EntsAt.mark h.ents m
  nx x hx hr := (m.l x hx).f32.1.trans (h.nx x hx hr)
  us x hx := (m.l x hx).f48 (h.us x hx)
  bk y hy := ⟨(m.b y hy).trans (h.bk y hy).1, chain_of (fun k hk => (m.l k (by
    have := List.mem_range.1 (List.mem_filter.1 hk).1
    have := h.le
    omega)).f32.1) (h.bk y hy).2⟩

/-- A nonce node is not the root. -/
def Ge : Tr → Nat → Prop
  | .tip _, i => 2 ≤ i
  | .join .., i => 1 ≤ i
theorem ge2 {t : Tr} {i : Nat} (h : 2 ≤ i) : Ge t i := by cases t <;> unfold Ge <;> omega

theorem LazyAt.mark {s u : MachineState} : ∀ {t : Tr} {st : PSt} {i rd : Nat}, Ge t i → LazyAt T s t i rd st → Mkd T s u st i → LazyAt T u t i rd st
  | .tip _, .tip es, i, rd, i1, l, m => by
    have m0 := m i es ⟨rfl, rfl⟩
    exact ⟨NodeL.mark l.1 (m0.1 0 (by decide)) (m0.2 (by unfold Ge at i1; omega)), l.2⟩
  | .join .., .join es l r st q, i, rd, i1, la, m => by
    unfold Ge at i1
    obtain ⟨l1, l2, ⟨e, ps, w1, w2, w3, w4⟩, l4, l5, l6, l7⟩ := la
    have m0 := m i es (.inl ⟨rfl, rfl⟩)
    have mk : ∀ d, d < 2 → MkN T s u (2 * i + d) (if d = 0 then l.es else r.es) := fun d hd => by
      obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
      · exact (m _ _ (.inr (.inl (AtE.root l _)))).2 (by omega)
      · exact (m _ _ (.inr (.inr (AtE.root r _)))).2 (by omega)
    refine ⟨fun h => NodeL.mark (l1 h) (m0.1 0 (by decide)) (m0.2 h), (m0.1 1 (by decide)).trans l2, ⟨e, ps, w1, (m0.1 2 (by decide)).trans w2, (m0.1 3 (by decide)).trans w3, chain_of (fun k hk => ?_) w4⟩, l4, l5,
      LazyAt.mark (ge2 (by omega)) l6 fun j es h => m j es (.inr (.inl h)), LazyAt.mark (ge2 (by omega)) l7 fun j es h => m j es (.inr (.inr h))⟩
    have mm := mk (st % 2) (Nat.mod_lt _ (by decide))
    have hq := l5 (if st % 2 = 1 then (e, k) else (k, e)) (by rw [w1]; exact List.mem_map_of_mem hk)
    refine (mm.l k ?_).f32.1
    rcases Nat.mod_two_eq_zero_or_one st with h | h
    · rw [h] at hq ⊢; exact hq.1
    · rw [h] at hq ⊢; exact hq.2
  | .tip _, .join .., _, _, _, l, _ => l.elim
  | .join .., .tip _, _, _, _, l, _ => l.elim

/-! ### Changes in other nodes -/

theorem own_rng (hT : TabOK T) (small : T.tip0 ≤ 512) {j a : Nat} (h1 : 1 ≤ j) (h2 : j < 2 * T.tip0) (h : Own T j a) : (0x110000 ≤ a ∧ a < 0x118000) ∨ (0x190000 ≤ a ∧ a < srEntHi) ∨ (srTabLo ≤ a ∧ a < srTabHi) := by
  have h0 := hT.tip0
  rcases h with h | ⟨nd, h | h | h⟩
  · unfold Tab.sa at h; omega
  · have := (hT.eb j nd).2.2; omega
  · have := (hT.lb j nd).2.2; omega
  · have := (hT.ub j nd).2.2; omega

/-- A part that works in the nodes `S` keeps the memory of every other node. -/
theorem keep_own (hT : TabOK T) (small : T.tip0 ≤ 512) {S : Nat → Prop} {s u : MachineState} (h : ChgW T S s u) {j a : Nat} (h1 : 1 ≤ j) (h2 : j < 2 * T.tip0) (hj : ¬ S j) (ha : Own T j a) : gm u a = gm s a := by
  have hr := own_rng hT small h1 h2 ha
  have := hT.F
  refine h a (by unfold MEMORY_BYTES; omega) (by unfold Scr; omega) (by omega) fun j' a1 a2 hS ho => hj ?_
  rwa [hT.sep j j' a h1 h2 a1 a2 ha ho]

/-- All words of node `j`. -/
theorem keep_node (hT : TabOK T) (small : T.tip0 ≤ 512) {S : Nat → Prop} {s u : MachineState} (h : ChgW T S s u) {j : Nat} {es : List PEnt} (nd : T.Nd j) (hj : ¬ S j) (hl : es.length ≤ T.room j) : MkN T s u j es where
  v x hx := ⟨keep_own hT small h (by have := nd.1; omega) nd.2 hj (.inr ⟨nd, .inl ⟨by omega, by omega⟩⟩), keep_own hT small h (by have := nd.1; omega) nd.2 hj (.inr ⟨nd, .inl ⟨by omega, by omega⟩⟩)⟩
  l x hx := .inl (keep_own hT small h (by have := nd.1; omega) nd.2 hj (.inr ⟨nd, .inl ⟨by omega, by omega⟩⟩))
  b y hy := keep_own hT small h (by have := nd.1; omega) nd.2 hj (.inr ⟨nd, .inr (.inl ⟨by omega, by omega⟩)⟩)

/-! ### Twins -/

theorem key_iff {s : MachineState} {eb : Nat} {es : List PEnt} (h : EntsAt s eb es) {x y : Nat} (hx : x < es.length) (hy : y < es.length) :
    keyAt s eb x = keyAt s eb y ↔ (es.getD x default).v = (es.getD y default).v := by
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := h x hx
  obtain ⟨⟨b1, b2, b3⟩, -⟩ := h y hy
  unfold keyAt
  rw [a1, a2, b1, b2]
  constructor
  · intro e
    have q1 := (nodeLo1 (es.getD x default).v).isLt
    have q2 := (nodeLo1 (es.getD y default).v).isLt
    exact S2795.node_eq_of_parts (BitVec.eq_of_toNat_eq (by omega)) (BitVec.eq_of_toNat_eq (by omega)) (a3.trans b3.symm)
  · intro e; rw [e]

theorem dup_iff {s : MachineState} {eb : Nat} {es : List PEnt} (h : EntsAt s eb es) {x : Nat} (hx : x < es.length) : Dup (keyAt s eb) es.length x ↔ Twin es x := by
  have gv : ∀ y (hy : y < es.length), (es.map PEnt.v)[y]'(by simpa using hy) = (es.getD y default).v := fun y hy => by rw [List.getElem_map, List.getD_eq_getElem _ _ hy]
  unfold Twin
  rw [Nat.lt_iff_add_one_le, ← List.duplicate_iff_two_le_count, List.duplicate_iff_exists_distinct_get]
  constructor
  · rintro ⟨y, hy, ne, e⟩
    rw [key_iff h hy hx] at e
    rcases lt_or_gt_of_ne ne with l | l
    · exact ⟨⟨y, by simpa using hy⟩, ⟨x, by simpa using hx⟩, l, by simpa [gv y hy] using e.symm, by simpa using (gv x hx).symm⟩
    · exact ⟨⟨x, by simpa using hx⟩, ⟨y, by simpa using hy⟩, l, by simpa using (gv x hx).symm, by simpa [gv y hy] using e.symm⟩
  · rintro ⟨⟨n, hn⟩, ⟨m, hm⟩, l, e1, e2⟩
    have hn' : n < es.length := by simpa using hn
    have hm' : m < es.length := by simpa using hm
    have l : n < m := l
    rw [List.get_eq_getElem, gv n hn'] at e1
    rw [List.get_eq_getElem, gv m hm'] at e2
    by_cases c : n = x
    · exact ⟨m, hm', by omega, (key_iff h hm' hx).2 e2.symm⟩
    · exact ⟨n, hn', c, (key_iff h hn' hx).2 e1.symm⟩

theorem nodup_iff (es : List PEnt) : (es.map PEnt.v).Nodup ↔ ∀ x < es.length, ¬ Twin es x := by
  rw [List.nodup_iff_forall_not_duplicate]
  unfold Twin
  constructor
  · intro h x _ c; exact h _ (List.duplicate_iff_two_le_count.2 c)
  · intro h v c
    obtain ⟨x, hx, e⟩ := List.getElem_of_mem c.mem
    have hx' : x < es.length := by simpa using hx
    refine h x hx' ?_
    have : (es.getD x default).v = v := by rw [← e, List.getElem_map, List.getD_eq_getElem _ _ hx']
    rw [this]; exact List.duplicate_iff_two_le_count.1 c

theorem twins_iff : ∀ (st : PSt) (i : Nat), st.twins = false ↔ ∀ j es, AtE st i j es → (es.map PEnt.v).Nodup
  | .tip es, i => by
    simp only [PSt.twins, Bool.not_eq_false', decide_eq_true_eq]
    exact ⟨fun h j e he => he.2 ▸ h, fun h => h i es ⟨rfl, rfl⟩⟩
  | .join es l r _ _, i => by
    simp only [PSt.twins, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, twins_iff l (2 * i), twins_iff r (2 * i + 1)]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩ j e (⟨-, rfl⟩ | h | h)
      exacts [h1, h2 j e h, h3 j e h]
    · exact fun h => ⟨⟨h i es (.inl ⟨rfl, rfl⟩), fun j e he => h j e (.inr (.inl he))⟩, fun j e he => h j e (.inr (.inr he))⟩

/-! ### The loop over all nodes -/

theorem log2_next {i : Nat} (h : 2 ≤ i) : i.log2 = if i = 2 ^ ((i - 1).log2 + 1) then (i - 1).log2 + 1 else (i - 1).log2 := by
  have a1 := Nat.log2_self_le (by omega : i - 1 ≠ 0)
  have a2 := Nat.lt_log2_self (n := i - 1)
  split_ifs with c
  · conv_lhs => rw [c]
    exact Nat.log2_two_pow
  · exact (Nat.log2_eq_iff (by omega)).2 ⟨by omega, by omega⟩

/-- Before the level test at node `i`. -/
structure Lvl (T : Tab) (s : MachineState) (i : Nat) : Prop where
  s0 : s.getReg .x8 = BitVec.ofNat 64 i
  s1 : s.getReg .x9 = BitVec.ofNat 64 (T.tb + 64 * (i - 1).log2)
  s11 : s.getReg .x27 = BitVec.ofNat 64 (2 ^ ((i - 1).log2 + 1))

theorem lg_le {i : Nat} (h1 : 1 ≤ i) (h : i < 2048) : i.log2 < 11 := (Nat.log2_lt (by omega)).2 h

/-- The level test (instructions `p` to `p + 2`): the row of node `i` (`MSteps`). -/
theorem lvlSM {p : Nat} (v1 : ∀ s : MachineState, s.pc = ad b p → ∃ t, StpM M image b 1 (if s.getReg .x8 = s.getReg .x27 then p + 1 else p + 3) [] s t ∧ ∀ a, t.getMem a = s.getMem a)
    (v2 : ∀ s : MachineState, s.pc = ad b (p + 1) → ∃ t, StpM M image b 2 (p + 3) [.x9, .x27] s t ∧ t.getReg .x27 = s.getReg .x27 <<< 1 ∧ t.getReg .x9 = s.getReg .x9 + 64#64 ∧ ∀ a, t.getMem a = s.getMem a)
    {s : MachineState} {i : Nat} (hpc : s.pc = ad b p) (L : Lvl T s i) (h2 : 2 ≤ i) (hi : i < 2048) :
    ∃ t k, k ≤ 3 ∧ StpM M image b k (p + 3) [.x9, .x27] s t ∧ AtN T t i ∧ t.getReg .x27 = BitVec.ofNat 64 (2 ^ (i.log2 + 1)) ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t, h, m⟩ := v1 s hpc
  have lg := log2_next h2
  have l10 := lg_le (by omega) (by omega : i - 1 < 2048)
  have p2 : 2 ^ ((i - 1).log2 + 1) ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) (by omega)
  have ce : s.getReg .x8 = s.getReg .x27 ↔ i = 2 ^ ((i - 1).log2 + 1) := by
    rw [L.s0, L.s11]
    refine ⟨fun e => ?_, fun e => by rw [← e]⟩
    have := congrArg BitVec.toNat e
    rwa [tn (by unfold MEMORY_BYTES; omega), tn (by unfold MEMORY_BYTES; omega)] at this
  by_cases c : i = 2 ^ ((i - 1).log2 + 1)
  · rw [if_pos (ce.2 c)] at h
    rw [if_pos c] at lg
    obtain ⟨u, h', e27, e9, m'⟩ := v2 t h.pc
    refine ⟨u, 1 + 2, le_rfl, h.trans h' _, ⟨?_, ?_⟩, ?_, fun a => (m' a).trans (m a)⟩
    · rw [h'.keep .x8, h.keep .x8, L.s0]
    · rw [e9, h.keep .x9, L.s1]; unfold Tab.row; rw [lg, ad8]; congr 1
    · rw [e27, h.keep .x27, L.s11, lg]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, pow_succ 2 ((i - 1).log2 + 1), pow_one]
      omega
  · rw [if_neg fun e => c (ce.1 e)] at h
    rw [if_neg c] at lg
    refine ⟨t, 1, by decide, ⟨h.run, h.pc, h.regs.mono (by simp)⟩, ⟨?_, ?_⟩, ?_, m⟩
    · rw [h.keep .x8, L.s0]
    · rw [h.keep .x9, L.s1]; unfold Tab.row; rw [lg]
    · rw [h.keep .x27, L.s11, lg]

/-- The level test (instructions `p` to `p + 2`): the row of node `i`. -/
theorem lvlS {p : Nat} (v1 : ∀ s : MachineState, s.pc = ad b p → ∃ t, Stp image b 1 (if s.getReg .x8 = s.getReg .x27 then p + 1 else p + 3) [] s t ∧ ∀ a, t.getMem a = s.getMem a)
    (v2 : ∀ s : MachineState, s.pc = ad b (p + 1) → ∃ t, Stp image b 2 (p + 3) [.x9, .x27] s t ∧ t.getReg .x27 = s.getReg .x27 <<< 1 ∧ t.getReg .x9 = s.getReg .x9 + 64#64 ∧ ∀ a, t.getMem a = s.getMem a)
    {s : MachineState} {i : Nat} (hpc : s.pc = ad b p) (L : Lvl T s i) (h2 : 2 ≤ i) (hi : i < 2048) :
    ∃ t k, k ≤ 3 ∧ Stp image b k (p + 3) [.x9, .x27] s t ∧ AtN T t i ∧ t.getReg .x27 = BitVec.ofNat 64 (2 ^ (i.log2 + 1)) ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t, k, hk, h, r⟩ := lvlSM (M := M_any)
    (fun s hp => by obtain ⟨t, h, m⟩ := v1 s hp; exact ⟨t, ⟨Steps.toMSteps_any h.run, h.pc, h.regs⟩, m⟩)
    (fun s hp => by obtain ⟨t, h, r⟩ := v2 s hp; exact ⟨t, ⟨Steps.toMSteps_any h.run, h.pc, h.regs⟩, r⟩)
    hpc L h2 hi
  exact ⟨t, k, hk, h.toStp, r⟩

theorem srtC_mono {m n : Nat} (h : m ≤ n) : srtC m ≤ srtC n := by
  unfold srtC
  have := Nat.mul_le_mul (Nat.clog_mono_right 2 h) (by omega : 16 * m + 21 ≤ 16 * n + 21)
  omega

theorem cc_le (hT : TabOK T) (hL : Lim T) {i : Nat} (hi : T.Nd i) : cc T i ≤ T.room i ∧ cc T i ≤ 22528 := by
  unfold cc Tab.room
  have := hT.R
  split_ifs with h
  · have := hL.cap i hi h; omega
  · omega

/-- Registers that the loop may change. -/
abbrev twCl : List Reg := [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x25, .x27, .x28, .x29, .x30, .x31]

theorem tw_sub : (∀ r ∈ leafClob, r ∈ twCl) ∧ ∀ r ∈ [Reg.x1, .x5, .x25], r ∈ twCl := by decide

/-- `MS_MARK` is the same. -/
def KM (s u : MachineState) : Prop := ∀ a, 0x124000 ≤ a → a < 0x130000 → gm u a = gm s a

/-- Lists of the lazy phase are within their limits. -/
def Small (T : Tab) (st : PSt) : Prop := ∀ j es, AtE st 1 j es → j ≠ 1 → es.length ≤ cc T j

/-- Twin sorting uses only the entry and sorting areas and one frame word.
In particular it never touches the difference table or retained prefixes. -/
abbrev twWr (T : Tab) := [(0x1000, 0x1060), (0x110000, RETRY_END), (T.F + 112, T.F + 144)]

theorem twWr_sub {s u : MachineState} (h : MemEqOutside (twWr T) s u) : MemEqOutside (Wr T) s u :=
  out_sub h (by
    simp only [twWr, Wr, WrB, RETRY_END, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
    omega)

/-- Own cycles of the twin check of `N` nodes from `i` on, parameterized by sort cost `sC`. -/
def twCOf (sC : Nat → Nat) (T : Tab) : Nat → Nat → Nat
  | 0, _ => 0
  | N + 1, i => sC (cc T i) + 25 + twCOf sC T N (i + 1)

theorem twCOf_std (T : Tab) : ∀ n i, twCOf sCStd T n i = twC T n i
  | 0, _ => rfl
  | n + 1, i => by
    rw [twCOf, twC, twCOf_std T n (i + 1)]
    unfold srtC sCStd
    omega

private theorem sim_pure_bind_flat {M : MemPred} {I : SimImpl M} {image : Image} {s : MachineState}
    {m₁ m₂ : Nat} {P₁ : MachineState → ExecCost → Prop} {Q : MachineState → ExecCost → Prop}
    (h₁ : I.Run image s (pure ()) m₁ (fun t _ c₁ => P₁ t c₁))
    (h₂ : ∀ t c₁, P₁ t c₁ → c₁.steps ≤ m₁ →
      I.Run image t (pure ()) m₂ (fun u _ c₂ => Q u (c₁.add c₂))) :
    I.Run image s (pure ()) (m₁ + m₂) (fun u _ c => Q u c) := by
  have h := I.bind_var (ideal₁ := pure ()) (ideal₂ := fun _ => pure ())
    (m₁ := m₁) (M' := m₁ + m₂) (m₂ := fun _ _ _ => m₂)
    h₁ (Nat.le_add_right _ _) (fun _ _ _ _ hs => Nat.add_le_add_right hs m₂)
    (fun t _ c₁ hp hs => h₂ t c₁ hp hs)
  rw [pure_bind] at h
  exact I.conseq h le_rfl fun u _ c ⟨_, _, c₁, c₂, _, _, hq, _, hceq⟩ _ => hceq ▸ hq

/-- `m1_row` to the next node, or to `m2_start` (116) at a twin (`SimImpl` + `SortOps`). -/
theorem rowSI {I : SimImpl M} {δ : Nat} {dead : Prop} {sC : Nat → Nat}
    (hc : WalkCold image b T δ dead) (hso : SortOps I image b sC)
    (hT : TabOK T) (hM : TabM M T) (hL : Lim T) {c : Ctx} {β n k x : Nat} {tl tr : Tr} {st : PSt}
    (f : Fits T c (.join β n tl tr) 1 k x) (sm : Small T st) {s : MachineState} {i : Nat} (E : Env T s)
    (la : LazyAt T s (.join β n tl tr) 1 0 st) (nd : T.Nd i) (hA : AtN T s i) (hpc : s.pc = ad b 74) :
    I.Run image s (pure ()) (sC (cc T i) + 19 + δ) fun u _ cst =>
      cst.cycles ≤ sC (cc T i) + 19 + δ ∧ cst.blocks = 0 ∧ cst.calls = 0 ∧
      Env T u ∧ LazyAt T u (.join β n tl tr) 1 0 st ∧ RegsPreserved twCl s u ∧ (MemEqOutside (twWr T) s u ∧ KM s u) ∧
      u.getReg .x8 = s.getReg .x8 ∧ u.getReg .x9 = s.getReg .x9 ∧ u.getReg .x27 = s.getReg .x27 ∧
      (u.pc = ad b 79 ∧ (∀ es, AtE st 1 i es → (es.map PEnt.v).Nodup) ∨
       u.pc = ad b 116 ∧ ∃ es, AtE st 1 i es ∧ ¬ (es.map PEnt.v).Nodup) := by
  classical
  obtain ⟨t8, t512⟩ := hT.tip0
  obtain ⟨F8, F0, F1⟩ := hT.F
  have i2 := nd.1
  have i3 := nd.2
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨es, he⟩ := AtE.ex f la (sub_one i (by omega)) nd.2
  obtain ⟨rd, N⟩ := LazyAt.node le_rfl la he (by omega)
  have c1 := cc_le hT hL nd
  have c2 := sm i es he (by omega)
  have sh : s.getReg .x22 + s.getReg .x8 <<< 5 = BitVec.ofNat 64 (Tab.sa i) := by
    rw [E.s6, hA.1]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Tab.sa]
    omega
  obtain ⟨s1, h1, e25, m1⟩ := tRM (M := M) hc.search s hpc (by rw [sh]; exact hM.okLo (by unfold Tab.sa; omega) (by unfold Tab.sa; omega))
  rw [sh, N.cnt] at e25
  obtain ⟨s2, r2, q2, ra2, g2, m2⟩ := callSM1 (M := M) (i := 77) hc.search (by decide) rfl rfl s1 h1.pc
  have q2' : s2.pc = ad b 495 := by rw [q2]; unfold ad; rw [BitVec.add_assoc]; rfl
  have k2 : ∀ r ∉ [Reg.x1, .x5, .x25], s2.getReg r = s.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [g2 r (by simp [hr]), h1.regs r (by simp [hr])]
  have mm : ∀ a, s2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have E2 : Env T s2 := Env.out (rs := []) E hT (fun r hr => k2 r (by revert r; decide)) (fun a _ => mm a) (by simp) (by simp)
  have N2 : EntsAt s2 (T.eb i) es := fun y hy => by
    have := N.ents y hy
    unfold EntAt Val lw at this ⊢
    simpa only [mm] using this
  have htw := walkTwinsI hc hso hT hM E2 nd ⟨(k2 _ (by decide)).trans hA.1, (k2 _ (by decide)).trans hA.2⟩ q2'
    ((g2 _ (by decide)).trans e25) (by omega) (by omega) (fun j hj => by
      have hu := N.us j hj
      have hw := (s.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + 16))).isLt
      unfold fld lw at hu
      unfold lw
      rw [mm]
      rcases hu with hz | ⟨ho, -⟩ <;> omega)
  have hsC : sC es.length ≤ sC (cc T i) := hso.mono c2
  have hmid : I.Run image s2 (pure ()) ((14 + δ + sC es.length) + 1) fun u _ cst =>
      cst.cycles ≤ sC (cc T i) + 15 + δ ∧ cst.blocks = 0 ∧ cst.calls = 0 ∧
      Env T u ∧ LazyAt T u (.join β n tl tr) 1 0 st ∧ RegsPreserved twCl s u ∧ (MemEqOutside (twWr T) s u ∧ KM s u) ∧
      u.getReg .x8 = s.getReg .x8 ∧ u.getReg .x9 = s.getReg .x9 ∧ u.getReg .x27 = s.getReg .x27 ∧
      (u.pc = ad b 79 ∧ (∀ es, AtE st 1 i es → (es.map PEnt.v).Nodup) ∨
       u.pc = ad b 116 ∧ ∃ es, AtE st 1 i es ∧ ¬ (es.map PEnt.v).Nodup) := by
    refine sim_pure_bind_flat htw ?_
    rintro u c1 ⟨hcy1, hbl1, hcl1, x17, tE, pu, ru, ou⟩ _
    rw [ra2, adEven1 hc.search] at pu
    obtain ⟨v, h4, m4⟩ := tR2M (M := M) hc.search u pu
    refine I.conseq (I.of_steps_val () h4.run) le_rfl fun v' _ c2 hres _ => ?_
    rcases hres with ⟨rfl, -, rfl⟩
    obtain ⟨e8, e0, e1⟩ := (hT.eb i nd).2
    have oW : MemEqOutside (twWr T) s u := fun a ha => by
      rw [out_sub ou ?_ a ha, mm]
      have : RETRY_END = 0x610000 := rfl
      have : MS_SA = 0x146000 := rfl
      have : MS_HN = 0x172000 := rfl
      have : MS_SB = 0x58c000 := rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
      omega
    have ku : ∀ r ∉ twCl, u.getReg r = s.getReg r := fun r hr => by
      rw [ru r (fun h => hr (tw_sub.1 r h)), k2 r (fun h => hr (tw_sub.2 r h))]
    have keep : ∀ r ∈ [Reg.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x27], u.getReg r = s.getReg r := fun r hr => by
      rw [ru r (by revert r; decide), k2 r (by revert r; decide)]
    have tb := hT.tbo
    have ow : ∀ a, a ≤ MEMORY_BYTES → ((0x110000 ≤ a ∧ a < 0x146000) ∨ (0x172000 ≤ a ∧ a < 0x58c000) ∨ (0x5b8000 ≤ a ∧ a < srTabHi)) → (a < T.eb i ∨ T.eb i + 24 * es.length ≤ a) → gm u a = gm s a := fun a h1 h2 h3 => by
      refine (out_at ou h1 ?_).trans (mm _)
      have : MS_SA = 0x146000 := rfl
      have : MS_HN = 0x172000 := rfl
      have : MS_SB = 0x58c000 := rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      omega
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
    have la' : LazyAt T u (.join β n tl tr) 1 0 st := LazyAt.mark (by unfold Ge; omega) la fun j es' hj => by
      obtain ⟨j1, j2, -⟩ := AtE.nd f la hj
      have dis : ∀ a, Own T j a → j ≠ i → a < T.eb i ∨ T.eb i + 24 * es.length ≤ a := fun a ha ne => by
        by_contra hh
        exact ne (hT.sep j i a j1 j2 (by omega) nd.2 ha (.inr ⟨nd, .inl ⟨by omega, by omega⟩⟩))
      refine ⟨fun z hz => ow _ (by unfold Tab.sa; omega) (by unfold Tab.sa; omega) (by unfold Tab.sa; omega), fun hj1 => ?_⟩
      have ndj : T.Nd j := ⟨by omega, j2⟩
      obtain ⟨rd', N'⟩ := LazyAt.node le_rfl la hj hj1
      have rj := N'.room
      obtain ⟨b8, b0, b1⟩ := (hT.eb j ndj).2
      obtain ⟨l8, l0, l1⟩ := (hT.lb j ndj).2
      have lbS : ∀ y < 2 ^ T.bt j, gm u (T.lb j + 8 * y) = gm s (T.lb j + 8 * y) := fun y hy => ow _ (by omega) (by omega) (by omega)
      by_cases ji : j = i
      · subst ji
        have le : es'.length = es.length := by
          have rn := N.room
          have q := congrArg BitVec.toNat (N'.cnt.symm.trans N.cnt)
          rwa [tn (by omega), tn (by omega)] at q
        refine ⟨fun y hy => ?_, fun y hy => ?_, lbS⟩
        · obtain ⟨t0, t1, -⟩ := tE y (by omega)
          exact ⟨t0.trans (mm _), t1.trans (mm _)⟩
        · obtain ⟨-, -, t2⟩ := tE y (by omega)
          have N2' : EntsAt s2 (T.eb j) es' := fun y hy => by
            have := N'.ents y hy
            unfold EntAt Val lw at this ⊢
            simpa only [mm] using this
          by_cases d : Dup (keyAt s2 (T.eb j)) es.length y
          · right
            rw [if_pos d, mm] at t2
            exact ⟨t2, (dup_iff N2' hy).1 (by rwa [le])⟩
          · left
            rw [if_neg d, mm] at t2
            exact t2.trans (by simp)
      · have nn : ∀ y < es'.length, ∀ z < 24, T.eb j + 24 * y + z < T.eb i ∨ T.eb i + 24 * es.length ≤ T.eb j + 24 * y + z := fun y hy z hz => dis _ (.inr ⟨ndj, .inl ⟨by omega, by omega⟩⟩) ji
        exact ⟨fun y hy => ⟨ow _ (by omega) (by omega) (nn y hy 0 (by decide)), ow _ (by omega) (by omega) (nn y hy 8 (by decide))⟩, fun y hy => .inl (ow _ (by omega) (by omega) (nn y hy 16 (by decide))), lbS⟩
    have kv : ∀ r, v'.getReg r = u.getReg r := fun r => h4.regs r (by simp)
    refine ⟨by simp only [ExecCost.add]; omega, by simp [ExecCost.add, hbl1], by simp [ExecCost.add, hcl1],
      Env.out (rs := []) Eu hT (fun r _ => kv r) (fun a _ => m4 a) (by simp) (by simp),
      LazyAt.mark (by unfold Ge; omega) la' (fun j es' _ => ⟨fun z _ => m4 _, fun _ => ⟨fun y _ => ⟨m4 _, m4 _⟩, fun y _ => .inl (m4 _), fun y _ => m4 _⟩⟩),
      fun r hr => (kv r).trans (ku r hr), ⟨fun a ha => (m4 a).trans (oW a ha), fun a h1 h2 => (m4 _).trans (ow a (by omega) (by omega) (by omega))⟩,
      (kv _).trans (keep _ (by simp)), (kv _).trans (keep _ (by simp)), (kv _).trans (keep _ (by simp)), ?_⟩
    have pv := h4.pc
    have nd' : (∃ j < es.length, Dup (keyAt s2 (T.eb i)) es.length j) ↔ ¬ (es.map PEnt.v).Nodup := by
      rw [nodup_iff]; push Not
      exact ⟨fun ⟨j, hj, d⟩ => ⟨j, hj, (dup_iff N2 hj).1 d⟩, fun ⟨j, hj, d⟩ => ⟨j, hj, (dup_iff N2 hj).2 d⟩⟩
    by_cases d : ∃ j < es.length, Dup (keyAt s2 (T.eb i)) es.length j
    · rw [if_pos d] at x17
      rw [x17, if_neg (by decide)] at pv
      exact .inr ⟨pv, es, he, nd'.1 d⟩
    · rw [if_neg d] at x17
      rw [x17, if_pos rfl] at pv
      refine .inl ⟨pv, fun es' he' => ?_⟩
      obtain ⟨rd', N'⟩ := LazyAt.node le_rfl la he' (by omega)
      have le : es'.length = es.length := by
        have rn' := N'.room
        have rn := N.room
        have q := congrArg BitVec.toNat (N'.cnt.symm.trans N.cnt)
        rwa [tn (by omega), tn (by omega)] at q
      rw [nodup_iff]
      intro y hy ty
      have N2' : EntsAt s2 (T.eb i) es' := fun y hy => by
        have := N'.ents y hy
        unfold EntAt Val lw at this ⊢
        simpa only [mm] using this
      exact d ⟨y, by omega, by have := (dup_iff N2' hy).2 ty; rwa [le] at this⟩
  exact I.conseq (I.steps_then (h1.run.trans r2) hmid) (by omega)
    fun v _ cst ⟨c', hP, _, hceq⟩ _ => by
      subst hceq
      refine ⟨by simp [ExecCost.add]; omega, by simp [ExecCost.add, hP.2.1], by simp [ExecCost.add, hP.2.2.1], hP.2.2.2⟩

/-- `m1_row` to the next node, or to `m2_start` (116) at a twin (`MSteps`). -/
theorem rowSM {δ : Nat} {dead : Prop} (hc : WalkCold image b T δ dead) (cs : CodeAt image (ad (ad b 495) 6) CODE_sort) (hT : TabOK T) (hM : TabM M T) (hL : Lim T) {c : Ctx} {β n k x : Nat} {tl tr : Tr} {st : PSt} (f : Fits T c (.join β n tl tr) 1 k x) (sm : Small T st) {s : MachineState} {i : Nat} (E : Env T s)
    (la : LazyAt T s (.join β n tl tr) 1 0 st) (nd : T.Nd i) (hA : AtN T s i) (hpc : s.pc = ad b 74) :
    ∃ u n' k', n' ≤ k' ∧ k' ≤ srtC (cc T i) + 5 + δ ∧ MSteps M image s n' k' u ∧ Env T u ∧ LazyAt T u (.join β n tl tr) 1 0 st ∧ RegsPreserved twCl s u ∧ (MemEqOutside (twWr T) s u ∧ KM s u) ∧
      u.getReg .x8 = s.getReg .x8 ∧ u.getReg .x9 = s.getReg .x9 ∧ u.getReg .x27 = s.getReg .x27 ∧
      (u.pc = ad b 79 ∧ (∀ es, AtE st 1 i es → (es.map PEnt.v).Nodup) ∨ u.pc = ad b 116 ∧ ∃ es, AtE st 1 i es ∧ ¬ (es.map PEnt.v).Nodup) := by
  classical
  obtain ⟨t8, t512⟩ := hT.tip0
  obtain ⟨F8, F0, F1⟩ := hT.F
  have i2 := nd.1
  have i3 := nd.2
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨es, he⟩ := AtE.ex f la (sub_one i (by omega)) nd.2
  obtain ⟨rd, N⟩ := LazyAt.node le_rfl la he (by omega)
  have c1 := cc_le hT hL nd
  have c2 := sm i es he (by omega)
  have sh : s.getReg .x22 + s.getReg .x8 <<< 5 = BitVec.ofNat 64 (Tab.sa i) := by
    rw [E.s6, hA.1]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Tab.sa]
    omega
  obtain ⟨s1, h1, e25, m1⟩ := tRM (M := M) hc.search s hpc (by rw [sh]; exact hM.okLo (by unfold Tab.sa; omega) (by unfold Tab.sa; omega))
  rw [sh, N.cnt] at e25
  obtain ⟨s2, r2, q2, ra2, g2, m2⟩ := callSM1 (M := M) (i := 77) hc.search (by decide) rfl rfl s1 h1.pc
  have q2' : s2.pc = ad b 495 := by rw [q2]; unfold ad; rw [BitVec.add_assoc]; rfl
  have k2 : ∀ r ∉ [Reg.x1, .x5, .x25], s2.getReg r = s.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [g2 r (by simp [hr]), h1.regs r (by simp [hr])]
  have mm : ∀ a, s2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have E2 : Env T s2 := Env.out (rs := []) E hT (fun r hr => k2 r (by revert r; decide)) (fun a _ => mm a) (by simp) (by simp)
  have N2 : EntsAt s2 (T.eb i) es := fun y hy => by
    have := N.ents y hy
    unfold EntAt Val lw at this ⊢
    simpa only [mm] using this
  obtain ⟨u, n', k', nk, kk, r3, x17, tE, tR3⟩ := walkTwinsM hc cs hT hM E2 nd ⟨(k2 _ (by decide)).trans hA.1, (k2 _ (by decide)).trans hA.2⟩ q2' ((g2 _ (by decide)).trans e25) (by omega) (by omega)
  obtain ⟨pu, ru, ou⟩ := tR3
  rw [ra2, adEven1 hc.search] at pu
  obtain ⟨e8, e0, e1⟩ := (hT.eb i nd).2
  have oW : MemEqOutside (twWr T) s u := fun a ha => by
    rw [out_sub ou ?_ a ha, mm]
    have : RETRY_END = 0x610000 := rfl
    have : MS_SA = 0x146000 := rfl
    have : MS_HN = 0x172000 := rfl
    have : MS_SB = 0x58c000 := rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
    omega
  have ku : ∀ r ∉ twCl, u.getReg r = s.getReg r := fun r hr => by
    rw [ru r (fun h => hr (tw_sub.1 r h)), k2 r (fun h => hr (tw_sub.2 r h))]
  have keep : ∀ r ∈ [Reg.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x27], u.getReg r = s.getReg r := fun r hr => by
    rw [ru r (by revert r; decide), k2 r (by revert r; decide)]
  have tb := hT.tbo
  have ow : ∀ a, a ≤ MEMORY_BYTES → ((0x110000 ≤ a ∧ a < 0x146000) ∨ (0x172000 ≤ a ∧ a < 0x58c000) ∨ (0x5b8000 ≤ a ∧ a < srTabHi)) → (a < T.eb i ∨ T.eb i + 24 * es.length ≤ a) → gm u a = gm s a := fun a h1 h2 h3 => by
    refine (out_at ou h1 ?_).trans (mm _)
    have : MS_SA = 0x146000 := rfl
    have : MS_HN = 0x172000 := rfl
    have : MS_SB = 0x58c000 := rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    omega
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
  have la' : LazyAt T u (.join β n tl tr) 1 0 st := LazyAt.mark (by unfold Ge; omega) la fun j es' hj => by
    obtain ⟨j1, j2, -⟩ := AtE.nd f la hj
    have dis : ∀ a, Own T j a → j ≠ i → a < T.eb i ∨ T.eb i + 24 * es.length ≤ a := fun a ha ne => by
      by_contra hh
      exact ne (hT.sep j i a j1 j2 (by omega) nd.2 ha (.inr ⟨nd, .inl ⟨by omega, by omega⟩⟩))
    refine ⟨fun z hz => ow _ (by unfold Tab.sa; omega) (by unfold Tab.sa; omega) (by unfold Tab.sa; omega), fun hj1 => ?_⟩
    have ndj : T.Nd j := ⟨by omega, j2⟩
    obtain ⟨rd', N'⟩ := LazyAt.node le_rfl la hj hj1
    have rj := N'.room
    obtain ⟨b8, b0, b1⟩ := (hT.eb j ndj).2
    obtain ⟨l8, l0, l1⟩ := (hT.lb j ndj).2
    have lbS : ∀ y < 2 ^ T.bt j, gm u (T.lb j + 8 * y) = gm s (T.lb j + 8 * y) := fun y hy => ow _ (by omega) (by omega) (by omega)
    by_cases ji : j = i
    · subst ji
      have le : es'.length = es.length := by
        have rn := N.room
        have q := congrArg BitVec.toNat (N'.cnt.symm.trans N.cnt)
        rwa [tn (by omega), tn (by omega)] at q
      refine ⟨fun y hy => ?_, fun y hy => ?_, lbS⟩
      · obtain ⟨t0, t1, -⟩ := tE y (by omega)
        exact ⟨t0.trans (mm _), t1.trans (mm _)⟩
      · obtain ⟨-, -, t2⟩ := tE y (by omega)
        have N2' : EntsAt s2 (T.eb j) es' := fun y hy => by
          have := N'.ents y hy
          unfold EntAt Val lw at this ⊢
          simpa only [mm] using this
        by_cases d : Dup (keyAt s2 (T.eb j)) es.length y
        · right
          rw [if_pos d, mm] at t2
          exact ⟨t2, (dup_iff N2' hy).1 (by rwa [le])⟩
        · left
          rw [if_neg d, mm] at t2
          exact t2.trans (by simp)
    · have nn : ∀ y < es'.length, ∀ z < 24, T.eb j + 24 * y + z < T.eb i ∨ T.eb i + 24 * es.length ≤ T.eb j + 24 * y + z := fun y hy z hz => dis _ (.inr ⟨ndj, .inl ⟨by omega, by omega⟩⟩) ji
      exact ⟨fun y hy => ⟨ow _ (by omega) (by omega) (nn y hy 0 (by decide)), ow _ (by omega) (by omega) (nn y hy 8 (by decide))⟩, fun y hy => .inl (ow _ (by omega) (by omega) (nn y hy 16 (by decide))), lbS⟩
  obtain ⟨v, h4, m4⟩ := tR2M (M := M) hc.search u pu
  have kv : ∀ r, v.getReg r = u.getReg r := fun r => h4.regs r (by simp)
  refine ⟨v, 3 + (1 + (n' + 1)), 3 + (1 + (k' + 1)), by omega, ?_, h1.run.trans (r2.trans (r3.trans h4.run)), Env.out (rs := []) Eu hT (fun r _ => kv r) (fun a _ => m4 a) (by simp) (by simp),
    LazyAt.mark (by unfold Ge; omega) la' (fun j es' _ => ⟨fun z _ => m4 _, fun _ => ⟨fun y _ => ⟨m4 _, m4 _⟩, fun y _ => .inl (m4 _), fun y _ => m4 _⟩⟩), fun r hr => (kv r).trans (ku r hr), ⟨fun a ha => (m4 a).trans (oW a ha), fun a h1 h2 => (m4 _).trans (ow a (by omega) (by omega) (by omega))⟩,
    (kv _).trans (keep _ (by simp)), (kv _).trans (keep _ (by simp)), (kv _).trans (keep _ (by simp)), ?_⟩
  · have := srtC_mono c2
    change k' ≤ srtC es.length + δ at kk
    omega
  · have pv := h4.pc
    have nd' : (∃ j < es.length, Dup (keyAt s2 (T.eb i)) es.length j) ↔ ¬ (es.map PEnt.v).Nodup := by
      rw [nodup_iff]; push Not
      exact ⟨fun ⟨j, hj, d⟩ => ⟨j, hj, (dup_iff N2 hj).1 d⟩, fun ⟨j, hj, d⟩ => ⟨j, hj, (dup_iff N2 hj).2 d⟩⟩
    by_cases d : ∃ j < es.length, Dup (keyAt s2 (T.eb i)) es.length j
    · rw [if_pos d] at x17
      rw [x17, if_neg (by decide)] at pv
      exact .inr ⟨pv, es, he, nd'.1 d⟩
    · rw [if_neg d] at x17
      rw [x17, if_pos rfl] at pv
      refine .inl ⟨pv, fun es' he' => ?_⟩
      -- any list at this node has the same memory
      obtain ⟨rd', N'⟩ := LazyAt.node le_rfl la he' (by omega)
      have le : es'.length = es.length := by
        have rn' := N'.room
        have rn := N.room
        have q := congrArg BitVec.toNat (N'.cnt.symm.trans N.cnt)
        rwa [tn (by omega), tn (by omega)] at q
      rw [nodup_iff]
      intro y hy ty
      have N2' : EntsAt s2 (T.eb i) es' := fun y hy => by
        have := N'.ents y hy
        unfold EntAt Val lw at this ⊢
        simpa only [mm] using this
      exact d ⟨y, by omega, by have := (dup_iff N2' hy).2 ty; rwa [le] at this⟩

/-- `m1_row` to the next node, or to `m2_start` (116) at a twin. -/
theorem rowS {δ : Nat} (hc : WalkAt image b T δ) (hT : TabOK T) (hL : Lim T) {c : Ctx} {β n k x : Nat} {tl tr : Tr} {st : PSt} (f : Fits T c (.join β n tl tr) 1 k x) (sm : Small T st) {s : MachineState} {i : Nat} (E : Env T s)
    (la : LazyAt T s (.join β n tl tr) 1 0 st) (nd : T.Nd i) (hA : AtN T s i) (hpc : s.pc = ad b 74) :
    ∃ u n' k', n' ≤ k' ∧ k' ≤ srtC (cc T i) + 5 + δ ∧ Steps image s n' k' u ∧ Env T u ∧ LazyAt T u (.join β n tl tr) 1 0 st ∧ RegsPreserved twCl s u ∧ (MemEqOutside (twWr T) s u ∧ KM s u) ∧
      u.getReg .x8 = s.getReg .x8 ∧ u.getReg .x9 = s.getReg .x9 ∧ u.getReg .x27 = s.getReg .x27 ∧
      (u.pc = ad b 79 ∧ (∀ es, AtE st 1 i es → (es.map PEnt.v).Nodup) ∨ u.pc = ad b 116 ∧ ∃ es, AtE st 1 i es ∧ ¬ (es.map PEnt.v).Nodup) := by
  obtain ⟨u, n', k', h1, h2, h3, r⟩ := rowSM hc.toCold hc.codeSort hT (tabM_any T) hL f sm E la nd hA hpc
  exact ⟨u, n', k', h1, h2, h3.toSteps, r⟩

/-- The end of a loop over the nodes: `addi s0,s0,1`, `slli t0,s4,1`, `bltu`. -/
theorem endC {s : MachineState} (hT : TabOK T) (E : Env T s) {i : Nat} (hi : i < 2 * T.tip0) (h8 : s.getReg .x8 = BitVec.ofNat 64 i) :
    ((s.getReg .x8 + 1#64).toNat < (s.getReg .x20 <<< 1).toNat ↔ i + 1 < 2 * T.tip0) ∧ s.getReg .x8 + 1#64 = BitVec.ofNat 64 (i + 1) := by
  have := hT.tip0
  refine ⟨?_, by rw [h8]; exact ad8 _ _⟩
  rw [h8, E.s4, BitVec.toNat_shiftLeft, ad8 i 1, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- One round of `m1_level` (`SimImpl` + `SortOps`). -/
theorem twRI {I : SimImpl M} {δ : Nat} {dead : Prop} {sC : Nat → Nat}
    (hc : WalkCold image b T δ dead) (hso : SortOps I image b sC)
    (hT : TabOK T) (hM : TabM M T) (hL : Lim T) {c : Ctx} {β n k x : Nat} {tl tr : Tr} {st : PSt}
    (f : Fits T c (.join β n tl tr) 1 k x) (sm : Small T st) {s : MachineState} {i : Nat}
    (i2 : 2 ≤ i) (i3 : i < 2 * T.tip0) (E : Env T s) (la : LazyAt T s (.join β n tl tr) 1 0 st) (L : Lvl T s i) (hpc : s.pc = ad b 71) :
    I.Run image s (pure ()) (sC (cc T i) + 25 + δ) fun u _ cst =>
      cst.cycles ≤ sC (cc T i) + 25 + δ ∧ cst.blocks = 0 ∧ cst.calls = 0 ∧
      Env T u ∧ LazyAt T u (.join β n tl tr) 1 0 st ∧ RegsPreserved twCl s u ∧ (MemEqOutside (twWr T) s u ∧ KM s u) ∧
      (u.pc = ad b (if i + 1 < 2 * T.tip0 then 71 else 82) ∧ Lvl T u (i + 1) ∧ (∀ es, AtE st 1 i es → (es.map PEnt.v).Nodup) ∨
       u.pc = ad b 116 ∧ ∃ es, AtE st 1 i es ∧ ¬ (es.map PEnt.v).Nodup) := by
  have h0 := hT.tip0
  obtain ⟨s1, k1, hk1, h1, A1, e27, m1⟩ := lvlSM (M := M) (p := 71) (fun s h => tVM hc.search s h) (fun s h => tV2M hc.search s h) hpc L i2 (by omega)
  have E1 : Env T s1 := Env.out (rs := []) E hT (fun r hr => h1.regs r (by revert r; decide)) (fun a _ => m1 a) (by simp) (by simp)
  have la1 : LazyAt T s1 (.join β n tl tr) 1 0 st := LazyAt.mark (by unfold Ge; omega) la fun j es' _ => ⟨fun z _ => m1 _, fun _ => ⟨fun y _ => ⟨m1 _, m1 _⟩, fun y _ => .inl (m1 _), fun y _ => m1 _⟩⟩
  have hrow := rowSI hc hso hT hM hL f sm E1 la1 ⟨i2, i3⟩ A1 h1.pc
  have hmid : I.Run image s1 (pure ()) ((sC (cc T i) + 19 + δ) + 3) fun u _ cst =>
      cst.cycles ≤ sC (cc T i) + 22 + δ ∧ cst.blocks = 0 ∧ cst.calls = 0 ∧
      Env T u ∧ LazyAt T u (.join β n tl tr) 1 0 st ∧ RegsPreserved twCl s u ∧ (MemEqOutside (twWr T) s u ∧ KM s u) ∧
      (u.pc = ad b (if i + 1 < 2 * T.tip0 then 71 else 82) ∧ Lvl T u (i + 1) ∧ (∀ es, AtE st 1 i es → (es.map PEnt.v).Nodup) ∨
       u.pc = ad b 116 ∧ ∃ es, AtE st 1 i es ∧ ¬ (es.map PEnt.v).Nodup) := by
    refine sim_pure_bind_flat (m₂ := 3) hrow ?_
    rintro u c1 ⟨hcy1, hbl1, hcl1, E2, la2, g2, ⟨o2, km⟩, x8, x9, x27, res⟩ _
    rcases res with ⟨pu, nd⟩ | ⟨pu, tw⟩
    · obtain ⟨v, h3, e8, m3⟩ := tNM (M := M) hc.search u pu
      refine I.conseq (I.of_steps_val () h3.run) le_rfl fun v' _ c2 ⟨hv', _, hc2⟩ _ => ?_
      subst hv' hc2
      have u8 : u.getReg .x8 = BitVec.ofNat 64 i := x8.trans A1.1
      obtain ⟨c1', c2'⟩ := endC hT E2 i3 u8
      refine ⟨by simp [ExecCost.add]; omega, by simp [ExecCost.add, hbl1], by simp [ExecCost.add, hcl1],
        Env.out (rs := []) E2 hT (fun r hr => h3.regs r (by revert r; decide)) (fun a _ => m3 a) (by simp) (by simp),
        LazyAt.mark (by unfold Ge; omega) la2 (fun j es' _ => ⟨fun z _ => m3 _, fun _ => ⟨fun y _ => ⟨m3 _, m3 _⟩, fun y _ => .inl (m3 _), fun y _ => m3 _⟩⟩),
        (h1.regs.trans g2 (c := twCl) (by decide) (by decide)).trans h3.regs (by decide) (by decide),
        ⟨fun a ha => (m3 a).trans ((o2 a ha).trans (m1 a)), fun a h1' h2' => (m3 _).trans ((km a h1' h2').trans (m1 _))⟩,
        .inl ⟨?_, ⟨e8.trans c2', ?_, ?_⟩, nd⟩⟩
      · rw [h3.pc]
        by_cases c : i + 1 < 2 * T.tip0
        · rw [if_pos c, if_pos (c1'.2 c)]
        · rw [if_neg c, if_neg fun h => c (c1'.1 h)]
      · rw [h3.keep .x9, x9, A1.2, Nat.add_sub_cancel]; rfl
      · rw [h3.keep .x27, x27, e27, Nat.add_sub_cancel]
    · refine I.conseq (I.of_steps_val () (MSteps.refl u)) (by decide) fun v' _ c2 ⟨hv', _, hc2⟩ _ => ?_
      subst hv' hc2
      exact ⟨by simp [ExecCost.add]; omega, by simp [ExecCost.add, hbl1], by simp [ExecCost.add, hcl1],
        E2, la2, h1.regs.trans g2 (c := twCl) (by decide) (by decide),
        ⟨fun a ha => (o2 a ha).trans (m1 a), fun a h1' h2' => (km a h1' h2').trans (m1 _)⟩,
        .inr ⟨pu, tw⟩⟩
  exact I.conseq (I.steps_then h1.run hmid) (by omega)
    fun v _ cst ⟨c', hP, _, hceq⟩ _ => by
      subst hceq
      refine ⟨by simp [ExecCost.add]; omega, by simp [ExecCost.add, hP.2.1], by simp [ExecCost.add, hP.2.2.1], hP.2.2.2⟩

/-- **`m1_level`**: the twin check of all nodes from `i` on (`SimImpl` + `SortOps`). -/
theorem twSI {I : SimImpl M} {δ : Nat} {dead : Prop} {sC : Nat → Nat}
    (hc : WalkCold image b T δ dead) (hso : SortOps I image b sC)
    (hT : TabOK T) (hM : TabM M T) (hL : Lim T) {c : Ctx} {β n k x : Nat} {tl tr : Tr} {st : PSt}
    (f : Fits T c (.join β n tl tr) 1 k x) (sm : Small T st) : ∀ (N : Nat) {s : MachineState} {i : Nat},
    i + (N + 1) = 2 * T.tip0 → 2 ≤ i → Env T s → LazyAt T s (.join β n tl tr) 1 0 st → Lvl T s i → s.pc = ad b 71 →
    I.Run image s (pure ()) (twCOf sC T (N + 1) i + δ * (N + 1)) fun u _ cst =>
      cst.cycles ≤ twCOf sC T (N + 1) i + δ * (N + 1) ∧ cst.blocks = 0 ∧ cst.calls = 0 ∧
      Env T u ∧ LazyAt T u (.join β n tl tr) 1 0 st ∧ RegsPreserved twCl s u ∧ (MemEqOutside (twWr T) s u ∧ KM s u) ∧
      (u.pc = ad b 82 ∧ (∀ j, i ≤ j → j < 2 * T.tip0 → ∀ es, AtE st 1 j es → (es.map PEnt.v).Nodup) ∨
       u.pc = ad b 116 ∧ ∃ j es, j ≠ 1 ∧ AtE st 1 j es ∧ ¬ (es.map PEnt.v).Nodup) := by
  intro N
  induction N with
  | zero =>
    intro s i hN i2 E la L hpc
    have h1 := twRI hc hso hT hM hL f sm i2 (by omega) E la L hpc
    have hbd : sC (cc T i) + 25 + δ ≤ twCOf sC T 1 i + δ * 1 := by
      simp only [twCOf]; omega
    refine I.conseq h1 hbd fun u _ cst ⟨hcy, hbl, hcl, E', la', g', o', res⟩ _ => ?_
    refine ⟨hcy.trans hbd, hbl, hcl, E', la', g', o', ?_⟩
    rcases res with ⟨p, -, d⟩ | ⟨p, es, d⟩
    · rw [if_neg (by omega)] at p
      exact .inl ⟨p, fun j j1 j2 => by obtain rfl : j = i := (by omega); exact d⟩
    · exact .inr ⟨p, i, es, by omega, d⟩
  | succ N ih =>
    intro s i hN i2 E la L hpc
    have h1 := twRI hc hso hT hM hL f sm i2 (by omega) E la L hpc
    have hbd : sC (cc T i) + 25 + δ + (twCOf sC T (N + 1) (i + 1) + δ * (N + 1)) ≤
        twCOf sC T (N + 1 + 1) i + δ * (N + 1 + 1) := by
      conv_rhs => rw [twCOf]
      simp only [Nat.mul_succ]; omega
    refine I.conseq (sim_pure_bind_flat (m₂ := twCOf sC T (N + 1) (i + 1) + δ * (N + 1)) h1 ?_)
      hbd (fun _ _ _ h _ => h)
    rintro u c1 ⟨hcy1, hbl1, hcl1, E2, la2, g2, o2, res⟩ _
    rcases res with ⟨p, L', d⟩ | ⟨p, es, d⟩
    · rw [if_pos (by omega)] at p
      refine I.conseq (ih (by omega) (by omega) E2 la2 L' p) le_rfl fun v _ c2 ⟨hcy2, hbl2, hcl2, E3, la3, g3, o3, a8⟩ _ => ?_
      refine ⟨by simp only [ExecCost.add]; omega,
        by simp [ExecCost.add, hbl1, hbl2], by simp [ExecCost.add, hcl1, hcl2],
        E3, la3, g2.trans g3 (by simp) (by simp),
        ⟨o2.1.trans o3.1, fun a h1' h2' => (o3.2 a h1' h2').trans (o2.2 a h1' h2')⟩, ?_⟩
      rcases a8 with ⟨q, d'⟩ | h
      · refine .inl ⟨q, fun j j1 j2 => ?_⟩
        rcases Nat.eq_or_lt_of_le j1 with rfl | l
        · exact d
        · exact d' j l j2
      · exact .inr h
    · refine I.conseq (I.of_steps_val () (MSteps.refl u)) (Nat.zero_le _) fun v _ c2 ⟨hv, _, hc2⟩ _ => ?_
      subst hv hc2
      exact ⟨by simp only [ExecCost.add]; omega,
        by simp [ExecCost.add, hbl1], by simp [ExecCost.add, hcl1],
        E2, la2, g2, o2, .inr ⟨p, i, es, by omega, d⟩⟩

/-- One round of `m1_level` (`MSteps`). -/
theorem twRM {δ : Nat} {dead : Prop} (hc : WalkCold image b T δ dead) (cs : CodeAt image (ad (ad b 495) 6) CODE_sort) (hT : TabOK T) (hM : TabM M T) (hL : Lim T) {c : Ctx} {β n k x : Nat} {tl tr : Tr} {st : PSt} (f : Fits T c (.join β n tl tr) 1 k x) (sm : Small T st) {s : MachineState} {i : Nat}
    (i2 : 2 ≤ i) (i3 : i < 2 * T.tip0) (E : Env T s) (la : LazyAt T s (.join β n tl tr) 1 0 st) (L : Lvl T s i) (hpc : s.pc = ad b 71) :
    ∃ u n' k', n' ≤ k' ∧ k' ≤ srtC (cc T i) + 11 + δ ∧ MSteps M image s n' k' u ∧ Env T u ∧ LazyAt T u (.join β n tl tr) 1 0 st ∧ RegsPreserved twCl s u ∧ (MemEqOutside (twWr T) s u ∧ KM s u) ∧
      (u.pc = ad b (if i + 1 < 2 * T.tip0 then 71 else 82) ∧ Lvl T u (i + 1) ∧ (∀ es, AtE st 1 i es → (es.map PEnt.v).Nodup) ∨ u.pc = ad b 116 ∧ ∃ es, AtE st 1 i es ∧ ¬ (es.map PEnt.v).Nodup) := by
  have h0 := hT.tip0
  obtain ⟨s1, k1, hk1, h1, A1, e27, m1⟩ := lvlSM (M := M) (p := 71) (fun s h => tVM hc.search s h) (fun s h => tV2M hc.search s h) hpc L i2 (by omega)
  have E1 : Env T s1 := Env.out (rs := []) E hT (fun r hr => h1.regs r (by revert r; decide)) (fun a _ => m1 a) (by simp) (by simp)
  have la1 : LazyAt T s1 (.join β n tl tr) 1 0 st := LazyAt.mark (by unfold Ge; omega) la fun j es' _ => ⟨fun z _ => m1 _, fun _ => ⟨fun y _ => ⟨m1 _, m1 _⟩, fun y _ => .inl (m1 _), fun y _ => m1 _⟩⟩
  obtain ⟨u, n', k', nk, kk, r2, E2, la2, g2, ⟨o2, km⟩, x8, x9, x27, res⟩ := rowSM hc cs hT hM hL f sm E1 la1 ⟨i2, i3⟩ A1 h1.pc
  have g : RegsPreserved twCl s u := (h1.regs).trans g2 (by decide) (by decide)
  have o : MemEqOutside (twWr T) s u := fun a ha => (o2 a ha).trans (m1 a)
  have km : KM s u := fun a h1 h2 => (km a h1 h2).trans (m1 _)
  rcases res with ⟨pu, nd⟩ | ⟨pu, tw⟩
  · obtain ⟨v, h3, e8, m3⟩ := tNM (M := M) hc.search u pu
    have u8 : u.getReg .x8 = BitVec.ofNat 64 i := x8.trans A1.1
    obtain ⟨c1, c2⟩ := endC hT E2 i3 u8
    refine ⟨v, k1 + (n' + 3), k1 + (k' + 3), by omega, by omega, h1.run.trans (r2.trans h3.run), Env.out (rs := []) E2 hT (fun r hr => h3.regs r (by revert r; decide)) (fun a _ => m3 a) (by simp) (by simp),
      LazyAt.mark (by unfold Ge; omega) la2 (fun j es' _ => ⟨fun z _ => m3 _, fun _ => ⟨fun y _ => ⟨m3 _, m3 _⟩, fun y _ => .inl (m3 _), fun y _ => m3 _⟩⟩), g.trans h3.regs (by decide) (by decide),
      ⟨fun a ha => (m3 a).trans (o a ha), fun a h1 h2 => (m3 _).trans (km a h1 h2)⟩, .inl ⟨?_, ⟨e8.trans c2, ?_, ?_⟩, nd⟩⟩
    · rw [h3.pc]
      by_cases c : i + 1 < 2 * T.tip0
      · rw [if_pos c, if_pos (c1.2 c)]
      · rw [if_neg c, if_neg fun h => c (c1.1 h)]
    · rw [h3.keep .x9, x9, A1.2, Nat.add_sub_cancel]; rfl
    · rw [h3.keep .x27, x27, e27, Nat.add_sub_cancel]
  · exact ⟨u, k1 + n', k1 + k', by omega, by omega, h1.run.trans r2, E2, la2, g, ⟨o, km⟩, .inr ⟨pu, tw⟩⟩

/-- One round of `m1_level`. -/
theorem twR {δ : Nat} (hc : WalkAt image b T δ) (hT : TabOK T) (hL : Lim T) {c : Ctx} {β n k x : Nat} {tl tr : Tr} {st : PSt} (f : Fits T c (.join β n tl tr) 1 k x) (sm : Small T st) {s : MachineState} {i : Nat}
    (i2 : 2 ≤ i) (i3 : i < 2 * T.tip0) (E : Env T s) (la : LazyAt T s (.join β n tl tr) 1 0 st) (L : Lvl T s i) (hpc : s.pc = ad b 71) :
    ∃ u n' k', n' ≤ k' ∧ k' ≤ srtC (cc T i) + 11 + δ ∧ Steps image s n' k' u ∧ Env T u ∧ LazyAt T u (.join β n tl tr) 1 0 st ∧ RegsPreserved twCl s u ∧ (MemEqOutside (twWr T) s u ∧ KM s u) ∧
      (u.pc = ad b (if i + 1 < 2 * T.tip0 then 71 else 82) ∧ Lvl T u (i + 1) ∧ (∀ es, AtE st 1 i es → (es.map PEnt.v).Nodup) ∨ u.pc = ad b 116 ∧ ∃ es, AtE st 1 i es ∧ ¬ (es.map PEnt.v).Nodup) := by
  obtain ⟨u, n', k', h1, h2, h3, r⟩ := twRM hc.toCold hc.codeSort hT (tabM_any T) hL f sm i2 i3 E la L hpc
  exact ⟨u, n', k', h1, h2, h3.toSteps, r⟩

/-- **`m1_level`**: the twin check of all nodes from `i` on (`MSteps`). -/
theorem twSM {δ : Nat} {dead : Prop} (hc : WalkCold image b T δ dead) (cs : CodeAt image (ad (ad b 495) 6) CODE_sort) (hT : TabOK T) (hM : TabM M T) (hL : Lim T) {c : Ctx} {β n k x : Nat} {tl tr : Tr} {st : PSt} (f : Fits T c (.join β n tl tr) 1 k x) (sm : Small T st) : ∀ (N : Nat) {s : MachineState} {i : Nat},
    i + (N + 1) = 2 * T.tip0 → 2 ≤ i → Env T s → LazyAt T s (.join β n tl tr) 1 0 st → Lvl T s i → s.pc = ad b 71 →
    ∃ u n' k', n' ≤ k' ∧ k' ≤ twC T (N + 1) i + δ * (N + 1) ∧ MSteps M image s n' k' u ∧ Env T u ∧ LazyAt T u (.join β n tl tr) 1 0 st ∧ RegsPreserved twCl s u ∧ (MemEqOutside (twWr T) s u ∧ KM s u) ∧
      (u.pc = ad b 82 ∧ (∀ j, i ≤ j → j < 2 * T.tip0 → ∀ es, AtE st 1 j es → (es.map PEnt.v).Nodup) ∨ u.pc = ad b 116 ∧ ∃ j es, j ≠ 1 ∧ AtE st 1 j es ∧ ¬ (es.map PEnt.v).Nodup) := by
  intro N
  induction N with
  | zero =>
    intro s i hN i2 E la L hpc
    obtain ⟨u, n', k', h1, h2, h3, h4, h5, h6, h7, h8⟩ := twRM hc cs hT hM hL f sm i2 (by omega) E la L hpc
    refine ⟨u, n', k', h1, by simpa [twC] using h2, h3, h4, h5, h6, h7, ?_⟩
    rcases h8 with ⟨p, -, d⟩ | ⟨p, es, d⟩
    · rw [if_neg (by omega)] at p
      exact .inl ⟨p, fun j j1 j2 => by obtain rfl : j = i := by omega
                                       exact d⟩
    · exact .inr ⟨p, i, es, by omega, d⟩
  | succ N ih =>
    intro s i hN i2 E la L hpc
    obtain ⟨u, n', k', h1, h2, h3, h4, h5, h6, h7, h8⟩ := twRM hc cs hT hM hL f sm i2 (by omega) E la L hpc
    rcases h8 with ⟨p, L', d⟩ | ⟨p, es, d⟩
    · rw [if_pos (by omega)] at p
      obtain ⟨v, n2, k2, a1, a2, a3, a4, a5, a6, a7, a8⟩ := ih (by omega) (by omega) h4 h5 L' p
      refine ⟨v, n' + n2, k' + k2, by omega, by rw [twC, Nat.mul_succ]; omega, h3.trans a3, a4, a5, h6.trans a6 (by simp) (by simp), ⟨h7.1.trans a7.1, fun a h1 h2 => (a7.2 a h1 h2).trans (h7.2 a h1 h2)⟩, ?_⟩
      rcases a8 with ⟨q, d'⟩ | h
      · refine .inl ⟨q, fun j j1 j2 => ?_⟩
        rcases Nat.eq_or_lt_of_le j1 with rfl | l
        · exact d
        · exact d' j l j2
      · exact .inr h
    · exact ⟨u, n', k', h1, by rw [twC, Nat.mul_succ]; omega, h3, h4, h5, h6, h7, .inr ⟨p, i, es, by omega, d⟩⟩

/-- **`m1_level`**: the twin check of all nodes from `i` on. -/
theorem twS {δ : Nat} (hc : WalkAt image b T δ) (hT : TabOK T) (hL : Lim T) {c : Ctx} {β n k x : Nat} {tl tr : Tr} {st : PSt} (f : Fits T c (.join β n tl tr) 1 k x) (sm : Small T st) : ∀ (N : Nat) {s : MachineState} {i : Nat},
    i + (N + 1) = 2 * T.tip0 → 2 ≤ i → Env T s → LazyAt T s (.join β n tl tr) 1 0 st → Lvl T s i → s.pc = ad b 71 →
    ∃ u n' k', n' ≤ k' ∧ k' ≤ twC T (N + 1) i + δ * (N + 1) ∧ Steps image s n' k' u ∧ Env T u ∧ LazyAt T u (.join β n tl tr) 1 0 st ∧ RegsPreserved twCl s u ∧ (MemEqOutside (twWr T) s u ∧ KM s u) ∧
      (u.pc = ad b 82 ∧ (∀ j, i ≤ j → j < 2 * T.tip0 → ∀ es, AtE st 1 j es → (es.map PEnt.v).Nodup) ∨ u.pc = ad b 116 ∧ ∃ j es, j ≠ 1 ∧ AtE st 1 j es ∧ ¬ (es.map PEnt.v).Nodup) := by
  intro N s i hN i2 E la L hpc
  obtain ⟨u, n', k', h1, h2, h3, r⟩ := twSM hc.toCold hc.codeSort hT (tabM_any T) hL f sm N hN i2 E la L hpc
  exact ⟨u, n', k', h1, h2, h3.toSteps, r⟩

end ShrincsGolfCandidate.S2769.Machine.Sr.Top

end E1SrTopTree

section E1SrTopPick

/-! # Tree search, part 6 (`SrTopPick.lean`): `ms_pick`, the chosen tree goes to the heap, parents before children

`Sel st i x j y e`: below entry `x` of node `i`, the chosen entry of node `j` is number `y`, and it is `e`. Before node `i` the heap has the index of every node whose parent is done, and the value of every
node that is done. -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Top

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {M : MemPred} {image : Image} {b : Word} {T : Tab} {c : Ctx}

/-! ### Entries of a subtree -/

theorem AtE.nd' : ∀ {t : Tr} {st : PSt} {i k x j : Nat} {es : List PEnt}, Fits T c t i k x → Wf t st → AtE st i j es → i ≤ j ∧ j < 2 * T.tip0 ∧ Sub i j
  | .tip _, .tip _, _, _, _, _, _, f, _, h => by obtain ⟨rfl, rfl⟩ := h; exact ⟨le_rfl, f.2.1, 0, by simp⟩
  | .join .., .join .., i, _, _, j, _, f, w, h => by
    obtain ⟨f1, f2, -, -, -, fl, fr⟩ := f
    rcases h with ⟨rfl, rfl⟩ | h | h
    · exact ⟨le_rfl, by omega, 0, by simp⟩
    · obtain ⟨a, a', k, e⟩ := AtE.nd' fl w.2.2.1 h
      exact ⟨by omega, a', k + 1, by rw [pow_succ, ← Nat.div_div_eq_div_mul, e]; omega⟩
    · obtain ⟨a, a', k, e⟩ := AtE.nd' fr w.2.2.2 h
      exact ⟨by omega, a', k + 1, by rw [pow_succ, ← Nat.div_div_eq_div_mul, e]; omega⟩
  | .tip _, .join .., _, _, _, _, _, _, w, _ => w.elim
  | .join .., .tip _, _, _, _, _, _, _, w, _ => w.elim

theorem EntT.node {s : MachineState} : ∀ {st : PSt} {i j : Nat} {es : List PEnt}, 2 ≤ i → EntT T s i st → AtE st i j es → EntsAt s (T.eb j) es ∧ es.length ≤ T.room j
  | .tip _, _, _, _, _, l, h => by obtain ⟨rfl, rfl⟩ := h; exact l
  | .join .., i, _, _, i2, l, h => by
    rcases h with ⟨rfl, rfl⟩ | h | h
    · exact l.1 (by omega)
    · exact EntT.node (by omega) l.2.1 h
    · exact EntT.node (by omega) l.2.2 h

theorem EntsAt.same {s u : MachineState} {eb : Nat} {es : List PEnt} (h : EntsAt s eb es) (m : ∀ x < es.length, ∀ z < 24, gm u (eb + 24 * x + z) = gm s (eb + 24 * x + z)) : EntsAt u eb es := fun x hx => by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := h x hx
  exact ⟨⟨(m x hx 0 (by decide)).trans h1, (m x hx 8 (by decide)).trans h2, h3⟩, (congrArg (fun w : Word => w.toNat % 2 ^ 32) (m x hx 16 (by decide))).trans h4, h5⟩

theorem EntT.same {s u : MachineState} : ∀ {st : PSt} {i : Nat}, EntT T s i st → (∀ j es, AtE st i j es → j ≠ 1 → ∀ x < es.length, ∀ z < 24, gm u (T.eb j + 24 * x + z) = gm s (T.eb j + 24 * x + z)) → 2 ≤ i → EntT T u i st
  | .tip es, i, l, m, i2 => ⟨EntsAt.same l.1 (m i es ⟨rfl, rfl⟩ (by omega)), l.2⟩
  | .join es _ _ _ _, i, l, m, i2 => ⟨fun h => ⟨EntsAt.same (l.1 h).1 (m i es (.inl ⟨rfl, rfl⟩) h), (l.1 h).2⟩, EntT.same l.2.1 (fun j e h => m j e (.inr (.inl h))) (by omega),
      EntT.same l.2.2 (fun j e h => m j e (.inr (.inr h))) (by omega)⟩

theorem LazyAt.ent {s : MachineState} : ∀ {t : Tr} {st : PSt} {i rd : Nat}, LazyAt T s t i rd st → EntT T s i st
  | .tip _, .tip _, _, _, l => ⟨l.1.ents, l.1.room⟩
  | .join .., .join .., _, _, l => ⟨fun h => ⟨(l.1 h).ents, (l.1 h).room⟩, LazyAt.ent l.2.2.2.2.2.1, LazyAt.ent l.2.2.2.2.2.2⟩
  | .tip _, .join .., _, _, l => l.elim
  | .join .., .tip _, _, _, l => l.elim

/-! ### The chosen entries -/

def Sel : PSt → Nat → Nat → Nat → Nat → PEnt → Prop
  | .tip es, i, x, j, y, e => j = i ∧ y = x ∧ e = es.getD x default
  | .join es l r _ _, i, x, j, y, e => (j = i ∧ y = x ∧ e = es.getD x default) ∨ Sel l (2 * i) (es.getD x default).li j y e ∨ Sel r (2 * i + 1) (es.getD x default).ri j y e

theorem Sel.at : ∀ {t : Tr} {st : PSt} {i x j y : Nat} {e : PEnt}, Wf t st → x < st.es.length → Sel st i x j y e → ∃ es, AtE st i j es ∧ y < es.length ∧ e = es.getD y default
  | .tip _, .tip es, _, _, _, _, _, _, hx, h => by obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨es, ⟨rfl, rfl⟩, hx, rfl⟩
  | .join .., .join es _ _ _ _, _, _, _, _, _, w, hx, h => by
    obtain ⟨-, a, b⟩ := w.1 _ (getD_mem hx)
    rcases h with ⟨rfl, rfl, rfl⟩ | h | h
    · exact ⟨es, .inl ⟨rfl, rfl⟩, hx, rfl⟩
    · obtain ⟨e, h1, h2⟩ := Sel.at w.2.2.1 a h; exact ⟨e, .inr (.inl h1), h2⟩
    · obtain ⟨e, h1, h2⟩ := Sel.at w.2.2.2 b h; exact ⟨e, .inr (.inr h1), h2⟩
  | .tip _, .join .., _, _, _, _, _, w, _, _ => w.elim
  | .join .., .tip _, _, _, _, _, _, w, _, _ => w.elim

/-- Every node below `i` has a chosen entry. -/
theorem Sel.ex : ∀ {t : Tr} {st : PSt} {i k x z j : Nat}, Fits T c t i k z → Wf t st → Sub i j → j < 2 * T.tip0 → ∃ y e, Sel st i x j y e
  | .tip _, .tip es, i, _, x, _, j, f, _, ⟨k, hk⟩, hj => by
    refine ⟨x, _, ?_, rfl, rfl⟩
    cases k with
    | zero => simpa using hk
    | succ k =>
      have h1 := Nat.div_mul_le_self j (2 ^ (k + 1))
      have h2 : 2 ≤ 2 ^ (k + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := k); omega
      rw [hk] at h1
      have := Nat.mul_le_mul_left i h2
      have := f.1
      omega
  | .join .., .join es l r _ _, i, _, x, _, j, f, w, ⟨k, hk⟩, hj => by
    obtain ⟨f1, f2, -, -, -, fl, fr⟩ := f
    cases k with
    | zero => exact ⟨x, _, .inl ⟨by simpa using hk, rfl, rfl⟩⟩
    | succ k =>
      rw [pow_succ, ← Nat.div_div_eq_div_mul] at hk
      rcases Nat.mod_two_eq_zero_or_one (j / 2 ^ k) with h | h
      · obtain ⟨y, e, he⟩ := Sel.ex fl w.2.2.1 ⟨k, by omega⟩ hj; exact ⟨y, e, .inr (.inl he)⟩
      · obtain ⟨y, e, he⟩ := Sel.ex fr w.2.2.2 ⟨k, by omega⟩ hj; exact ⟨y, e, .inr (.inr he)⟩
  | .tip _, .join .., _, _, _, _, _, _, w, _, _ => w.elim
  | .join .., .tip _, _, _, _, _, _, _, w, _, _ => w.elim

/-- A node that is not the top has a chosen parent. -/
theorem Sel.up : ∀ {st : PSt} {i x j y : Nat} {e : PEnt}, Sel st i x j y e → j = i ∧ y = x ∨ ∃ y' e', Sel st i x (j / 2) y' e' ∧ y = if j % 2 = 0 then e'.li else e'.ri
  | .tip _, _, _, _, _, _, h => .inl ⟨h.1, h.2.1⟩
  | .join es l r _ _, i, x, j, y, e, h => by
    rcases h with h | h | h
    · exact .inl ⟨h.1, h.2.1⟩
    · right
      rcases Sel.up h with ⟨rfl, rfl⟩ | ⟨y', e', h1, h2⟩
      · exact ⟨x, _, .inl ⟨by omega, rfl, rfl⟩, by rw [if_pos (by omega)]⟩
      · exact ⟨y', e', .inr (.inl h1), h2⟩
    · right
      rcases Sel.up h with ⟨rfl, rfl⟩ | ⟨y', e', h1, h2⟩
      · exact ⟨x, _, .inl ⟨by omega, rfl, rfl⟩, by rw [if_neg (by omega)]⟩
      · exact ⟨y', e', .inr (.inr h1), h2⟩

theorem vt_of {u : MachineState} : ∀ {st : PSt} {i x : Nat}, (∀ j y e, Sel st i x j y e → gm u (T.hp + 32 * j + 24) = BitVec.ofNat 64 y ∧ NodeAt u (BitVec.ofNat 64 (T.hp + 32 * j)) e.v) →
    VTAt u (BitVec.ofNat 64 T.hp) (st.pick x) i
  | .tip _, i, x, h => by
    obtain ⟨h1, h2⟩ := h i x _ ⟨rfl, rfl, rfl⟩
    exact ⟨by rw [ad8]; exact h2, by rw [ad8]; exact h1⟩
  | .join .., i, x, h => ⟨by rw [ad8]; exact (h i x _ (.inl ⟨rfl, rfl, rfl⟩)).2, vt_of fun j y e hj => h j y e (.inr (.inl hj)), vt_of fun j y e hj => h j y e (.inr (.inr hj))⟩

theorem sub23 {j : Nat} (h : 2 ≤ j) : Sub 2 j ∨ Sub 3 j := by
  obtain ⟨k, hk⟩ := sub_one j (by omega)
  cases k with
  | zero => simp at hk; omega
  | succ k =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul] at hk
    rcases (by omega : j / 2 ^ k = 2 ∨ j / 2 ^ k = 3) with h | h
    exacts [.inl ⟨k, h⟩, .inr ⟨k, h⟩]

/-! ### The loop -/

/-- The two chosen subtrees. -/
def Sel2 (l r : PSt) (x1 x2 j y : Nat) (e : PEnt) : Prop := Sel l 2 x1 j y e ∨ Sel r 3 x2 j y e

structure PInv (T : Tab) (l r : PSt) (x1 x2 : Nat) (s : MachineState) (i : Nat) : Prop where
  ix : ∀ j y e, Sel2 l r x1 x2 j y e → j / 2 < i → gm s (T.hp + 32 * j + 24) = BitVec.ofNat 64 y
  nv : ∀ j y e, Sel2 l r x1 x2 j y e → j < i → NodeAt s (BitVec.ofNat 64 (T.hp + 32 * j)) e.v

/-- What the loop reads. -/
structure PSrc (T : Tab) (c : Ctx) (tl tr : Tr) (k : Nat) (l r : PSt) (x1 x2 : Nat) (s : MachineState) : Prop where
  fl : Fits T c tl 2 k 0
  fr : Fits T c tr 3 k 1
  wl : Wf tl l
  wr : Wf tr r
  h1 : x1 < l.es.length
  h2 : x2 < r.es.length
  el : EntT T s 2 l
  er : EntT T s 3 r

theorem PSrc.at {tl tr : Tr} {k : Nat} {l r : PSt} {x1 x2 : Nat} {s : MachineState} (p : PSrc T c tl tr k l r x1 x2 s) {j y : Nat} {e : PEnt} (h : Sel2 l r x1 x2 j y e) :
    T.Nd j ∧ EntAt s (T.eb j) y e ∧ y < T.room j := by
  rcases h with h | h
  · obtain ⟨es, a, hy, rfl⟩ := Sel.at p.wl p.h1 h
    obtain ⟨j1, j2, -⟩ := AtE.nd' p.fl p.wl a
    obtain ⟨e1, e2⟩ := EntT.node le_rfl p.el a
    exact ⟨⟨j1, j2⟩, e1 y hy, by omega⟩
  · obtain ⟨es, a, hy, rfl⟩ := Sel.at p.wr p.h2 h
    obtain ⟨j1, j2, -⟩ := AtE.nd' p.fr p.wr a
    obtain ⟨e1, e2⟩ := EntT.node (by decide) p.er a
    exact ⟨⟨by omega, j2⟩, e1 y hy, by omega⟩

theorem PSrc.out (hT : TabOK T) {tl tr : Tr} {k : Nat} {l r : PSt} {x1 x2 : Nat} {s u : MachineState} (p : PSrc T c tl tr k l r x1 x2 s) {rs : List (Nat × Nat)} (o : MemEqOutside rs s u)
    (hd : ∀ r ∈ rs, r.2 ≤ 0x190000) : PSrc T c tl tr k l r x1 x2 u := by
  have key : ∀ j, T.Nd j → ∀ n, n ≤ T.room j → ∀ x < n, ∀ z < 24, gm u (T.eb j + 24 * x + z) = gm s (T.eb j + 24 * x + z) := fun j nd n hn x hx z hz => by
    have := (hT.eb j nd).2
    exact out_at o (by unfold MEMORY_BYTES; omega) fun r hr => by have := hd r hr; omega
  refine ⟨p.fl, p.fr, p.wl, p.wr, p.h1, p.h2, EntT.same p.el (fun j es a _ => ?_) le_rfl, EntT.same p.er (fun j es a _ => ?_) (by decide)⟩
  · obtain ⟨j1, j2, -⟩ := AtE.nd' p.fl p.wl a
    exact key j ⟨j1, j2⟩ _ (EntT.node le_rfl p.el a).2
  · obtain ⟨j1, j2, -⟩ := AtE.nd' p.fr p.wr a
    exact key j ⟨by omega, j2⟩ _ (EntT.node (by decide) p.er a).2

abbrev pkCl : List Reg := [.x1, .x5, .x6, .x7, .x8, .x9, .x13, .x14, .x15, .x16, .x27, .x28, .x31]
abbrev pkW (T : Tab) : List (Nat × Nat) := [(T.hp + 64, T.hp + 64 * T.tip0)]

theorem a24 (e y : Nat) : BitVec.ofNat 64 e + (BitVec.ofNat 64 y <<< 1 + BitVec.ofNat 64 y) <<< 3 = BitVec.ofNat 64 (e + 24 * y) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega
theorem aSh (h i k : Nat) : BitVec.ofNat 64 h + BitVec.ofNat 64 i <<< k = BitVec.ofNat 64 (h + 2 ^ k * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_mul_mod, ← Nat.add_mod, Nat.mul_comm]

theorem li_of {w : Word} {a c : Nat} (h : w.toNat % 2 ^ 32 = a + 2 ^ 16 * c) (ha : a < 2 ^ 16) (hc : c < 2 ^ 16) : (w <<< 48) >>> 48 = BitVec.ofNat 64 a ∧ (w <<< 32) >>> 48 = BitVec.ofNat 64 c := by
  constructor <;> apply BitVec.eq_of_toNat_eq <;> simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow] <;> omega

/-- One round of `ms_node` (`MSteps`). -/
theorem pkRM {δ : Nat} {dead : Prop} (hc : WalkCold image b T δ dead) (hT : TabOK T) (hM : TabM M T) (hb : T.F + 144 ≤ T.tb) {tl tr : Tr} {k : Nat} {l r : PSt} {x1 x2 : Nat} {s : MachineState} {i : Nat} (P : PSrc T c tl tr k l r x1 x2 s) (i2 : 2 ≤ i) (i3 : i < 2 * T.tip0)
    (E : Env T s) (L : Lvl T s i) (I : PInv T l r x1 x2 s i) (hpc : s.pc = ad b 85) :
    ∃ u n' k', n' ≤ k' ∧ k' ≤ 37 + δ ∧ MSteps M image s n' k' u ∧ Env T u ∧ PSrc T c tl tr k l r x1 x2 u ∧ PInv T l r x1 x2 u (i + 1) ∧ Lvl T u (i + 1) ∧ RegsPreserved pkCl s u ∧ MemEqOutside (pkW T) s u ∧
      u.pc = ad b (if i + 1 < 2 * T.tip0 then 85 else 114) := by
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  have h0 := hT.tip0
  have hF := hT.F
  have stageSep := hT.stageSep
  obtain ⟨hp8, hp1⟩ := hT.hp
  obtain ⟨y, e, hy⟩ : ∃ y e, Sel2 l r x1 x2 i y e := by
    rcases sub23 i2 with h | h
    · obtain ⟨y, e, h⟩ := Sel.ex (x := x1) P.fl P.wl h i3; exact ⟨y, e, .inl h⟩
    · obtain ⟨y, e, h⟩ := Sel.ex (x := x2) P.fr P.wr h i3; exact ⟨y, e, .inr h⟩
  obtain ⟨nd, en, yr⟩ := P.at hy
  obtain ⟨b8, b0, b1⟩ := (hT.eb i nd).2
  -- the row
  obtain ⟨s1, k1, hk1, h1, A1, e27, m1⟩ := lvlSM (M := M) (p := 85) (fun s h => tPVM hc.search s h) (fun s h => tPV2M hc.search s h) hpc L i2 (by omega)
  have E1 : Env T s1 := Env.out (rs := []) E hT (fun r hr => h1.regs r (by revert r; decide)) (fun a _ => m1 a) (by simp) (by simp)
  -- the list
  obtain ⟨s2, r2, q2, ra2, g2, m2⟩ := callSM1 (M := M) (i := 88) hc.search (by decide) rfl rfl s1 h1.pc
  have q2' : s2.pc = ad b 361 := by rw [q2]; unfold ad; rw [BitVec.add_assoc]; rfl
  have E2 : Env T s2 := Env.out (rs := []) E1 hT (fun r hr => g2 r (by revert r; decide)) (fun a _ => m2 a) (by simp) (by simp)
  obtain ⟨s3, r3, e13, q3, g3, m3⟩ := sharedBaseM hc.toSrCold hT hM nd (rowW hT E2 nd (by decide)) (rowW hT E2 nd (by decide)) ⟨(g2 _ (by decide)).trans A1.1, (g2 _ (by decide)).trans A1.2⟩ q2'
  rw [ra2, adEven1 hc.search] at q3
  have mm : ∀ a, s3.getMem a = s.getMem a := fun a => (m3 a).trans ((m2 a).trans (m1 a))
  have k3 : ∀ q ∈ [Reg.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x27], s3.getReg q = s1.getReg q := fun q hq => by rw [g3 q (by revert q; decide), g2 q (by revert q; decide)]
  have E3 : Env T s3 := Env.out (rs := []) E1 hT (fun q hq => k3 q (by revert q; decide)) (fun a _ => (m3 a).trans (m2 a)) (by simp) (by simp)
  have r8 : s3.getReg .x8 = BitVec.ofNat 64 i := (k3 _ (by simp)).trans A1.1
  have ah : s3.getReg .x19 + s3.getReg .x8 <<< 5 = BitVec.ofNat 64 (T.hp + 32 * i) := by rw [E3.s3, r8]; exact aSh _ _ 5
  have ah' : s3.getReg .x19 + s3.getReg .x8 <<< 6 = BitVec.ofNat 64 (T.hp + 64 * i) := by rw [E3.s3, r8]; exact aSh _ _ 6
  have wy : s3.getMem (s3.getReg .x19 + s3.getReg .x8 <<< 5 + 24#64) = BitVec.ofNat 64 y := by rw [ah, ad8, mm]; exact I.ix i y e hy (by omega)
  have ae : s3.getReg .x13 + (s3.getMem (s3.getReg .x19 + s3.getReg .x8 <<< 5 + 24#64) <<< 1 + s3.getMem (s3.getReg .x19 + s3.getReg .x8 <<< 5 + 24#64)) <<< 3 = BitVec.ofNat 64 (T.eb i + 24 * y) := by
    rw [wy, e13, a24]
  obtain ⟨s4, h4, e31, e14, e15, e16, m4⟩ := tP1M (M := M) hc.search s3 q3 (by rw [ah, ad8]; exact hM.okLo (by omega) (by omega)) (by rw [ae]; exact hM.okLo (by omega) (by omega)) (by rw [ae, ad8]; exact hM.okLo (by omega) (by omega))
    (by rw [ae, ad8]; exact hM.okLo (by omega) (by omega))
  rw [ah] at e31
  rw [ae] at e14
  rw [ae, ad8] at e15 e16
  obtain ⟨⟨v0, v1, v2⟩, v3, v4, v5⟩ := en
  rw [mm, v0] at e14
  rw [mm, v1] at e15
  rw [mm] at e16
  obtain ⟨s5, h5, m5⟩ := tP2M (M := M) hc s4 h4.pc ((h4.keep .x23).trans E3.s7) (by rw [e31]; exact hM.okLo (by omega) (by omega)) (by rw [e31, ad8]; exact hM.okLo (by omega) (by omega)) (by rw [e31, ad8]; exact hM.okLo (by omega) (by omega))
  rw [e31, ad8, ad8, e14, e15] at m5
  have r58 : s4.getReg .x8 = BitVec.ofNat 64 i := (h4.keep .x8).trans r8
  have r520 : s4.getReg .x20 = BitVec.ofNat 64 T.tip0 := (h4.keep .x20).trans E3.s4
  have c5 : (s4.getReg .x8).toNat < (s4.getReg .x20).toNat ↔ i < T.tip0 := by rw [r58, r520, tn (by omega), tn (by omega)]
  have E4 : Env T s4 := Env.out (rs := []) E3 hT (fun q hq => h4.regs q (by revert q; decide)) (fun a _ => m4 a) (by simp) (by simp)
  obtain ⟨li, ri⟩ := li_of v3 v4 v5
  -- both ends of the round
  obtain ⟨s6, k6, hk6, h6, o6, m6⟩ : ∃ s6 k6, k6 ≤ 8 ∧ StpM M image b k6 111 [.x5, .x6] s5 s6 ∧ MemEqOutside (pkW T) s5 s6 ∧ ∀ a ≤ MEMORY_BYTES, gm s6 a = if i < T.tip0 ∧ a = T.hp + 64 * i + 56 then BitVec.ofNat 64 e.ri
      else if i < T.tip0 ∧ a = T.hp + 64 * i + 24 then BitVec.ofNat 64 e.li else gm s5 a := by
    by_cases ct : i < T.tip0
    · rw [if_pos (c5.2 ct)] at h5
      have k19 : s5.getReg .x19 = s3.getReg .x19 := (h5.keep .x19).trans (h4.keep .x19)
      have k8 : s5.getReg .x8 = s3.getReg .x8 := (h5.keep .x8).trans (h4.keep .x8)
      obtain ⟨s6, h6, m6⟩ := tP3M (M := M) hc s5 h5.pc (by rw [k19, k8, ah', ad8]; exact hM.okLo (by omega) (by omega)) (by rw [k19, k8, ah', ad8]; exact hM.okLo (by omega) (by omega))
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
      exact ⟨s5, 0, by decide, ⟨MSteps.refl _, h5.pc, fun _ _ => rfl⟩, fun _ _ => rfl, fun a _ => by simp [ct]⟩
  have m5' : ∀ a ≤ MEMORY_BYTES, gm s5 a = if a = T.hp + 32 * i + 16 then 0#64 else if a = T.hp + 32 * i + 8 then nodeLo1 e.v else if a = T.hp + 32 * i then nodeLo0 e.v else gm s a := fun a ha => by
    have q : ∀ z, z ≤ MEMORY_BYTES → ((BitVec.ofNat 64 a = BitVec.ofNat 64 z) = (a = z)) := fun z hz => by
      rw [eq_iff_iff]; exact ⟨fun h => by have := congrArg BitVec.toNat h; rwa [tn ha, tn hz] at this, fun h => by rw [h]⟩
    change s5.getMem _ = _
    rw [m5, m4, mm]
    simp only [q _ (by omega : T.hp + 32 * i + 16 ≤ MEMORY_BYTES), q _ (by omega : T.hp + 32 * i + 8 ≤ MEMORY_BYTES), q _ (by omega : T.hp + 32 * i ≤ MEMORY_BYTES)]
  have o5 : MemEqOutside (pkW T) s s5 := out_of (ws := [T.hp + 32 * i + 16, T.hp + 32 * i + 8, T.hp + 32 * i]) (fun a ha => by
      rw [m5, if_neg (ha _ (by simp)), if_neg (ha _ (by simp)), if_neg (ha _ (by simp)), m4, mm])
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_left]; omega)
  obtain ⟨s7, h7, e8, m7⟩ := tPNM (M := M) hc s6 h6.pc
  have o7 : MemEqOutside (pkW T) s s7 := fun a ha => (m7 a).trans ((o6 a ha).trans (o5 a ha))
  have g7 : RegsPreserved [.x5, .x6, .x7, .x8, .x14, .x15, .x16, .x28, .x31] s3 s7 := (((h4.trans h5 [.x5, .x6, .x7, .x8, .x14, .x15, .x16, .x28, .x31]).trans h6 [.x5, .x6, .x7, .x8, .x14, .x15, .x16, .x28, .x31]).trans h7
    [.x5, .x6, .x7, .x8, .x14, .x15, .x16, .x28, .x31]).regs
  have g13 : RegsPreserved pkCl s s3 := ((h1.regs.trans g2 (c := pkCl) (by decide) (by decide)).trans g3 (c := pkCl) (by decide) (by decide))
  have E7 : Env T s7 := Env.out E hT (fun q hq => by rw [g7 q (by revert q; decide), g13 q (by revert q; decide)]) o7
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; omega)
  have r68 : s6.getReg .x8 = BitVec.ofNat 64 i := by rw [h6.keep .x8, h5.keep .x8, r58]
  have E6 : s6.getReg .x20 = BitVec.ofNat 64 T.tip0 := by rw [h6.keep .x20, h5.keep .x20, r520]
  have c7 : (s6.getReg .x8 + 1#64).toNat < (s6.getReg .x20 <<< 1).toNat ↔ i + 1 < 2 * T.tip0 := by
    rw [r68, E6, BitVec.toNat_shiftLeft, ad8 i 1, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have rd : ∀ a ≤ MEMORY_BYTES, gm s7 a = if i < T.tip0 ∧ a = T.hp + 64 * i + 56 then BitVec.ofNat 64 e.ri else if i < T.tip0 ∧ a = T.hp + 64 * i + 24 then BitVec.ofNat 64 e.li else
      if a = T.hp + 32 * i + 16 then 0#64 else if a = T.hp + 32 * i + 8 then nodeLo1 e.v else if a = T.hp + 32 * i then nodeLo0 e.v else gm s a := fun a ha => by
    rw [← m5' a ha, ← m6 a ha]; exact m7 _
  -- every choice at node `i` is the one in memory
  have uq : ∀ y' e', Sel2 l r x1 x2 i y' e' → e'.v = e.v ∧ e'.li = e.li ∧ e'.ri = e.ri := fun y' e' h' => by
    obtain ⟨-, ⟨⟨u0, u1, u2⟩, u3, u4, u5⟩, yr'⟩ := P.at h'
    have yy : y' = y := by
      have q := congrArg BitVec.toNat ((I.ix i y' e' h' (by omega)).symm.trans (I.ix i y e hy (by omega)))
      have := (hT.cap i nd).2.2
      rwa [tn (by omega), tn (by omega)] at q
    subst yy
    rw [v3] at u3
    exact ⟨S2795.node_eq_of_parts (u0.symm.trans v0) (u1.symm.trans v1) (u2.trans v2.symm), by omega, by omega⟩
  refine ⟨s7, k1 + (1 + (5 + (10 + ((4 + δ) + (k6 + 3))))), k1 + (1 + (8 + (10 + ((4 + δ) + (k6 + 3))))), by omega, by omega, h1.run.trans (r2.trans (r3.trans (h4.run.trans (h5.run.trans (h6.run.trans h7.run))))), E7,
    P.out hT o7 (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; omega), ⟨fun j y' e' hj lt => ?_, fun j y' e' hj lt => ?_⟩, ⟨?_, ?_, ?_⟩, g13.trans g7 (by decide) (by decide), o7, ?_⟩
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
      obtain ⟨-, q1, q2⟩ := uq _ _ h1
      have ndj2 := ndj.2
      rw [rd _ (by omega)]
      rcases Nat.mod_two_eq_zero_or_one j with hm | hm
      · rw [if_neg (by omega), if_pos (by omega), if_pos hm, q1]
      · rw [if_pos (by omega), if_neg (by omega), q2]
    · have ndj2 := ndj.2
      rw [rd _ (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact I.ix j y' e' hj (by omega)
  · have ndj := (P.at hj).1
    have ndj2 := ndj.2
    by_cases ji : j = i
    · subst ji
      obtain ⟨q1, -⟩ := uq _ _ hj
      rw [q1]
      refine ⟨?_, ?_, ?_⟩
      · refine (rd _ (by omega)).trans ?_
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
      · rw [ad8]; refine (rd _ (by omega)).trans ?_
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
      · rw [ad8]; refine (rd _ (by omega)).trans ?_
        rw [if_neg (by omega), if_neg (by omega), if_pos rfl, v2]
    · obtain ⟨n0, n1, n2⟩ := I.nv j y' e' hj (by omega)
      rw [ad8] at n1 n2
      refine ⟨?_, ?_, ?_⟩
      · refine (rd _ (by omega)).trans ?_
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact n0
      · rw [ad8]; refine (rd _ (by omega)).trans ?_
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact n1
      · rw [ad8]; refine (rd _ (by omega)).trans ?_
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact n2
  · rw [e8, r68]; exact ad8 _ _
  · rw [g7 _ (by decide), k3 _ (by simp), A1.2, Nat.add_sub_cancel]; rfl
  · rw [g7 _ (by decide), k3 _ (by simp), e27, Nat.add_sub_cancel]
  · rw [h7.pc]
    by_cases c : i + 1 < 2 * T.tip0
    · rw [if_pos c, if_pos (c7.2 c)]
    · rw [if_neg c, if_neg fun h => c (c7.1 h)]

/-- One round of `ms_node`. -/
theorem pkR {δ : Nat} (hc : WalkAt image b T δ) (hT : TabOK T) (hb : T.F + 144 ≤ T.tb) {tl tr : Tr} {k : Nat} {l r : PSt} {x1 x2 : Nat} {s : MachineState} {i : Nat} (P : PSrc T c tl tr k l r x1 x2 s) (i2 : 2 ≤ i) (i3 : i < 2 * T.tip0)
    (E : Env T s) (L : Lvl T s i) (I : PInv T l r x1 x2 s i) (hpc : s.pc = ad b 85) :
    ∃ u n' k', n' ≤ k' ∧ k' ≤ 37 + δ ∧ Steps image s n' k' u ∧ Env T u ∧ PSrc T c tl tr k l r x1 x2 u ∧ PInv T l r x1 x2 u (i + 1) ∧ Lvl T u (i + 1) ∧ RegsPreserved pkCl s u ∧ MemEqOutside (pkW T) s u ∧
      u.pc = ad b (if i + 1 < 2 * T.tip0 then 85 else 114) := by
  obtain ⟨u, n', k', h1, h2, h3, rest⟩ := pkRM hc.toCold hT (tabM_any T) hb P i2 i3 E L I hpc
  exact ⟨u, n', k', h1, h2, h3.toSteps, rest⟩

/-- All rounds (`MSteps`). -/
theorem pkLM {δ : Nat} {dead : Prop} (hc : WalkCold image b T δ dead) (hT : TabOK T) (hM : TabM M T) (hb : T.F + 144 ≤ T.tb) {tl tr : Tr} {k : Nat} {l r : PSt} {x1 x2 : Nat} : ∀ (N : Nat) {s : MachineState} {i : Nat}, i + (N + 1) = 2 * T.tip0 → 2 ≤ i →
    PSrc T c tl tr k l r x1 x2 s → Env T s → Lvl T s i → PInv T l r x1 x2 s i → s.pc = ad b 85 →
    ∃ u n' k', n' ≤ k' ∧ k' ≤ (37 + δ) * (N + 1) ∧ MSteps M image s n' k' u ∧ Env T u ∧ PInv T l r x1 x2 u (2 * T.tip0) ∧ PSrc T c tl tr k l r x1 x2 u ∧ RegsPreserved pkCl s u ∧ MemEqOutside (pkW T) s u ∧ u.pc = ad b 114 := by
  intro N
  induction N with
  | zero =>
    intro s i hN i2 P E L I hpc
    obtain ⟨u, n', k', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := pkRM hc hT hM hb P i2 (by omega) E L I hpc
    rw [if_neg (by omega)] at h10
    rw [show i + 1 = 2 * T.tip0 by omega] at h6
    exact ⟨u, n', k', h1, by omega, h3, h4, h6, h5, h8, h9, h10⟩
  | succ N ih =>
    intro s i hN i2 P E L I hpc
    obtain ⟨u, n', k', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := pkRM hc hT hM hb P i2 (by omega) E L I hpc
    rw [if_pos (by omega)] at h10
    obtain ⟨v, n2, k2, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := ih (by omega) (by omega) h5 h4 h7 h6 h10
    exact ⟨v, n' + n2, k' + k2, by omega, by rw [Nat.mul_succ]; omega, h3.trans a3, a4, a5, a6, h8.trans a7 (by simp) (by simp), h9.trans a8, a9⟩

/-- All rounds. -/
theorem pkL {δ : Nat} (hc : WalkAt image b T δ) (hT : TabOK T) (hb : T.F + 144 ≤ T.tb) {tl tr : Tr} {k : Nat} {l r : PSt} {x1 x2 : Nat} : ∀ (N : Nat) {s : MachineState} {i : Nat}, i + (N + 1) = 2 * T.tip0 → 2 ≤ i →
    PSrc T c tl tr k l r x1 x2 s → Env T s → Lvl T s i → PInv T l r x1 x2 s i → s.pc = ad b 85 →
    ∃ u n' k', n' ≤ k' ∧ k' ≤ (37 + δ) * (N + 1) ∧ Steps image s n' k' u ∧ Env T u ∧ PInv T l r x1 x2 u (2 * T.tip0) ∧ PSrc T c tl tr k l r x1 x2 u ∧ RegsPreserved pkCl s u ∧ MemEqOutside (pkW T) s u ∧ u.pc = ad b 114 := by
  intro N s i hN i2 P E L I hpc
  obtain ⟨u, n', k', h1, h2, h3, rest⟩ := pkLM hc.toCold hT (tabM_any T) hb N hN i2 P E L I hpc
  exact ⟨u, n', k', h1, h2, h3.toSteps, rest⟩

/-- **`ms_pick`** (83 to 346): the chosen tree is in the heap. For any flag (`MSteps`). -/
theorem pickS1M {δ : Nat} {dead : Prop} (hc : WalkCold image b T δ dead) (hT : TabOK T) (hM : TabM M T) (hb : T.F + 144 ≤ T.tb) {tl tr : Tr} {k : Nat} {l r : PSt} {x1 x2 : Nat} {s : MachineState} (P : PSrc T c tl tr k l r x1 x2 s) (E : Env T s)
    (r9 : s.getReg .x9 = BitVec.ofNat 64 T.tb) (w1 : gm s (T.hp + 88) = BitVec.ofNat 64 x1) (w2 : gm s (T.hp + 120) = BitVec.ofNat 64 x2) (hpc : s.pc = ad b 83) :
    ∃ u n' k', n' ≤ k' ∧ k' + 60 ≤ (74 + 2 * δ) * T.tip0 ∧ MSteps M image s n' k' u ∧ u.pc = ad b 346 ∧ u.getReg .x2 = s.getReg .x2 ∧ u.getReg .x10 = 1#64 ∧ RegsPreserved allClob s u ∧ MemEqOutside (pkW T) s u ∧
      VTAt u (BitVec.ofNat 64 T.hp) (l.pick x1) 2 ∧ VTAt u (BitVec.ofNat 64 T.hp) (r.pick x2) 3 := by
  have h0 := hT.tip0
  have hF := hT.F
  obtain ⟨s1, h1, e8, e27, m1⟩ := tP0M (M := M) hc.search s hpc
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
  obtain ⟨u, n', k', a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := pkLM hc hT hM hb (2 * T.tip0 - 3) (i := 2) (by omega) le_rfl (P.out (rs := []) hT (fun a _ => m1 a) (by simp)) E1 ⟨e8, e9, e27⟩
    ⟨fun j y e hj lt => (m1 _).trans (rt j y e hj lt), fun j y e hj lt => by have := (P.at hj).1.1; omega⟩ h1.pc
  obtain ⟨v, h2, e10, m2⟩ := tPEM (M := M) hc u a9
  have fin : ∀ j y e, Sel2 l r x1 x2 j y e → gm v (T.hp + 32 * j + 24) = BitVec.ofNat 64 y ∧ NodeAt v (BitVec.ofNat 64 (T.hp + 32 * j)) e.v := fun j y e hj => by
    have nd := (P.at hj).1.2
    refine ⟨(m2 _).trans (a5.ix j y e hj (by omega)), ?_⟩
    have := a5.nv j y e hj nd
    unfold NodeAt at this ⊢
    simpa only [m2] using this
  refine ⟨v, 2 + (n' + 2), 2 + (k' + 2), by omega, by rcases hc.fee with rfl | rfl <;> omega, h1.run.trans (a3.trans h2.run), h2.pc, ?_, e10, ?_, fun a ha => (m2 a).trans ((a8 a ha).trans (m1 a)), vt_of fun j y e hj => fin j y e (.inl hj), vt_of fun j y e hj => fin j y e (.inr hj)⟩
  · rw [h2.keep .x2, a7 _ (by decide), h1.keep .x2]
  · exact (h1.regs.trans a7 (c := allClob) (by decide) (by decide)).trans h2.regs (by decide) (by decide)

/-- **`ms_pick`** (83 to 346): the chosen tree is in the heap. For any flag. -/
theorem pickS1 {δ : Nat} (hc : WalkAt image b T δ) (hT : TabOK T) (hb : T.F + 144 ≤ T.tb) {tl tr : Tr} {k : Nat} {l r : PSt} {x1 x2 : Nat} {s : MachineState} (P : PSrc T c tl tr k l r x1 x2 s) (E : Env T s)
    (r9 : s.getReg .x9 = BitVec.ofNat 64 T.tb) (w1 : gm s (T.hp + 88) = BitVec.ofNat 64 x1) (w2 : gm s (T.hp + 120) = BitVec.ofNat 64 x2) (hpc : s.pc = ad b 83) :
    ∃ u n' k', n' ≤ k' ∧ k' + 60 ≤ (74 + 2 * δ) * T.tip0 ∧ Steps image s n' k' u ∧ u.pc = ad b 346 ∧ u.getReg .x2 = s.getReg .x2 ∧ u.getReg .x10 = 1#64 ∧ RegsPreserved allClob s u ∧ MemEqOutside (pkW T) s u ∧
      VTAt u (BitVec.ofNat 64 T.hp) (l.pick x1) 2 ∧ VTAt u (BitVec.ofNat 64 T.hp) (r.pick x2) 3 := by
  obtain ⟨u, n', k', h1, h2, h3, rest⟩ := pickS1M hc.toCold hT (tabM_any T) hb P E r9 w1 w2 hpc
  exact ⟨u, n', k', h1, h2, h3.toSteps, rest⟩

/-- The flag of the joint search: row 0, offset 24. -/
theorem flagM {s : MachineState} (E : Env T s) : s.getMem (BitVec.ofNat 64 (T.tb + 24)) = T.w 0 3 := E.tab 0 (by omega) 3 (by decide)

/-- **`ms_pick`** (82 to 346), when the search has no offers (`MSteps`). -/
theorem pickSM {δ : Nat} {dead : Prop} (hc : WalkCold image b T δ dead) (hT : TabOK T) (hM : TabM M T) (hb : T.F + 144 ≤ T.tb) {tl tr : Tr} {k : Nat} {l r : PSt} {x1 x2 : Nat} {s : MachineState} (P : PSrc T c tl tr k l r x1 x2 s) (E : Env T s)
    (tb : gm s (T.F + 104) = BitVec.ofNat 64 T.tb) (w1 : gm s (T.hp + 88) = BitVec.ofNat 64 x1) (w2 : gm s (T.hp + 120) = BitVec.ofNat 64 x2) (fl : T.w 0 3 = 0#64) (hpc : s.pc = ad b 82) :
    ∃ u n' k', n' ≤ k' ∧ k' ≤ (74 + 2 * δ) * T.tip0 ∧ MSteps M image s n' k' u ∧ u.pc = ad b 346 ∧ u.getReg .x2 = s.getReg .x2 ∧ u.getReg .x10 = 1#64 ∧ RegsPreserved allClob s u ∧ MemEqOutside (pkW T) s u ∧
      VTAt u (BitVec.ofNat 64 T.hp) (l.pick x1) 2 ∧ VTAt u (BitVec.ofNat 64 T.hp) (r.pick x2) 3 := by
  have hF := hT.F
  have htb := hT.tb
  have tb' : s.getMem (BitVec.ofNat 64 (T.F + 104)) = BitVec.ofNat 64 T.tb := tb
  obtain ⟨s1, h1, e9, m1⟩ := nPM (M := M) (goOfWalk hc) s hpc (by rw [E.sp, ad8]; exact hM.okF hT (by decide) (by decide)) (by rw [E.sp, ad8, tb', ad8]; exact hM.okTb hT (by decide) (by omega)) (by rw [E.sp, ad8, tb', ad8, flagM E, fl])
  rw [E.sp, ad8, tb'] at e9
  have E1 : Env T s1 := Env.out (rs := []) E hT (fun q hq => h1.regs q (by revert q; decide)) (fun a _ => m1 a) (by simp) (by simp)
  obtain ⟨u, n', k', a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := pickS1M hc hT hM hb (P.out (rs := []) hT (fun a _ => m1 a) (by simp)) E1 e9 ((m1 _).trans w1) ((m1 _).trans w2) h1.pc
  exact ⟨u, 5 + n', 5 + k', by omega, by omega, h1.run.trans a3, a4, a5.trans (h1.keep .x2), a6, h1.regs.trans a7 (by decide) (by simp), fun a ha => (a8 a ha).trans (m1 a), a9, a10⟩

/-- **`ms_pick`** (82 to 346), when the search has no offers. -/
theorem pickS {δ : Nat} (hc : WalkAt image b T δ) (hT : TabOK T) (hb : T.F + 144 ≤ T.tb) {tl tr : Tr} {k : Nat} {l r : PSt} {x1 x2 : Nat} {s : MachineState} (P : PSrc T c tl tr k l r x1 x2 s) (E : Env T s)
    (tb : gm s (T.F + 104) = BitVec.ofNat 64 T.tb) (w1 : gm s (T.hp + 88) = BitVec.ofNat 64 x1) (w2 : gm s (T.hp + 120) = BitVec.ofNat 64 x2) (fl : T.w 0 3 = 0#64) (hpc : s.pc = ad b 82) :
    ∃ u n' k', n' ≤ k' ∧ k' ≤ (74 + 2 * δ) * T.tip0 ∧ Steps image s n' k' u ∧ u.pc = ad b 346 ∧ u.getReg .x2 = s.getReg .x2 ∧ u.getReg .x10 = 1#64 ∧ RegsPreserved allClob s u ∧ MemEqOutside (pkW T) s u ∧
      VTAt u (BitVec.ofNat 64 T.hp) (l.pick x1) 2 ∧ VTAt u (BitVec.ofNat 64 T.hp) (r.pick x2) 3 := by
  obtain ⟨u, n', k', h1, h2, h3, rest⟩ := pickSM hc.toCold hT (tabM_any T) hb P E tb w1 w2 fl hpc
  exact ⟨u, n', k', h1, h2, h3.toSteps, rest⟩

end ShrincsGolfCandidate.S2769.Machine.Sr.Top

end E1SrTopPick

section E1SrTopMain

/-! # Tree search, part 6 (`SrTopMain.lean`): `m2_root`, the second phase from the root, the return, and the top theorem -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Top

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {M : MemPred} {image : Image} {b : Word} {T : Tab} {c : Ctx}

/-! ### `m2_root` -/

theorem sllE {a w : Word} (h : w.toNat < 64) : BinOp.sll.eval a w = a <<< w.toNat := by
  simp only [BinOp.eval, Nat.mod_eq_of_lt h]

theorem hd1_lt {L : List Nat} {n : Nat} (h : ∀ x ∈ L, x < n) (hn : n < 2 ^ 16) : hd1 L < 2 ^ 16 := by
  cases L with
  | nil => decide
  | cons x L => have := h x (List.mem_cons_self ..); simp only [hd1]; omega

/-- First index of a bucket. -/
theorem lo32 {L : List Nat} {n : Nat} (h : ∀ x ∈ L, x < n) (hn : n < 2 ^ 16) : (BitVec.ofNat 64 (hd1 L + 2 ^ 32 * hd1 L.reverse) <<< 32) >>> 32 = BitVec.ofNat 64 (hd1 L) := by
  have h1 := hd1_lt h hn
  have h2 := hd1_lt (L := L.reverse) (fun x hx => h x (List.mem_reverse.1 hx)) hn
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

theorem hd1_zero {L : List Nat} {n : Nat} (h : ∀ x ∈ L, x < n) (hn : n < 2 ^ 16) : BitVec.ofNat 64 (hd1 L) = 0#64 ↔ L = [] := by
  have h1 := hd1_lt h hn
  cases L with
  | nil => simp [hd1]
  | cons x L =>
    simp only [hd1] at h1 ⊢
    refine ⟨fun e => ?_, fun e => by cases e⟩
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat] at this
    have h0 : (0#64 : Word).toNat = 0 := rfl
    omega

theorem fld48 (w : Word) : w >>> 48 = BitVec.ofNat 64 (w.toNat / 2 ^ 48 % 2 ^ 16) := by
  apply BitVec.eq_of_toNat_eq
  have := w.isLt
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega

abbrev rtCl : List Reg := [.x1, .x5, .x6, .x10, .x11, .x27, .x28, .x29, .x30, .x31]
abbrev rtW (T : Tab) : List (Nat × Nat) := [(T.hp + 88, T.hp + 96), (T.hp + 120, T.hp + 128)]

/-- The row of nodes 2 and 3, read from the root. -/
theorem row1 {s : MachineState} (E : Env T s) (A : AtN T s 1) {j : Nat} (hj : j < 8) : s.getReg .x9 + BitVec.ofNat 64 (64 + 8 * j) = BitVec.ofNat 64 (T.tb + 64 * 1 + 8 * j) ∧
    s.getMem (BitVec.ofNat 64 (T.tb + 64 * 1 + 8 * j)) = T.w 1 j :=
  ⟨by rw [A.2, show T.row 1 = T.tb from rfl, ad8]; congr 1; omega, E.tab 1 (by omega) j hj⟩

theorem rootLM {δ : Nat} {dead : Prop} (hc : WalkCold image b T δ dead) (hT : TabOK T) (hM : TabM M T) (h4 : 4 ≤ T.tip0) (hb : T.F + 144 ≤ T.tb) {l r : PSt} {R : List Nat} : ∀ (L : List Nat) {s : MachineState}, s.pc = ad b 320 → Env T s → AtN T s 1 → s.getReg .x27 = BitVec.ofNat 64 (hd1 L) →
    EntsAt s (T.eb 2) l.es → l.es.length ≤ T.room 2 → (∀ x ∈ L, x < l.es.length) → Chain 48 s (T.eb 2) L → Bkts 48 s (T.ub 3) (T.eb 3) (T.bt 3) r.es R → (∀ y ∈ R, y < T.room 3) →
    ∃ u n' k', n' ≤ k' ∧ k' ≤ 43 * L.length + 2 ∧ MSteps M image s n' k' u ∧ RegsPreserved rtCl s u ∧ MemEqOutside (rtW T) s u ∧
      match (pairsP (T.bt 3) l r L R).head? with
      | none => u.pc = ad b 346 ∧ u.getReg .x10 = 0#64
      | some p => u.pc = ad b 82 ∧ gm u (T.hp + 88) = BitVec.ofNat 64 p.1 ∧ gm u (T.hp + 120) = BitVec.ofNat 64 p.2 := by
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  have nd2 : T.Nd 2 := ⟨le_rfl, by omega⟩
  have nd3 : T.Nd 3 := ⟨by decide, by omega⟩
  have r2 := (hT.cap 2 nd2).2.2
  have r3 := (hT.cap 3 nd3).2.2
  obtain ⟨e8, e0, e1⟩ := (hT.eb 2 nd2).2
  obtain ⟨uu, u8, u0, u1⟩ := hT.ub 3 nd3
  have b3 := hT.bt 3 nd3
  rw [if_pos (by omega)] at b3
  have stageSep := hT.stageSep
  obtain ⟨hp8, hp1⟩ := hT.hp
  have htb := hT.tb
  have hF := hT.F
  have sh := hT.sh 3 nd3
  have lg : Nat.log2 3 = 1 := by decide
  simp only [Tab.shift, Tab.bias, Tab.mask, Tab.packed, show ¬206 ≤ 3 by decide, show ¬496 ≤ 3 by decide, false_and, and_false, if_false, zero_add] at uu b3
  rw [lg] at uu b3 sh
  intro L
  induction L with
  | nil =>
    intro s hpc E A h27 _ _ _ _ _ _
    obtain ⟨t, h1, e10, m1⟩ := tQ1M (M := M) (mainOfWalk hc) s hpc
    rw [if_pos (show s.getReg .x27 = 0#64 from h27)] at h1
    exact ⟨t, 2, 2, le_rfl, by omega, h1.run, h1.regs.mono (by simp), fun a _ => m1 a, h1.pc, e10⟩
  | cons x L ih =>
    intro s hpc E A h27 en hl hx ch bk hR
    have xl := hx x (List.mem_cons_self ..)
    obtain ⟨s1, h1, -, m1⟩ := tQ1M (M := M) (mainOfWalk hc) s hpc
    rw [if_neg (by rw [h27, hd1_zero hx (by omega)]; exact List.cons_ne_nil _ _)] at h1
    obtain ⟨s2, h2, a10, a11, m2⟩ := tQ2M (M := M) (mainOfWalk hc) s1 h1.pc
    rw [h1.keep .x27, h27] at a10
    have a10 := a10.trans (dec1 x)
    have call : ∃ t, MSteps M image s2 1 1 t ∧ t.pc = ad b 324 + signExtend21 (4*(366-324) : BitVec 21) ∧ t.getReg .x1 = ad b (324+1) ∧ RegsPreserved [.x1] s2 t ∧ ∀ a, t.getMem a = s2.getMem a := by
      rcases mainOfWalk hc with code | code <;> exact callSM1 (M := M) (i := 324) code (by decide) rfl rfl s2 h2.pc
    obtain ⟨s3,q3,p3,ra3,g3,m3⟩ := call
    have p3' : s3.pc = ad b 366 := by rw [p3]; unfold ad; rw [BitVec.add_assoc]; rfl
    have k3 : ∀ q ∈ [Reg.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x27], s3.getReg q = s.getReg q := fun q hq => by rw [g3 q (by revert q; decide), h2.regs q (by revert q; decide), h1.regs q (by revert q; decide)]
    have M3 : ∀ a, s3.getMem a = s.getMem a := fun a => (m3 a).trans ((m2 a).trans (m1 a))
    have E3 : Env T s3 := Env.out (rs := []) E hT (fun q hq => k3 q (by revert q; decide)) (fun a _ => M3 a) (by simp) (by simp)
    have A3 : AtN T s3 1 := ⟨(k3 _ (by simp)).trans A.1, (k3 _ (by simp)).trans A.2⟩
    obtain ⟨s4, ⟨n4, k4, nk4, kk4, q4⟩, b10, -, p4, g4, m4⟩ := shared_kids_specM hc.toSrCold hT hM s3 1 x 0 p3' E3 le_rfl (by omega) A3 ((g3 _ (by decide)).trans a10) ((g3 _ (by decide)).trans a11)
    rw [ra3, adEven1 hc.search] at p4
    have k4' : ∀ q ∈ [Reg.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x27], s4.getReg q = s.getReg q := fun q hq => by rw [g4 q (by revert q; decide), k3 q hq]
    have M4 : ∀ a, s4.getMem a = s.getMem a := fun a => (m4 a).trans (M3 a)
    have E4 : Env T s4 := Env.out (rs := []) E hT (fun q hq => k4' q (by revert q; decide)) (fun a _ => M4 a) (by simp) (by simp)
    have A4 : AtN T s4 1 := ⟨(k4' _ (by simp)).trans A.1, (k4' _ (by simp)).trans A.2⟩
    obtain ⟨⟨v0, -, -⟩, -⟩ := en x xl
    obtain ⟨o3, w3⟩ := row1 E4 A4 (j := 3) (by decide)
    obtain ⟨o5, w5⟩ := row1 E4 A4 (j := 5) (by decide)
    obtain ⟨o7, w7⟩ := row1 E4 A4 (j := 7) (by decide)
    change s4.getReg .x9 + 88#64 = _ at o3
    change s4.getReg .x9 + 104#64 = _ at o5
    change s4.getReg .x9 + 120#64 = _ at o7
    have b10 : s4.getReg .x10 = BitVec.ofNat 64 (T.eb 2 + 24 * x) := b10
    set z := (l.es.getD x default).v.toNat % 2 ^ T.bt 3 with hz
    have z1 : z < 2 ^ T.bt 3 := Nat.mod_lt _ (by positivity)
    have ad : BinOp.sll.eval 3#64 (s4.getMem (s4.getReg .x9 + 104#64)) + s4.getMem (s4.getReg .x9 + 120#64) + (s4.getMem (s4.getReg .x10) &&& s4.getMem (s4.getReg .x9 + 88#64)) <<< 3 = BitVec.ofNat 64 (T.ub 3 + 8 * z) := by
      rw [o5, w5, o7, w7, o3, w3, b10, M4, show s.getMem (BitVec.ofNat 64 (T.eb 2 + 24 * x)) = _ from v0, sllE sh, b3.2.2, bucket_no _ b3.1]
      rw [show (3#64 : Word) = BitVec.ofNat 64 3 from rfl, uu, ad8]
    obtain ⟨s5, h5, c5, c11, m5⟩ := tQ3M (M := M) (mainOfWalk hc) s4 p4 (by rw [b10]; exact hM.okLo (by omega) (by omega))
      (by rw [o3, show T.tb + 64 * 1 + 8 * 3 = T.tb + 88 by omega]; exact hM.okTb hT (by decide) (by omega))
      (by rw [o5, show T.tb + 64 * 1 + 8 * 5 = T.tb + 104 by omega]; exact hM.okTb hT (by decide) (by omega))
      (by rw [o7, show T.tb + 64 * 1 + 8 * 7 = T.tb + 120 by omega]; exact hM.okTb hT (by decide) (by omega))
      (by rw [ad]; exact hM.okLo (by omega) (by omega))
    have inR : ∀ y ∈ inB (T.bt 3) r.es R z, y < T.room 3 := fun y hy => hR y (List.mem_of_mem_filter hy)
    have bw := lo32 inR r3
    rw [← (bk z z1).1, ← M4, ← ad] at bw
    rw [bw] at c5 c11
    have r19 : s5.getReg .x19 = BitVec.ofNat 64 T.hp := by rw [h5.keep .x19, k4' _ (by simp), E.s3]
    obtain ⟨s6, h6, m6⟩ := tQ4M (M := M) (mainOfWalk hc) s5 h5.pc (by rw [r19, ad8]; exact hM.okLo (by omega) (by omega)) (by rw [r19, ad8]; exact hM.okLo (by omega) (by omega))
    rw [r19, ad8, ad8, h5.keep .x27, k4' _ (by simp), h27] at m6
    have d10 : s6.getReg .x10 = BitVec.ofNat 64 (T.eb 2 + 24 * x) := by rw [h6.keep .x10, h5.keep .x10, b10]
    obtain ⟨s7, h7, c27, m7⟩ := tQ5M (M := M) (mainOfWalk hc) s6 h6.pc (by rw [d10, ad8]; exact hM.okLo (by omega) (by omega))
    have o7' : MemEqOutside (rtW T) s s7 := out_of (ws := [T.hp + 88, T.hp + 120]) (fun a ha => by
        rw [m7, m6, if_neg (ha _ (by simp)), if_neg (ha _ (by simp)), m5, M4])
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]; omega)
    have keep : ∀ a, a ≤ MEMORY_BYTES → 0x110000 ≤ a → gm s7 a = gm s a := fun a h1 h2 => out_at o7' h1 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega)
    have g7 : RegsPreserved rtCl s s7 := ((((((h1.trans h2 rtCl).regs.trans g3 (c := rtCl) (by decide) (by decide)).trans g4 (c := rtCl) (by decide) (by decide)).trans h5.regs (c := rtCl) (by decide) (by decide)).trans h6.regs (c := rtCl)
      (by decide) (by decide)).trans h7.regs (c := rtCl) (by decide) (by decide))
    have c27 : s7.getReg .x27 = BitVec.ofNat 64 (hd1 L) := by
      rw [c27, d10, ad8, ← m7, show s7.getMem (BitVec.ofNat 64 (T.eb 2 + 24 * x + 16)) = _ from keep (T.eb 2 + 24 * x + 16) (by omega) (by omega), fld48]
      exact congrArg _ ch.1
    have run := (h1.run.trans (h2.run.trans (q3.trans (q4.trans (h5.run.trans (h6.run.trans h7.run))))))
    have hd : pairsP (T.bt 3) l r (x :: L) R = (inB (T.bt 3) r.es R z).map (fun y => (x, y)) ++ pairsP (T.bt 3) l r L R := by
      unfold pairsP inB
      rw [List.flatMap_cons]
      congr 2
      refine List.filter_congr fun y _ => ?_
      rw [hz]
      unfold agree PSt.at'
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact eq_comm
    have c75 : s6.getReg .x5 = BitVec.ofNat 64 (hd1 (inB (T.bt 3) r.es R z)) := by rw [h6.keep .x5, c5]
    cases hi : inB (T.bt 3) r.es R z with
    | nil =>
      rw [if_pos (by rw [c75, hi]; rfl)] at h7
      rw [hi, List.map_nil, List.nil_append] at hd
      obtain ⟨u, n', k', a1, a2, a3, a4, a5, a6⟩ := ih h7.pc (Env.out E hT (fun q hq => g7 q (by revert q; decide)) o7'
          (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega)) ⟨(g7 _ (by decide)).trans A.1, (g7 _ (by decide)).trans A.2⟩ c27
        (EntsAt.same en fun j hj w hw => keep _ (by omega) (by omega)) hl (fun j hj => hx j (List.mem_cons_of_mem _ hj))
        (chain_of (fun k hk => by
          have := hx k (List.mem_cons_of_mem _ hk)
          unfold fld lw
          rw [show s7.getMem (BitVec.ofNat 64 (T.eb 2 + 24 * k + 16)) = _ from keep (T.eb 2 + 24 * k + 16) (by omega) (by omega)]) ch.2)
        (fun w hw => ⟨(keep (T.ub 3 + 8 * w) (by omega) (by omega)).trans (bk w hw).1, chain_of (fun k hk => by
          have := hR k (List.mem_of_mem_filter hk)
          have := (hT.eb 3 nd3).2
          unfold fld lw
          rw [show s7.getMem (BitVec.ofNat 64 (T.eb 3 + 24 * k + 16)) = _ from keep (T.eb 3 + 24 * k + 16) (by omega) (by omega)]) (bk w hw).2⟩) hR
      rw [hd]
      exact ⟨u, _, _, by omega, by rw [List.length_cons]; omega, run.trans a3, g7.trans a4 (by simp) (by simp), o7'.trans a5, a6⟩
    | cons y ys =>
      rw [if_neg (by rw [c75, hd1_zero inR r3, hi]; exact List.cons_ne_nil _ _)] at h7
      obtain ⟨u, h8, m8⟩ := tQ6M (M := M) (mainOfWalk hc) s7 h7.pc
      rw [hd, hi]
      refine ⟨u, _, _, by omega, by rw [List.length_cons]; omega, run.trans h8.run, g7.trans h8.regs (by simp) (by simp), fun a ha => (m8 a).trans (o7' a ha), h8.pc, ?_, ?_⟩
      · change u.getMem _ = _
        rw [m8, m7, m6, if_pos rfl]; exact dec1 x
      · change u.getMem _ = _
        rw [m8, m7, m6, if_neg (ne' (by omega) (by omega) (by omega)), if_pos rfl, c11, hi]; exact dec1 y

theorem rootL {δ : Nat} (hc : WalkAt image b T δ) (hT : TabOK T) (h4 : 4 ≤ T.tip0) (hb : T.F + 144 ≤ T.tb) {l r : PSt} {R : List Nat} : ∀ (L : List Nat) {s : MachineState}, s.pc = ad b 320 → Env T s → AtN T s 1 → s.getReg .x27 = BitVec.ofNat 64 (hd1 L) →
    EntsAt s (T.eb 2) l.es → l.es.length ≤ T.room 2 → (∀ x ∈ L, x < l.es.length) → Chain 48 s (T.eb 2) L → Bkts 48 s (T.ub 3) (T.eb 3) (T.bt 3) r.es R → (∀ y ∈ R, y < T.room 3) →
    ∃ u n' k', n' ≤ k' ∧ k' ≤ 43 * L.length + 2 ∧ Steps image s n' k' u ∧ RegsPreserved rtCl s u ∧ MemEqOutside (rtW T) s u ∧
      match (pairsP (T.bt 3) l r L R).head? with
      | none => u.pc = ad b 346 ∧ u.getReg .x10 = 0#64
      | some p => u.pc = ad b 82 ∧ gm u (T.hp + 88) = BitVec.ofNat 64 p.1 ∧ gm u (T.hp + 120) = BitVec.ofNat 64 p.2 := by
  intro L s hpc E A h27 en hl hx ch bk hR
  obtain ⟨u, n', k', h1, h2, h3, rest⟩ := rootLM hc.toCold hT (tabM_any T) h4 hb L hpc E A h27 en hl hx ch bk hR
  exact ⟨u, n', k', h1, h2, h3.toSteps, rest⟩

/-! ### Frames between the parts -/

theorem sub_ne {j : Nat} (h2 : Sub 2 j) (h3 : Sub 3 j) : False := by
  obtain ⟨a, ha⟩ := h2
  obtain ⟨d, hd⟩ := h3
  have e1 := Nat.div_add_mod j (2 ^ a)
  have e2 := Nat.div_add_mod j (2 ^ d)
  have l1 := Nat.mod_lt j (Nat.two_pow_pos a)
  have l2 := Nat.mod_lt j (Nat.two_pow_pos d)
  rw [ha] at e1
  rw [hd] at e2
  rcases lt_trichotomy a d with h | rfl | h
  · have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.succ_le_of_lt h); rw [Nat.succ_eq_add_one, pow_succ] at this; omega
  · omega
  · have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.succ_le_of_lt h); rw [Nat.succ_eq_add_one, pow_succ] at this; omega

/-- The lazy lists of one child stay when the second phase works in the other one. -/
theorem lazy_keep (hT : TabOK T) (small : T.tip0 ≤ 512) {t : Tr} {st : PSt} {i k x rd : Nat} {s u : MachineState} {S : Nat → Prop} (f : Fits T c t i k x) (i2 : 2 ≤ i) (la : LazyAt T s t i rd st) (h : ChgW T S s u) (hS : ∀ j, Sub i j → ¬ S j) :
    LazyAt T u t i rd st := LazyAt.mark (ge2 i2) la fun j es hj => by
  obtain ⟨j1, j2, j3⟩ := AtE.nd f la hj
  have nd : T.Nd j := ⟨by omega, j2⟩
  obtain ⟨rd', N⟩ := LazyAt.node (by omega) la hj (by omega)
  exact ⟨fun z hz => keep_own hT small h (by omega) j2 (hS j j3) (.inl ⟨by omega, by omega⟩), fun _ => keep_node hT small h nd (hS j j3) N.room⟩

theorem ent_keep (hT : TabOK T) (small : T.tip0 ≤ 512) {t : Tr} {st : PSt} {i k x : Nat} {s u : MachineState} {S : Nat → Prop} (f : Fits T c t i k x) (i2 : 2 ≤ i) (w : Wf t st) (en : EntT T s i st) (h : ChgW T S s u) (hS : ∀ j, Sub i j → ¬ S j) :
    EntT T u i st := EntT.same en (fun j es hj _ y hy z hz => by
  obtain ⟨j1, j2, j3⟩ := AtE.nd' f w hj
  have nd : T.Nd j := ⟨by omega, j2⟩
  have := (EntT.node i2 en hj).2
  exact keep_own hT small h (by omega) j2 (hS j j3) (.inr ⟨nd, .inl ⟨by omega, by omega⟩⟩)) i2

/-- Lists of the lazy phase. -/
theorem small_of : ∀ {t : Tr} {st : PSt} {i k x j : Nat} {es : List PEnt}, Fits T c t i k x → 2 ≤ i → Even t st → AtE st i j es → es.length ≤ cc T j
  | .tip _, .tip _, _, _, _, _, _, f, _, e, h => by
    obtain ⟨rfl, rfl⟩ := h
    have e : List.length _ ≤ _ := e
    rw [cc, if_neg (by have := f.1; omega), ← f.2.2.1]; exact e
  | .join .., .join .., i, _, _, _, _, f, i2, e, h => by
    obtain ⟨f1, f2, f3, -, -, fl, fr⟩ := f
    rcases h with ⟨rfl, rfl⟩ | h | h
    · rw [cc, if_pos f2, ← (f3 (by omega)).1]; exact e.1
    · exact small_of fl (by omega) e.2.2.2.1 h
    · exact small_of fr (by omega) e.2.2.2.2 h
  | .tip _, .join .., _, _, _, _, _, _, _, e, _ => e.elim
  | .join .., .tip _, _, _, _, _, _, _, _, e, _ => e.elim

/-! ### At most `cap` usable entries -/

theorem use_len (c : Ctx) (k i : Nat) (l r : PSt) (F : List PEnt) : ∀ (ps : List (Nat × Nat)) (es : List PEnt) (out : List Nat), PathInv (fun y : List PEnt × List Nat => y.2.length ≤ out.length + ps.length) (useP c k i l r F ps es out)
  | [], _, _ => le_rfl
  | p :: ps, es, out => by
    unfold useP
    split
    · exact PathInv.mono (use_len c k i l r F ps _ _) fun _ h => by simp only [List.length_append, List.length_cons, List.length_nil] at h ⊢; omega
    · exact PathInv.bind (path_triv _) fun e _ => PathInv.mono (use_len c k i l r F ps _ _) fun _ h => by simp only [List.length_append, List.length_cons, List.length_nil] at h ⊢; omega

theorem batch_len (c : Ctx) (plain : Signer.Plain c) : ∀ (t : Tr) (k i : Nat) (st : PSt), Wf t st → PathInv (fun y : PSt × Nat × List Nat => y.2.2.length ≤ t.cap) (batchP c t k i st)
  | .tip r, k, i, .tip es, w => by
    rw [batchP]
    refine PathInv.bind (tips_wf c plain k i _ es w.2) fun es' h => ?_
    have h1 := h.1
    have h2 := w.1
    refine (List.length_filter_le _ _).trans ?_
    rw [List.length_range, Tr.cap]; omega
  | .join b n tl tr, k, i, .join es l r s q, w => by
    rw [batchP]
    refine PathInv.bind (batch_wf c plain tl _ _ l w.2.2.1) fun ⟨l', nl, ul⟩ _ => PathInv.bind (batch_wf c plain tr _ _ r w.2.2.2) fun ⟨r', nr, ur⟩ _ => ?_
    refine PathInv.bind (path_triv _) fun F _ => PathInv.bind (use_len c k i _ _ F _ _ _) fun o ho => ?_
    refine (List.length_filter_le _ _).trans (ho.trans ?_)
    rw [List.length_nil, Nat.zero_add, List.length_take, Tr.cap]; omega
  | .tip _, _, _, .join .., w => w.elim
  | .join .., _, _, .tip _, w => w.elim

/-! ### The second phase from the root -/

theorem Amt.inv {s : MachineState} {α : Type} {i : OracleComp HashSpec α} {K : Nat} {Q : MachineState → α → Nat → Nat → Prop} {P : α → Prop} (h : Amt image s i K Q) (hP : PathInv P i) :
    Amt image s i K fun t a k m => Q t a k m ∧ P a :=
  (SimRun.inv h hP).conseq le_rfl fun _ _ _ ⟨⟨k, h0, h1, h2, h3⟩, p⟩ _ => ⟨k, h0, h1, h2, h3, p⟩

/-- All that the search writes after its entry. -/
abbrev WrH (T : Tab) : List (Nat × Nat) := Wr T ++ [(T.hp + 64, T.hp + 64 * T.tip0)]

/-- The end of a search: at `ms_ret` with the answer. -/
structure Fin (T : Tab) (b : Word) (s u : MachineState) (y : Option (VT × VT)) : Prop where
  pc : u.pc = ad b 346
  sp : u.getReg .x2 = s.getReg .x2
  regs : RegsPreserved allClob s u
  mem : MemEqOutside (WrH T) s u
  res : match y with
    | none => u.getReg .x10 = 0#64
    | some p => u.getReg .x10 = 1#64 ∧ VTAt u (BitVec.ofNat 64 T.hp) p.1 2 ∧ VTAt u (BitVec.ofNat 64 T.hp) p.2 3

theorem hp_sep (hT : TabOK T) (hb : T.F + 144 ≤ T.tb) {x y : Nat} (hx : 64 ≤ x) (hy : y ≤ 64 * T.tip0) : (∀ r ∈ [(T.hp + x, T.hp + y)], T.tb + 64 * (2 + T.extra) ≤ r.1 ∨ r.2 ≤ T.tb) ∧
    ∀ r ∈ [(T.hp + x, T.hp + y)], 0x88000 ≤ r.1 ∨ r.2 ≤ 0x70000 := by
  have := hT.F
  have := hT.hp
  have := hT.stageSep
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
  omega

/-- What the second phase starts from. -/
structure Rdy (T : Tab) (tl tr : Tr) (l r : PSt) (s : MachineState) : Prop where
  ll : LazyAt T s tl 2 l.es.length l
  lr : LazyAt T s tr 3 r.es.length r
  el : Even tl l
  er : Even tr r
  pl : Pd tl l
  pr : Pd tr r
  wl : Wf tl l
  wr : Wf tr r
  mz : MarkZ s

/-- Own cycles besides the two subtrees. -/
def moveC (δ : Nat) (T : Tab) (tl : Tr) : Nat := 43 * tl.cap + 35 + (74 + 2 * δ) * T.tip0

/-- The state at 312: nodes 2 and 3 are complete. `chg`: the state words of node 1 are unchanged. -/
structure Two (T : Tab) (b : Word) (tl tr : Tr) (l r : PSt) (ul ur : List Nat) (s u : MachineState) : Prop where
  pc : u.pc = ad b 312
  env : Env T u
  at1 : AtN T u 1
  regs : RegsPreserved allClob s u
  mem : MemEqOutside (Wr T) s u
  chg : ChgW T (fun j => Sub 2 j ∨ Sub 3 j) s u
  wl : Wf tl l
  wr : Wf tr r
  ulL : ∀ j ∈ ul, j < l.es.length
  urL : ∀ j ∈ ur, j < r.es.length
  ulC : ul.length ≤ tl.cap
  entL : EntT T u 2 l
  entR : EntT T u 3 r
  hdU : gm u (T.ub 2) = BitVec.ofNat 64 (hd1 ul + 2 ^ 32 * hd1 ul.reverse)
  chU : Chain 48 u (T.eb 2) ul
  bkU : Bkts 48 u (T.ub 3) (T.eb 3) (T.bt 3) r.es ur

/-- **The second phase of nodes 2 and 3** (117 to 312). For any flag (`SimImpl`). -/
theorem batch2I {I : SimImpl M} (plain : Signer.Plain c) {δ : Nat} {dead : Prop} (hc : WalkCold image b T δ dead) {cL : Nat} {W : Tab → Tr → Nat → Nat} (hB : BatchTopI I image b cL W dead) (small : T.tip0 ≤ 512) (hT : TabOK T) (hM : TabM M T) (hdead : T.tip0 ≠ 412 → dead) (hL : Lim T) (h4 : 4 ≤ T.tip0) {β n k : Nat} {tl tr : Tr} (f : Fits T c (.join β n tl tr) 1 k 0)
    {l r : PSt} {s : MachineState} (E : Env T s) (R : Rdy T tl tr l r s) (w1 : cL * tot l ≤ W T tl 2) (w2 : cL * tot r ≤ W T tr 3) (r9 : s.getReg .x9 = BitVec.ofNat 64 T.tb) (hpc : s.pc = ad b 117) :
    AmtI I image s (do
      let (l', _, ul) ← batchP c tl (k - 1) 0 l
      let (r', _, ur) ← batchP c tr (k - 1) 1 r
      pure (l', ul, r', ur)) ((W T tl 2 - cL * tot l) + (W T tr 3 - cL * tot r) + 16) fun u y κ m =>
        Two T b tl tr y.1 y.2.2.1 y.2.1 y.2.2.2 s u ∧ m + tot l + tot r ≤ tl.hardAt + tr.hardAt ∧ κ + cL * (tot l + tot r) ≤ W T tl 2 + W T tr 3 + 16 := by
  have hF := hT.F
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨-, -, -, fb, -, fl, fr⟩ := f
  have nd2 : T.Nd 2 := ⟨le_rfl, by omega⟩
  have nd3 : T.Nd 3 := ⟨by decide, by omega⟩
  have stageSep := hT.stageSep
  have hp := hT.hp
  -- 117 to 118 at node 2
  obtain ⟨s1, h1, a8, m1⟩ := tSM (M := M) (mainOfWalk hc) s hpc
  have a9 := (h1.keep .x9).trans r9
  obtain ⟨s2, h2, m2⟩ := tDM (M := M) (mainOfWalk hc) s1 h1.pc
  have c2 : (s1.getReg .x8).toNat < (s1.getReg .x20).toNat := by
    rw [a8, h1.keep .x20, E.s4, tn (by omega), tn (by omega)]; omega
  rw [if_pos c2] at h2
  obtain ⟨s3, h3, d8, d9, m3⟩ := tD2M (M := M) (mainOfWalk hc) s2 h2.pc
  have g3 : RegsPreserved [.x8, .x9] s s3 := ((h1.trans h2 [.x8, .x9]).trans h3 [.x8, .x9]).regs
  have M3 : ∀ a, s3.getMem a = s.getMem a := fun a => (m3 a).trans ((m2 a).trans (m1 a))
  have E3 : Env T s3 := Env.out (rs := []) E hT (fun q hq => g3 q (by revert q; decide)) (fun a _ => M3 a) (by simp) (by simp)
  have A3 : AtN T s3 2 := ⟨by rw [d8, h2.keep .x8, a8]; rfl, by rw [d9, h2.keep .x9, a9]; exact ad8 _ _⟩
  have C0 : ∀ S, ChgW T S s s3 := fun S a _ _ _ _ => M3 _
  have run1 := h1.run.trans (h2.run.trans h3.run)
  refine (AmtI.steps (k1 := 5) (K := (W T tl 2 - cL * tot l) + (W T tr 3 - cL * tot r) + 11) run1 (by omega) (by omega) ?_).mono (by omega) (fun _ _ _ _ _ h => h)
  -- node 2
  refine AmtI.bind (AmtI.inv (AmtI.inv (hB T c tl 2 (k - 1) 0 l s3 plain small hT hM hdead hL E3 nd2 fl h3.pc A3 (fun i hi => (M3 _).trans (R.mz i hi)) (lazy_keep hT small fl le_rfl R.ll (C0 fun _ => False) fun _ _ h => h) R.el R.pl)
    (batch_wf c plain tl _ _ l R.wl)) (batch_len c plain tl _ _ l R.wl)) (by omega) ?_
  rintro u1 ⟨l', nl, ul⟩ κ1 n1 hκ1 ⟨⟨⟨E4, g4, o4, c4, p4, A4, mk4, en4, us4, b1, b2⟩, wl', -, ulL⟩, ulC⟩
  dsimp only at en4 us4 wl' ulL ulC
  -- to node 3
  obtain ⟨s5, h5, f8, m5⟩ := tMM (M := M) (mainOfWalk hc) u1 p4
  rw [A4.1, if_pos (by decide)] at h5
  have E5 : Env T s5 := Env.out (rs := []) E4 hT (fun q hq => h5.regs q (by revert q; decide)) (fun a _ => m5 a) (by simp) (by simp)
  have A5 : AtN T s5 3 := ⟨by rw [f8, A4.1]; rfl, by rw [h5.keep .x9, A4.2]; rfl⟩
  have C5 : ChgW T (Sub 2) s s5 := fun a h1 h2 h3 h4 => (m5 _).trans ((c4 a h1 h2 h3 h4).trans (M3 _))
  have C5' : ∀ S, ChgW T S u1 s5 := fun S a _ _ _ _ => m5 _
  refine (AmtI.steps (k1 := 3) (K := (W T tl 2 - cL * tot l) + (W T tr 3 - cL * tot r) + 8 - κ1) h5.run (by omega) (by omega) ?_).mono (by omega) (fun _ _ _ _ _ h => h)
  refine AmtI.bind (AmtI.inv (hB T c tr 3 (k - 1) 1 r s5 plain small hT hM hdead hL E5 nd3 fr h5.pc A5 (fun i hi => (m5 _).trans (mk4 i hi)) (lazy_keep hT small fr (by decide) R.lr C5 fun j h3 h2 => sub_ne h2 h3) R.er R.pr)
    (batch_wf c plain tr _ _ r R.wr)) (by omega) ?_
  rintro u2 ⟨r', nr, ur⟩ κ2 n2 hκ2 ⟨⟨E6, g6, o6, c6, p6, A6, mk6, en6, us6, b3, b4⟩, wr', -, urL⟩
  dsimp only at en6 us6 wr' urL
  -- back to the root
  obtain ⟨s7, h7, i8, m7⟩ := tMM (M := M) (mainOfWalk hc) u2 p6
  rw [A6.1, if_neg (by decide)] at h7
  obtain ⟨s8, h8, j8, j9, m8⟩ := tM2M (M := M) (mainOfWalk hc) s7 h7.pc
  rw [i8, A6.1, if_pos (by decide)] at h8
  have A8 : AtN T s8 1 := ⟨by rw [j8, i8, A6.1]; decide, by
    rw [j9, h7.keep .x9, A6.2, show T.row 3 = T.tb + 64 from rfl, show T.row 1 = T.tb from rfl, ← ad8, BitVec.add_assoc, show (BitVec.ofNat 64 64 + 18446744073709551552#64 : Word) = 0#64 by decide, BitVec.add_zero]⟩
  have M8 : ∀ a, s8.getMem a = u2.getMem a := fun a => (m8 a).trans (m7 a)
  have g8 : RegsPreserved [.x5, .x8, .x9] u2 s8 := (h7.trans h8 [.x5, .x8, .x9]).regs
  have E8 : Env T s8 := Env.out (rs := []) E6 hT (fun q hq => g8 q (by revert q; decide)) (fun a _ => M8 a) (by simp) (by simp)
  -- node 2 is still there
  have C8 : ChgW T (Sub 3) u1 s8 := fun a h1 h2 h3 h4 => (M8 _).trans ((c6 a h1 h2 h3 h4).trans (m5 _))
  have en8 : EntT T s8 2 l' := ent_keep hT small fl le_rfl wl' en4 C8 fun j h2 h3 => sub_ne h2 h3
  have er8 : EntT T s8 3 r' := ent_keep hT small fr (by decide) wr' en6 (S := fun _ => False) (fun a _ _ _ _ => M8 _) fun _ _ h => h
  obtain ⟨n2a, n2b⟩ := EntT.node le_rfl en8 (AtE.root l' 2)
  obtain ⟨n3a, n3b⟩ := EntT.node (by decide) er8 (AtE.root r' 3)
  have own2 : ∀ a, Own T 2 a → gm s8 a = gm u1 a := fun a ha => keep_own hT small C8 (by decide) nd2.2 (fun h => sub_ne ⟨0, rfl⟩ h) ha
  have us4 : Bkt 48 u1 (T.ub 2) (T.eb 2) ul := us4
  have us6 : Bkts 48 u2 (T.ub 3) (T.eb 3) (T.bt 3) r'.es ur := us6
  obtain ⟨uu, u8, u0, u9⟩ := hT.ub 2 nd2
  have r2 := (hT.cap 2 nd2).2.2
  have r3 := (hT.cap 3 nd3).2.2
  have pw := Nat.two_pow_pos (T.bt 2)
  have wb : gm s8 (T.ub 2) = BitVec.ofNat 64 (hd1 ul + 2 ^ 32 * hd1 ul.reverse) := (own2 _ (.inr ⟨nd2, .inr (.inr ⟨le_rfl, by omega⟩)⟩)).trans us4.1
  have ch8 : Chain 48 s8 (T.eb 2) ul := chain_of (fun j hj => by
    have := ulL j hj
    have q : gm s8 (T.eb 2 + 24 * j + 16) = _ := own2 _ (.inr ⟨nd2, .inl ⟨by omega, by omega⟩⟩)
    rw [fldG, fldG, q]) us4.2
  have bk8 : Bkts 48 s8 (T.ub 3) (T.eb 3) (T.bt 3) r'.es ur := fun w hw => ⟨(M8 _).trans (us6 w hw).1, chain_of (fun j _ => by rw [fldG, fldG]; exact congrArg (fun w : Word => w.toNat / 2 ^ 48 % 2 ^ 16) (M8 _)) (us6 w hw).2⟩
  have Gt : RegsPreserved allClob s s8 := (((g3.trans g4 (c := allClob) (by decide) (by simp)).trans h5.regs (c := allClob) (by simp) (by decide)).trans g6 (c := allClob) (by simp) (by simp)).trans g8 (c := allClob) (by simp) (by decide)
  refine (AmtI.steps (k1 := 8) (K := 0) (h7.run.trans h8.run) (by omega) (by omega) (AmtI.pure ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
  refine ⟨⟨h8.pc, E8, A8, Gt, fun a ha => by rw [M8, o6 a ha, m5, o4 a ha, M3], fun a h1 h2 h3 h4 => ?_, wl', wr', ulL, urL, ulC, en8, er8, wb, ch8, bk8⟩, by omega, by rw [mul_add]; omega⟩
  exact (C8 a h1 h2 h3 fun j a1 a2 a3 => h4 j a1 a2 (.inr a3)).trans (c4 a h1 h2 h3 (fun j a1 a2 a3 => h4 j a1 a2 (.inl a3)) |>.trans (M3 _))

/-- **The second phase of nodes 2 and 3** (117 to 312). For any flag. -/
theorem batch2 (plain : Signer.Plain c) {δ : Nat} (hc : WalkAt image b T δ) {cL : Nat} {W : Tab → Tr → Nat → Nat} (hB : BatchTop image b cL W) (small : T.tip0 ≤ 512) (hT : TabOK T) (hL : Lim T) (h4 : 4 ≤ T.tip0) {β n k : Nat} {tl tr : Tr} (f : Fits T c (.join β n tl tr) 1 k 0)
    {l r : PSt} {s : MachineState} (E : Env T s) (R : Rdy T tl tr l r s) (w1 : cL * tot l ≤ W T tl 2) (w2 : cL * tot r ≤ W T tr 3) (r9 : s.getReg .x9 = BitVec.ofNat 64 T.tb) (hpc : s.pc = ad b 117) :
    Amt image s (do
      let (l', _, ul) ← batchP c tl (k - 1) 0 l
      let (r', _, ur) ← batchP c tr (k - 1) 1 r
      pure (l', ul, r', ur)) ((W T tl 2 - cL * tot l) + (W T tr 3 - cL * tot r) + 16) fun u y κ m =>
        Two T b tl tr y.1 y.2.2.1 y.2.1 y.2.2.2 s u ∧ m + tot l + tot r ≤ tl.hardAt + tr.hardAt ∧ κ + cL * (tot l + tot r) ≤ W T tl 2 + W T tr 3 + 16 :=
  batch2I (I := SimImpl.plain) plain hc.toCold hB.toI small hT (tabM_any T) (fun _ => trivial) hL h4 f E R w1 w2 r9 hpc

/-- The second phase to the end (116 to 346), when the search has no offers (`SimImpl`). -/
theorem phase2I {I : SimImpl M} (plain : Signer.Plain c) {δ : Nat} {dead : Prop} (hc : WalkCold image b T δ dead) {cL : Nat} {W : Tab → Tr → Nat → Nat} (hB : BatchTopI I image b cL W dead) (small : T.tip0 ≤ 512) (hT : TabOK T) (hM : TabM M T) (hdead : T.tip0 ≠ 412 → dead) (hL : Lim T) (h4 : 4 ≤ T.tip0) (hb : T.F + 144 ≤ T.tb) {β n k : Nat} {tl tr : Tr} (f : Fits T c (.join β n tl tr) 1 k 0)
    {l r : PSt} {s : MachineState} (E : Env T s) (R : Rdy T tl tr l r s) (w1 : cL * tot l ≤ W T tl 2) (w2 : cL * tot r ≤ W T tr 3) (tb : gm s (T.F + 104) = BitVec.ofNat 64 T.tb) (fl0 : T.w 0 3 = 0#64) (hpc : s.pc = ad b 116) :
    AmtI I image s (do
      let (l', _, ul) ← batchP c tl (k - 1) 0 l
      let (r', _, ur) ← batchP c tr (k - 1) 1 r
      pure ((pairsP β l' r' ul ur).head?.map fun p => (l'.pick p.1, r'.pick p.2))) ((W T tl 2 - cL * tot l) + (W T tr 3 - cL * tot r) + moveC δ T tl) fun u y κ m =>
        Fin T b s u y ∧ m + tot l + tot r ≤ tl.hardAt + tr.hardAt ∧ κ + cL * (tot l + tot r) ≤ W T tl 2 + W T tr 3 + moveC δ T tl := by
  have hF := hT.F
  have stageSep := hT.stageSep
  obtain ⟨hp8, hp1⟩ := hT.hp
  have htb := hT.tb
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  have f0 := f
  obtain ⟨-, -, -, fb, -, fl, fr⟩ := f
  have nd2 : T.Nd 2 := ⟨le_rfl, by omega⟩
  have nd3 : T.Nd 3 := ⟨by decide, by omega⟩
  have tb' : s.getMem (BitVec.ofNat 64 (T.F + 104)) = BitVec.ofNat 64 T.tb := tb
  obtain ⟨s1, h1, a9, m1⟩ := nSM (M := M) (goOfWalk hc) s hpc (by rw [E.sp, ad8]; exact hM.okF hT (by decide) (by decide)) (by rw [E.sp, ad8, tb', ad8]; exact hM.okTb hT (by decide) (by omega)) (by rw [E.sp, ad8, tb', ad8, flagM E, fl0])
  rw [E.sp, ad8, tb'] at a9
  have E1 : Env T s1 := Env.out (rs := []) E hT (fun q hq => h1.regs q (by revert q; decide)) (fun a _ => m1 a) (by simp) (by simp)
  have C0 : ∀ S, ChgW T S s s1 := fun S a _ _ _ _ => m1 _
  have R1 : Rdy T tl tr l r s1 := ⟨lazy_keep hT small fl le_rfl R.ll (C0 fun _ => False) fun _ _ h => h, lazy_keep hT small fr (by decide) R.lr (C0 fun _ => False) fun _ _ h => h, R.el, R.er, R.pl, R.pr, R.wl, R.wr,
    fun i hi => (m1 _).trans (R.mz i hi)⟩
  have split : (do
      let (l', _, ul) ← batchP c tl (k - 1) 0 l
      let (r', _, ur) ← batchP c tr (k - 1) 1 r
      pure ((pairsP β l' r' ul ur).head?.map fun p => (l'.pick p.1, r'.pick p.2)) : OracleComp HashSpec (Option (VT × VT))) = (do
      let (l', _, ul) ← batchP c tl (k - 1) 0 l
      let (r', _, ur) ← batchP c tr (k - 1) 1 r
      pure (l', ul, r', ur)) >>= fun y => pure ((pairsP β y.1 y.2.2.1 y.2.1 y.2.2.2).head?.map fun p => (y.1.pick p.1, y.2.2.1.pick p.2)) := by simp only [bind_assoc, pure_bind]
  rw [split]
  refine (AmtI.steps (k1 := 5) (K := (W T tl 2 - cL * tot l) + (W T tr 3 - cL * tot r) + (moveC δ T tl - 5)) h1.run le_rfl le_rfl ?_).mono (by unfold moveC; omega) (fun _ _ _ _ _ h => h)
  refine AmtI.bind (batch2I plain hc hB small hT hM hdead hL h4 f0 E1 R1 w1 w2 a9 h1.pc) (by unfold moveC; omega) ?_
  rintro s8 ⟨l', ul, r', ur⟩ κ1 n1 hκ1 ⟨w8, b1, b2⟩
  dsimp only at w8 ⊢
  have E8 := w8.env
  have A8 := w8.at1
  have r9 : s8.getReg .x9 = BitVec.ofNat 64 T.tb := A8.2
  obtain ⟨wl', wr', ulL, urL, ulC, en8, er8, ch8, bk8⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ := ⟨w8.wl, w8.wr, w8.ulL, w8.urL, w8.ulC, w8.entL, w8.entR, w8.chU, w8.bkU⟩
  obtain ⟨n2a, n2b⟩ := EntT.node le_rfl en8 (AtE.root l' 2)
  obtain ⟨n3a, n3b⟩ := EntT.node (by decide) er8 (AtE.root r' 3)
  obtain ⟨uu, u8, u0, u9⟩ := hT.ub 2 nd2
  have r2 := (hT.cap 2 nd2).2.2
  have r3 := (hT.cap 3 nd3).2.2
  have pw := Nat.two_pow_pos (T.bt 2)
  obtain ⟨o5, w5⟩ := row1 E8 A8 (j := 5) (by decide)
  obtain ⟨o7, w7⟩ := row1 E8 A8 (j := 7) (by decide)
  change s8.getReg .x9 + 104#64 = _ at o5
  change s8.getReg .x9 + 120#64 = _ at o7
  have sh := hT.sh 2 nd2
  simp only [Tab.shift, Tab.bias, Tab.packed, show ¬206 ≤ 2 by decide, false_and, and_false, if_false, zero_add] at uu
  rw [show Nat.log2 2 = 1 by decide] at uu sh
  have adr : BinOp.sll.eval (s8.getReg .x8 <<< 1) (s8.getMem (s8.getReg .x9 + 104#64)) + s8.getMem (s8.getReg .x9 + 120#64) = BitVec.ofNat 64 (T.ub 2) := by
    rw [o5, w5, o7, w7, A8.1, sllE sh, ← uu]; rfl
  obtain ⟨s9, h9, k27, m9⟩ := nRM (M := M) (goOfWalk hc) s8 w8.pc
    (by rw [r9, ad8]; exact hM.okTb hT (by decide) (by omega))
    (by rw [r9, ad8, flagM E8, fl0])
    (by rw [o5, show T.tb + 64 * 1 + 8 * 5 = T.tb + 104 by omega]; exact hM.okTb hT (by decide) (by omega))
    (by rw [o7, show T.tb + 64 * 1 + 8 * 7 = T.tb + 120 by omega]; exact hM.okTb hT (by decide) (by omega))
    (by rw [adr]; exact hM.okLo (by omega) (by omega))
  rw [adr, show s8.getMem (BitVec.ofNat 64 (T.ub 2)) = _ from w8.hdU, lo32 (fun x hx => (ulL x hx).trans_le n2b) r2] at k27
  have E9 : Env T s9 := Env.out (rs := []) E8 hT (fun q hq => h9.regs q (by revert q; decide)) (fun a _ => m9 a) (by simp) (by simp)
  have C9 : ∀ S, ChgW T S s8 s9 := fun S a _ _ _ _ => m9 _
  have P9 : ∀ p ∈ pairsP β l' r' ul ur, PSrc T c tl tr (k - 1) l' r' p.1 p.2 s9 := fun p hp =>
    ⟨fl, fr, wl', wr', ulL _ (pairs_mem hp).1, urL _ (pairs_mem hp).2, ent_keep hT small fl le_rfl wl' en8 (C9 fun _ => False) fun _ _ h => h, ent_keep hT small fr (by decide) wr' er8 (C9 fun _ => False) fun _ _ h => h⟩
  obtain ⟨t, n', k', q1, q2, q3, q4, q5, q6⟩ := rootLM hc hT hM h4 hb (l := l') (r := r') (R := ur) ul h9.pc E9 ⟨(h9.keep .x8).trans A8.1, (h9.keep .x9).trans A8.2⟩ k27 (EntsAt.same n2a fun _ _ _ _ => m9 _) n2b ulL
    (chain_of (fun j _ => by rw [fldG, fldG]; exact congrArg (fun w : Word => w.toNat / 2 ^ 48 % 2 ^ 16) (m9 _)) ch8)
    (fun w hw => ⟨(m9 _).trans (bk8 w hw).1, chain_of (fun j _ => by rw [fldG, fldG]; exact congrArg (fun w : Word => w.toNat / 2 ^ 48 % 2 ^ 16) (m9 _)) (bk8 w hw).2⟩) (fun y hy => (urL y hy).trans_le n3b)
  have β3 : T.bt 3 = β := by rw [← fb]; exact (hT.bt 2 nd2).2.1
  rw [β3] at q6
  have run2 := h9.run.trans q3
  -- frame up to here
  have Gt : RegsPreserved allClob s t := (((h1.regs.trans w8.regs (c := allClob) (by decide) (by simp)).trans h9.regs (c := allClob) (by simp) (by decide)).trans q4 (by simp) (by decide))
  have Ot : MemEqOutside (WrH T) s t := fun a ha => by
    have hw : ∀ r ∈ Wr T, a.toNat < r.1 ∨ r.2 ≤ a.toNat := fun r hr => ha r (List.mem_append_left _ hr)
    have hh := ha (T.hp + 64, T.hp + 64 * T.tip0) (by simp)
    dsimp only at hh
    rw [q5 a (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega), m9, w8.mem a hw, m1]
  have tbt : gm t (T.F + 104) = BitVec.ofNat 64 T.tb := (out_at Ot (by omega) (by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, or_imp, forall_and]; omega)).trans tb
  have Et : Env T t := by
    refine Env.out E9 hT (fun q hq => q4 q (by revert q; decide)) q5 ?_ ?_ <;> simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] <;> omega
  have sp1 : ∀ {x y : MachineState}, Env T x → Env T y → y.getReg .x2 = x.getReg .x2 := fun h1 h2 => h2.sp.trans h1.sp.symm
  cases hd : (pairsP β l' r' ul ur).head? with
  | none =>
    rw [hd] at q6
    refine (AmtI.steps (k1 := 12 + k') (K := 0) run2 (by omega) le_rfl (AmtI.pure ?_)).mono (by unfold moveC; omega) (fun _ _ _ _ _ h => h)
    exact ⟨⟨q6.1, sp1 E Et, Gt, Ot, q6.2⟩, by omega, by unfold moveC; rw [mul_add]; omega⟩
  | some p =>
    rw [hd] at q6
    obtain ⟨v, n'', k'', v1, v2, v3, v4, v5, v6, v7, v8, v9, v10⟩ := pickSM hc hT hM hb (PSrc.out hT (P9 p (List.mem_of_head? hd)) q5 (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega)) Et tbt
      q6.2.1 q6.2.2 fl0 q6.1
    refine (AmtI.steps (k1 := 12 + k' + k'') (K := 0) (run2.trans v3) (by omega) le_rfl (AmtI.pure ?_)).mono (by unfold moveC; omega) (fun _ _ _ _ _ h => h)
    exact ⟨⟨v4, v5.trans (sp1 E Et), Gt.trans v7 (by simp) (by simp), Ot.trans fun a ha => v8 a fun r hr => ha r (List.mem_append_right _ hr), v6, v9, v10⟩, by omega, by unfold moveC; rw [mul_add]; omega⟩

/-- The second phase to the end (116 to 346), when the search has no offers. -/
theorem phase2 (plain : Signer.Plain c) {δ : Nat} (hc : WalkAt image b T δ) {cL : Nat} {W : Tab → Tr → Nat → Nat} (hB : BatchTop image b cL W) (small : T.tip0 ≤ 512) (hT : TabOK T) (hL : Lim T) (h4 : 4 ≤ T.tip0) (hb : T.F + 144 ≤ T.tb) {β n k : Nat} {tl tr : Tr} (f : Fits T c (.join β n tl tr) 1 k 0)
    {l r : PSt} {s : MachineState} (E : Env T s) (R : Rdy T tl tr l r s) (w1 : cL * tot l ≤ W T tl 2) (w2 : cL * tot r ≤ W T tr 3) (tb : gm s (T.F + 104) = BitVec.ofNat 64 T.tb) (fl0 : T.w 0 3 = 0#64) (hpc : s.pc = ad b 116) :
    Amt image s (do
      let (l', _, ul) ← batchP c tl (k - 1) 0 l
      let (r', _, ur) ← batchP c tr (k - 1) 1 r
      pure ((pairsP β l' r' ul ur).head?.map fun p => (l'.pick p.1, r'.pick p.2))) ((W T tl 2 - cL * tot l) + (W T tr 3 - cL * tot r) + moveC δ T tl) fun u y κ m =>
        Fin T b s u y ∧ m + tot l + tot r ≤ tl.hardAt + tr.hardAt ∧ κ + cL * (tot l + tot r) ≤ W T tl 2 + W T tr 3 + moveC δ T tl :=
  phase2I (I := SimImpl.plain) plain hc.toCold hB.toI small hT (tabM_any T) (fun _ => trivial) hL h4 hb f E R w1 w2 tb fl0 hpc

/-! ### The return -/

theorem clob_split : ∀ r ∈ Reg.x2 :: allClob, r ∈ callerClob ∨ r ∈ [Reg.x2, .x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] := by decide

theorem retBodySM {dead : Prop} (hc : GoAt1 image b dead) (hT : TabOK T) (hM : TabM M T) {s u : MachineState} (S : Sav T s u) (hu : u.getReg .x2 = BitVec.ofNat 64 T.F) (g : RegsPreserved (.x2 :: allClob) s u) (hpc : u.pc = ad b 346) :
    ∃ v, MSteps M image u 15 15 v ∧ v.pc = s.getReg .x1 &&& ~~~1#64 ∧ v.getReg .x2 = BitVec.ofNat 64 (T.F + 144) ∧ RegsPreserved (.x2 :: callerClob) s v ∧ v.getReg .x10 = u.getReg .x10 ∧ ∀ a, v.getMem a = u.getMem a := by
  have hF := hT.F
  have o : ∀ d, d % 8 = 0 → d ≤ 96 → OkM M (u.getReg .x2 + BitVec.ofNat 64 d) := fun d h1 h2 => by rw [hu, ad8]; exact hM.okF hT h1 (by omega)
  have sv : ∀ d r, (d, r) ∈ [(0, Reg.x1), (8, .x8), (16, .x9), (24, .x18), (32, .x19), (40, .x20), (48, .x21), (56, .x22), (64, .x23), (72, .x24), (80, .x25), (88, .x26), (96, .x27)] →
      u.getMem (u.getReg .x2 + BitVec.ofNat 64 d) = s.getReg r := fun d r h => by rw [hu, ad8]; exact S.2 (d, r) h
  have tail : CodeAt image (ad b 346) (bS 346 14) := by
    rcases hc with h | h
    · exact CodeAt.sub h.search 346 14 (by decide)
    · exact h.search.sub 346 14 (by decide) (by decide)
  obtain ⟨t, h, e1, e8, e9, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e2, m⟩ := tXM (M := M) tail u hpc (by rw [hu]; exact hM.okF hT (o := 0) (by decide) (by decide)) (o 8 rfl (by decide)) (o 16 rfl (by decide)) (o 24 rfl (by decide)) (o 32 rfl (by decide))
    (o 40 rfl (by decide)) (o 48 rfl (by decide)) (o 56 rfl (by decide)) (o 64 rfl (by decide)) (o 72 rfl (by decide)) (o 80 rfl (by decide)) (o 88 rfl (by decide)) (o 96 rfl (by decide))
  have s0 := sv 0 .x1 (by simp)
  rw [show (BitVec.ofNat 64 0 : Word) = 0#64 from rfl, BitVec.add_zero] at s0
  have last : MSteps M image t 1 1 (t.setPC (t.getReg .x1 &&& ~~~1#64)) := by
    rcases hc with h' | h'
    · exact MSteps.of_ret h'.search 360 rfl t h.pc
    · exact MSteps.of_ret1 h'.search 360 (by decide) rfl t h.pc
  refine ⟨_, h.run.trans last, congrArg (· &&& ~~~1#64) (e1.trans s0), by rw [MachineState.getReg_setPC, e2, hu]; exact ad8 _ _, fun r hr => ?_, h.keep .x10, m⟩
  rw [MachineState.getReg_setPC]
  have hne2 : r ≠ .x2 := fun h => hr (by simp [h])
  have hnc : r ∉ callerClob := fun h => hr (by simp [h])
  by_cases hk : r ∈ [Reg.x2, .x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hne2
    · exact absurd (by decide) hnc
    · exact e8.trans (sv 8 _ (by simp))
    · exact e9.trans (sv 16 _ (by simp))
    · exact e18.trans (sv 24 _ (by simp))
    · exact e19.trans (sv 32 _ (by simp))
    · exact e20.trans (sv 40 _ (by simp))
    · exact e21.trans (sv 48 _ (by simp))
    · exact e22.trans (sv 56 _ (by simp))
    · exact e23.trans (sv 64 _ (by simp))
    · exact e24.trans (sv 72 _ (by simp))
    · exact e25.trans (sv 80 _ (by simp))
    · exact e26.trans (sv 88 _ (by simp))
    · exact e27.trans (sv 96 _ (by simp))
  · rw [h.regs r hk]
    exact g r fun h => (clob_split r h).elim hnc hk

theorem retSM (hc : GoAt image b) (hT : TabOK T) (hM : TabM M T) {s u : MachineState} (hs : s.getReg .x2 = BitVec.ofNat 64 (T.F + 144)) (S : Sav T s u) (hu : u.getReg .x2 = BitVec.ofNat 64 T.F) (g : RegsPreserved (.x2 :: allClob) s u) (hpc : u.pc = ad b 346) :
    ∃ v, MSteps M image u 15 15 v ∧ v.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s v ∧ v.getReg .x10 = u.getReg .x10 ∧ ∀ a, v.getMem a = u.getMem a := by
  obtain ⟨v, h1, h2, hsp, h3, h4, h5⟩ := retBodySM hc.to1 hT hM S hu g hpc
  refine ⟨v, h1, h2, fun r hr => ?_, h4, h5⟩
  by_cases h2r : r = .x2
  · subst h2r; exact hsp.trans hs.symm
  · exact h3 r (by simp [h2r, hr])

theorem retS (hc : GoAt image b) (hT : TabOK T) {s u : MachineState} (hs : s.getReg .x2 = BitVec.ofNat 64 (T.F + 144)) (S : Sav T s u) (hu : u.getReg .x2 = BitVec.ofNat 64 T.F) (g : RegsPreserved (.x2 :: allClob) s u) (hpc : u.pc = ad b 346) :
    ∃ v, Steps image u 15 15 v ∧ v.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s v ∧ v.getReg .x10 = u.getReg .x10 ∧ ∀ a, v.getMem a = u.getMem a := by
  obtain ⟨v, h1, rest⟩ := retSM hc hT (tabM_any T) hs S hu g hpc
  exact ⟨v, h1.toSteps, rest⟩

/-! ### The top theorem -/

/-- Own cycles of one search. -/
def topC (δ : Nat) (T : Tab) (c0 : Nat) (W : Tab → Tr → Nat → Nat) : Tr → Nat
  | .tip _ => 0
  | .join β n tl tr => 1377186 + c0 + (W T tl 2 + W T tr 3) + twC T (2 * T.tip0 - 2) 2 + 2 * δ * T.tip0 + (74 + 2 * δ) * T.tip0 + frC (.join β n tl tr)

/-- Own cycles of one search, parameterized by sort cost `sC`. -/
def topCOf (δ : Nat) (sC : Nat → Nat) (T : Tab) (c0 : Nat) (W : Tab → Tr → Nat → Nat) : Tr → Nat
  | .tip _ => 0
  | .join β n tl tr => 1377186 + c0 + (W T tl 2 + W T tr 3) + twCOf sC T (2 * T.tip0 - 2) 2 + 2 * δ * T.tip0 + (74 + 2 * δ) * T.tip0 + frC (.join β n tl tr)

theorem topCOf_std (δ : Nat) (T : Tab) (c0 : Nat) (W : Tab → Tr → Nat → Nat) (t : Tr) :
    topCOf δ sCStd T c0 W t = topC δ T c0 W t := by
  cases t <;> simp [topCOf, topC, twCOf_std]

theorem fillSI {I : SimImpl M} (plain : Signer.Plain c) {δ : Nat} {dead : Prop} {sC : Nat → Nat} (hc : WalkCold image b T δ dead) (hso : SortOps I image b sC) {cL : Nat} {W : Tab → Tr → Nat → Nat} (hB : BatchTopI I image b cL W dead) (small : T.tip0 ≤ 512) (hT : TabOK T) (hM : TabM M T) (hdead : T.tip0 ≠ 412 → dead) (hL : Lim T) (h4 : 4 ≤ T.tip0) (hb : T.F + 144 ≤ T.tb) {β n k : Nat} {tl tr : Tr} (f : Fits T c (.join β n tl tr) 1 k 0)
    {h : HalfP} {s : MachineState} (E : Env T s) (la : LazyAt T s (.join β n tl tr) 1 0 (.join [] h.l h.r h.s h.q)) (R : Rdy T tl tr h.l h.r s) (w1 : cL * tot h.l ≤ W T tl 2) (w2 : cL * tot h.r ≤ W T tr 3)
    (t1 : tot h.l ≤ tl.hardAt) (t2 : tot h.r ≤ tr.hardAt) (e1 : h.l.es.length = (h.s + 1) / 2) (e2 : h.r.es.length = h.s / 2) (tb : gm s (T.F + 104) = BitVec.ofNat 64 T.tb) (fl0 : T.w 0 3 = 0#64)
    (hpc : match h.q with | [] => s.pc = ad b 116 | p :: _ => s.pc = ad b 67 ∧ s.getReg .x9 = BitVec.ofNat 64 T.tb ∧ s.getReg .x10 = BitVec.ofNat 64 p.1 ∧ s.getReg .x11 = BitVec.ofNat 64 p.2) :
    AmtI I image s (match h.q, h.l.twins || h.r.twins with
      | p :: _, false => pure (some (h.l.pick p.1, h.r.pick p.2))
      | _, _ => do
          let (l, _, ul) ← batchP c tl (k - 1) 0 h.l
          let (r, _, ur) ← batchP c tr (k - 1) 1 h.r
          pure ((pairsP β l r ul ur).head?.map fun p => (l.pick p.1, r.pick p.2)))
      (8 + twCOf sC T (2 * T.tip0 - 2) 2 + 2 * δ * T.tip0 + ((W T tl 2 - cL * tot h.l) + (W T tr 3 - cL * tot h.r) + moveC δ T tl)) fun u y κ m =>
        Fin T b s u y ∧ m + tot h.l + tot h.r ≤ tl.hardAt + tr.hardAt ∧ κ + cL * (tot h.l + tot h.r) ≤ 8 + twCOf sC T (2 * T.tip0 - 2) 2 + 2 * δ * T.tip0 + (W T tl 2 + W T tr 3 + moveC δ T tl) := by
  obtain ⟨l, r, st, q⟩ := h
  dsimp only at la R w1 w2 t1 t2 e1 e2 hpc ⊢
  have hF := hT.F
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  have stageSep := hT.stageSep
  obtain ⟨hp8, hp1⟩ := hT.hp
  have htb := hT.tb
  cases q with
  | nil => exact (phase2I plain hc hB small hT hM hdead hL h4 hb f E R w1 w2 tb fl0 hpc).mono (by omega) fun _ _ _ _ _ h => ⟨h.1, h.2.1, by have := h.2.2; omega⟩
  | cons p q =>
    obtain ⟨hpc, r9, r10, r11⟩ := hpc
    obtain ⟨s1, h1, a8, a27, m1⟩ := nFM (M := M) (goOfWalk hc) s hpc (by rw [r9, ad8]; exact hM.okTb hT (by decide) (by omega)) (by rw [r9, ad8, flagM E, fl0]) (by rw [E.s3, ad8]; exact hM.okLo (by omega) (by omega)) (by rw [E.s3, ad8]; exact hM.okLo (by omega) (by omega))
    rw [E.s3, ad8, ad8, r10, r11] at m1
    have o1 : MemEqOutside (rtW T) s s1 := out_of (ws := [T.hp + 88, T.hp + 120]) (fun a ha => by rw [m1, if_neg (ha _ (by simp)), if_neg (ha _ (by simp))])
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]; omega)
    have keep : ∀ a, a ≤ MEMORY_BYTES → 0x110000 ≤ a → gm s1 a = gm s a := fun a h1 h2 => out_at o1 h1 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega)
    have E1 : Env T s1 := by
      refine Env.out E hT (fun q hq => h1.regs q (by revert q; decide)) o1 ?_ ?_ <;> simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] <;> omega
    have same : ∀ {t : Tr} {st : PSt} {i rd : Nat}, Ge t i → LazyAt T s t i rd st → (∀ j es, AtE st i j es → 1 ≤ j ∧ j < 2 * T.tip0) → LazyAt T s1 t i rd st := fun {t st i rd} i1 la hn => LazyAt.mark i1 la fun j es hj => by
      obtain ⟨j1, j2⟩ := hn j es hj
      refine ⟨fun z hz => keep _ (by unfold Tab.sa; omega) (by unfold Tab.sa; omega), fun hj1 => ?_⟩
      have nd : T.Nd j := ⟨by omega, j2⟩
      obtain ⟨rd', N⟩ := LazyAt.node (by cases t <;> unfold Ge at i1 <;> omega) la hj hj1
      have e1 := (hT.eb j nd).2
      have e2 := (hT.lb j nd).2
      have e3 := N.room
      exact ⟨fun y hy => ⟨keep _ (by omega) (by omega), keep _ (by omega) (by omega)⟩, fun y hy => .inl (keep _ (by omega) (by omega)), fun y hy => keep _ (by omega) (by omega)⟩
    have la1 := same (by unfold Ge; omega) la fun j es hj => by obtain ⟨a, b, -⟩ := AtE.nd f la hj; exact ⟨a, b⟩
    have fl := f.2.2.2.2.2.1
    have fr := f.2.2.2.2.2.2
    have sm : Small T (.join [] l r st (p :: q)) := fun j es hj j1 => by
      rcases hj with ⟨rfl, -⟩ | h | h
      · exact absurd rfl j1
      · exact small_of fl (by decide) R.el h
      · exact small_of fr (by decide) R.er h
    have overhead : δ * (2 * T.tip0 - 2) ≤ 2 * δ * T.tip0 := by
      rw [Nat.mul_comm 2 δ, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
    have htw := twSI hc hso hT hM hL f sm (2 * T.tip0 - 3) (i := 2) (by omega) le_rfl E1 la1 ⟨a8, (h1.keep .x9).trans r9, a27⟩ h1.pc
    have htw_bd : twCOf sC T (2 * T.tip0 - 3 + 1) 2 + δ * (2 * T.tip0 - 3 + 1) ≤ twCOf sC T (2 * T.tip0 - 2) 2 + 2 * δ * T.tip0 := by
      rw [show 2 * T.tip0 - 3 + 1 = 2 * T.tip0 - 2 by omega]; omega
    have htwA : AmtI I image s1 (pure ()) (twCOf sC T (2 * T.tip0 - 2) 2 + 2 * δ * T.tip0)
        (fun u _ _ m => m = 0 ∧ Env T u ∧ LazyAt T u (.join β n tl tr) 1 0 (.join [] l r st (p :: q)) ∧
          RegsPreserved twCl s1 u ∧ (MemEqOutside (twWr T) s1 u ∧ KM s1 u) ∧
          (u.pc = ad b 82 ∧ (∀ j, 2 ≤ j → j < 2 * T.tip0 → ∀ es, AtE (.join [] l r st (p :: q)) 1 j es → (es.map PEnt.v).Nodup) ∨
           u.pc = ad b 116 ∧ ∃ j es, j ≠ 1 ∧ AtE (.join [] l r st (p :: q)) 1 j es ∧ ¬ (es.map PEnt.v).Nodup)) :=
      I.conseq htw htw_bd fun u _ cst ⟨hcy, hbl, _, rest⟩ hst =>
        ⟨max cst.steps cst.cycles, max_le (hst.trans htw_bd) (hcy.trans htw_bd), le_max_left _ _, by rw [hbl]; omega, hbl, rest⟩
    have hpb : ∀ {α} (x : OracleComp HashSpec α) {K Q}, AmtI I image s (pure () >>= fun _ => x) K Q → AmtI I image s x K Q := by
      intro _ x _ _ h; rwa [pure_bind] at h
    refine hpb _ ?_
    refine (AmtI.steps (k1 := 8) (K := (twCOf sC T (2 * T.tip0 - 2) 2 + 2 * δ * T.tip0) + ((W T tl 2 - cL * tot l) + (W T tr 3 - cL * tot r) + moveC δ T tl)) h1.run le_rfl le_rfl ?_).mono (by omega) (fun _ _ _ _ _ h => h)
    refine AmtI.bind htwA (by omega) ?_
    rintro u _ κtw mtw hκtw ⟨rfl, E2, la2, g2, ⟨o2, km⟩, res⟩
    have o2 := twWr_sub o2
    have g : RegsPreserved allClob s u := h1.regs.trans g2 (by decide) (by decide)
    have o : MemEqOutside (WrH T) s u := fun a ha => by
      have hh := ha (T.hp + 64, T.hp + 64 * T.tip0) (by simp)
      dsimp only at hh
      rw [o2 a fun r hr => ha r (List.mem_append_left _ hr), o1 a (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega)]
    have tb2 : gm u (T.F + 104) = BitVec.ofNat 64 T.tb := (out_at o (by omega) (by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq, or_imp, forall_and]; omega)).trans tb
    have hl' : ∀ a, T.hp ≤ a → a + 8 ≤ 0x110000 → gm u a = gm s1 a := fun a x1 x2 => out_at o2 (by omega) (by
      have := hT.hpo
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega)
    have tw : (l.twins || r.twins) = false ↔ ∀ j es, AtE (.join [] l r st (p :: q)) 1 j es → j ≠ 1 → (es.map PEnt.v).Nodup := by
      rw [Bool.or_eq_false_iff, twins_iff l 2, twins_iff r 3]
      constructor
      · rintro ⟨x1, x2⟩ j es (⟨rfl, -⟩ | h | h) j1
        exacts [absurd rfl j1, x1 j es h, x2 j es h]
      · refine fun x => ⟨fun j es h => x j es (.inr (.inl h)) ?_, fun j es h => x j es (.inr (.inr h)) ?_⟩
        · have := (AtE.nd fl R.ll h).1; omega
        · have := (AtE.nd fr R.lr h).1; omega
    rcases res with ⟨pu, nd⟩ | ⟨pu, j, es, j1, hj, nd⟩
    · -- no twins
      rw [tw.2 fun j es hj j1 => by obtain ⟨x1, x2, -⟩ := AtE.nd f la hj; exact nd j (by omega) x2 es hj]
      obtain ⟨-, -, -, -, l5, l6, l7⟩ := la2
      obtain ⟨p1, p2⟩ := l5 p (List.mem_cons_self ..)
      obtain ⟨v, n'', k'', v1, v2, v3, v4, v5, v6, v7, v8, v9, v10⟩ := pickSM hc hT hM hb (tl := tl) (tr := tr) (c := c) (k := k - 1) (l := l) (r := r) (x1 := p.1) (x2 := p.2) ⟨fl, fr, R.wl, R.wr, p1, p2, LazyAt.ent l6, LazyAt.ent l7⟩ E2 tb2
        (by rw [hl' _ (by omega) (by omega)]; change s1.getMem _ = _; rw [m1, if_neg (ne' (by omega) (by omega) (by omega)), if_pos rfl])
        (by rw [hl' _ (by omega) (by omega)]; change s1.getMem _ = _; rw [m1, if_pos rfl]) fl0 pu
      refine (AmtI.steps (k1 := k'') (K := 0) v3 v1 le_rfl (AmtI.pure ?_)).mono (by unfold moveC; omega) (fun _ _ _ _ _ h => h)
      exact ⟨⟨v4, v5.trans (E2.sp.trans E.sp.symm), g.trans v7 (by simp) (by simp), o.trans fun a ha => v8 a fun r hr => ha r (List.mem_append_right _ hr), v6, v9, v10⟩, by omega, by unfold moveC; rw [mul_add]; omega⟩
    · -- a twin
      rw [show (l.twins || r.twins) = true from by
        by_contra h
        exact nd (tw.1 (by simpa using h) j es hj j1)]
      obtain ⟨-, -, -, -, -, l6, l7⟩ := la2
      obtain ⟨-, -, -, -, -, z6, z7⟩ := la
      have R2 : Rdy T tl tr l r u := ⟨by rw [← e1, min_self] at l6; exact l6, by rw [← e2, min_self] at l7; exact l7, R.el, R.er, R.pl, R.pr, R.wl, R.wr, fun i hi => by
        refine (km _ (by simp only [aMK]; omega) (by simp only [aMK]; omega)).trans ((keep _ ?_ ?_).trans (R.mz i hi)) <;> simp only [aMK] <;> omega⟩
      refine (phase2I plain hc hB small hT hM hdead hL h4 hb f E2 R2 w1 w2 tb2 fl0 pu).mono (by omega) fun v y κ m _ h => ?_
      obtain ⟨F, x1, x2⟩ := h
      exact ⟨⟨F.pc, F.sp.trans (E2.sp.trans E.sp.symm), g.trans F.regs (by simp) (by simp), o.trans F.mem, F.res⟩, by omega, by omega⟩

theorem fillS (plain : Signer.Plain c) {δ : Nat} (hc : WalkAt image b T δ) {cL : Nat} {W : Tab → Tr → Nat → Nat} (hB : BatchTop image b cL W) (small : T.tip0 ≤ 512) (hT : TabOK T) (hL : Lim T) (h4 : 4 ≤ T.tip0) (hb : T.F + 144 ≤ T.tb) {β n k : Nat} {tl tr : Tr} (f : Fits T c (.join β n tl tr) 1 k 0)
    {h : HalfP} {s : MachineState} (E : Env T s) (la : LazyAt T s (.join β n tl tr) 1 0 (.join [] h.l h.r h.s h.q)) (R : Rdy T tl tr h.l h.r s) (w1 : cL * tot h.l ≤ W T tl 2) (w2 : cL * tot h.r ≤ W T tr 3)
    (t1 : tot h.l ≤ tl.hardAt) (t2 : tot h.r ≤ tr.hardAt) (e1 : h.l.es.length = (h.s + 1) / 2) (e2 : h.r.es.length = h.s / 2) (tb : gm s (T.F + 104) = BitVec.ofNat 64 T.tb) (fl0 : T.w 0 3 = 0#64)
    (hpc : match h.q with | [] => s.pc = ad b 116 | p :: _ => s.pc = ad b 67 ∧ s.getReg .x9 = BitVec.ofNat 64 T.tb ∧ s.getReg .x10 = BitVec.ofNat 64 p.1 ∧ s.getReg .x11 = BitVec.ofNat 64 p.2) :
    Amt image s (match h.q, h.l.twins || h.r.twins with
      | p :: _, false => pure (some (h.l.pick p.1, h.r.pick p.2))
      | _, _ => do
          let (l, _, ul) ← batchP c tl (k - 1) 0 h.l
          let (r, _, ur) ← batchP c tr (k - 1) 1 h.r
          pure ((pairsP β l r ul ur).head?.map fun p => (l.pick p.1, r.pick p.2)))
      (8 + twC T (2 * T.tip0 - 2) 2 + 2 * δ * T.tip0 + ((W T tl 2 - cL * tot h.l) + (W T tr 3 - cL * tot h.r) + moveC δ T tl)) fun u y κ m =>
        Fin T b s u y ∧ m + tot h.l + tot h.r ≤ tl.hardAt + tr.hardAt ∧ κ + cL * (tot h.l + tot h.r) ≤ 8 + twC T (2 * T.tip0 - 2) 2 + 2 * δ * T.tip0 + (W T tl 2 + W T tr 3 + moveC δ T tl) := by
  have hr := fillSI (I := SimImpl.plain) plain hc.toCold (SortOps.ofCode SimImpl.plain hc.codeSort) hB.toI small hT (tabM_any T) (fun _ => trivial) hL h4 hb f E la R w1 w2 t1 t2 e1 e2 tb fl0 hpc
  rwa [twCOf_std] at hr

theorem tot_hard : ∀ {t : Tr} {st : PSt}, Even t st → tot st ≤ t.hardAt
  | .tip _, .tip _, h => h
  | .join .., .join .., h => by
    have h1 := tot_hard h.2.2.2.1
    have h2 := tot_hard h.2.2.2.2
    have h3 := h.1
    simp only [tot, Tr.hardAt]; omega
  | .tip _, .join .., e => e.elim
  | .join .., .tip _, e => e.elim

/-- **`ms_search` body starting at `ad b 1`** (right after `ADDI sp, sp, -144`), parameterized by `SimImpl` and `SortOps`. -/
theorem top_spec_bodyI {I : SimImpl M} (plain : Signer.Plain c) {δ : Nat} {dead : Prop} {sC : Nat → Nat} (hc : WalkCold image b T δ dead) (hso : SortOps I image b sC) {cL c0 : Nat} {W : Tab → Tr → Nat → Nat} (hZ : LazyTopI I image b cL c0 dead) (hB : BatchTopI I image b cL W dead) (small : T.tip0 ≤ 512) (hT : TabOK T) (hM : TabM M T) (hdead : T.tip0 ≠ 412 → dead) (hL : Lim T) (h4 : 4 ≤ T.tip0) {β n k : Nat} {tl tr : Tr}
    (f : Fits T c (.join β n tl tr) 1 k 0) (w1 : cL * tl.hardAt ≤ W T tl 2) (w2 : cL * tr.hardAt ≤ W T tr 3) {s : MachineState} (P : PreBody T s) (fl0 : T.w 0 3 = 0#64) (hpc : s.pc = ad b 1) :
    AmtI I image s (searchP c (.join β n tl tr) k) (topCOf δ sC T c0 W (.join β n tl tr) - 1) fun u y _ m =>
      (u.pc = s.getReg .x1 &&& ~~~1#64) ∧ u.getReg .x2 = BitVec.ofNat 64 (T.F + 144) ∧ RegsPreserved (.x2 :: callerClob) s u ∧ MemEqOutside (WrH T ++ [(T.F, T.F + 144)]) s u ∧ m ≤ tl.hardAt + tr.hardAt ∧
      match y with
      | none => u.getReg .x10 = 0#64
      | some p => u.getReg .x10 = 1#64 ∧ VTAt u (BitVec.ofNat 64 T.hp) p.1 2 ∧ VTAt u (BitVec.ofNat 64 T.hp) p.2 3 := by
  have hF := hT.F
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  have stageSep := hT.stageSep
  obtain ⟨hp8, hp1⟩ := hT.hp
  have hpo := hT.hpo
  obtain ⟨s1, h1, E1, a8, a9, a24, S1, z1, z2, o1⟩ := entryBodySM hc.search hc.toSrCold hT hM hdead hpc P
  have la1 : LazyAt T s1 (.join β n tl tr) 1 0 (PSt.init (.join β n tl tr)) := lazy_init hT P.cleared z1 z2 f le_rfl
  have tc : topCOf δ sC T c0 W (.join β n tl tr) - 1 = 1377185 + (c0 + (W T tl 2 + W T tr 3) + twCOf sC T (2 * T.tip0 - 2) 2 + 2 * δ * T.tip0 + (74 + 2 * δ) * T.tip0 + (43 * tl.cap + 72)) := by simp only [topCOf, frC]; omega
  rw [tc]
  have ec : 49185 + 10 * (clearCount T + 1) ≤ 1377185 := by unfold clearCount; split <;> decide
  refine AmtI.steps (k1 := 1377185) h1.run ec ec ?_
  rw [searchP, ← bind_pure (bind _ _), bind_assoc]
  have wf := fill_wf (b := β) (next_wf c plain tl (k - 1) 0) (next_wf c plain tr (k - 1) 1) (tl.cap + tr.cap) ⟨PSt.init tl, PSt.init tr, 0, []⟩ ⟨PSt.init tl, PSt.init tr, 0, []⟩ ⟨wf_init tl, wf_init tr, le_rfl, le_rfl, by simp⟩
  refine AmtI.bind (AmtI.inv (AmtI.inv (hZ T c β n tl tr k s1 plain hT hM hdead E1 f h1.pc a8 a9 a24 la1) wf) (top_pd c β n (tl.cap + tr.cap) tl tr (k - 1) 0 1)) (by rw [mul_add]; omega) ?_
  rintro u ⟨ok, h⟩ κ m hκ ⟨⟨⟨E2, g2, o2, c2, la2, e1, e2, ev1, ev2, hm, hκ', hp⟩, hw⟩, hpd⟩
  dsimp only at la2 e1 e2 ev1 ev2 hm hp hw hpd ⊢
  have t1 := tot_hard ev1
  have t2 := tot_hard ev2
  have k1 : cL * tot h.l ≤ W T tl 2 := (Nat.mul_le_mul_left _ t1).trans w1
  have k2 : cL * tot h.r ≤ W T tr 3 := (Nat.mul_le_mul_left _ t2).trans w2
  have mz : MarkZ u := fun i hi => by
    have q : gm u (aMK + 8 * i) = gm s1 (aMK + 8 * i) := c2 _ (by simp only [aMK]; omega) (by unfold Scr; simp only [aMK]; omega) fun j j1 j2 _ ho => by
      have := own_rng hT small j1 j2 ho; simp only [aMK] at this
      rcases ho with ho | ⟨nd, ho⟩
      · unfold Tab.sa at ho; omega
      · have e1 := (hT.eb j nd).2; have e2 := (hT.lb j nd).2; have e3 := (hT.ub j nd).2; omega
    exact q.trans (z1 _ (by simp only [aMK]; omega) (by simp only [aMK]; omega) (by simp only [aMK]; omega))
  have S2 : Sav T s u := S1.out hT o2 (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega)
  have l6 := la2.2.2.2.2.2.1
  have l7 := la2.2.2.2.2.2.2
  rw [← e1, min_self] at l6
  rw [← e2, min_self] at l7
  have F := fillSI plain hc hso hB small hT hM hdead hL h4 P.hi f (h := h) E2 la2 ⟨l6, l7, ev1, ev2, hpd.2.1, hpd.2.2, hw.l, hw.r, mz⟩ k1 k2 t1 t2 e1 e2 S2.1 fl0 hp
  refine AmtI.bind F (by rw [hm, mul_add] at hκ'; unfold moveC; omega) ?_
  rintro v y κ3 m3 hκ3 ⟨fin, x1, x2⟩
  have S3 : Sav T s v := S2.out hT fin.mem (by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq, or_imp, forall_and]; omega)
  have G : RegsPreserved (.x2 :: allClob) s v := (h1.regs.trans g2 (c := .x2 :: allClob) (fun _ hr => List.mem_cons_of_mem _ hr) (fun _ hr => List.mem_cons_of_mem _ hr)).trans fin.regs (by simp) (fun _ hr => List.mem_cons_of_mem _ hr)
  obtain ⟨w, r1, r2, rsp, r3, r4, r5⟩ := retBodySM (goOfWalk hc) hT hM S3 (fin.sp.trans E2.sp) G fin.pc
  refine (AmtI.steps (k1 := 15) (K := 0) r1 le_rfl le_rfl (AmtI.pure ?_)).mono (by rw [hm, mul_add] at hκ'; rw [mul_add] at x2; unfold moveC at x2; omega) (fun _ _ _ _ _ h => h)
  refine ⟨r2, rsp, r3, fun a ha => ?_, by omega, ?_⟩
  · have q1 := fun r hr => ha r (List.mem_append_left _ hr)
    have q2 := ha (T.F, T.F + 144) (by simp)
    have q3 := q1 (0x110000, srTabHi) (by simp)
    dsimp only at q2 q3
    rw [r5, fin.mem a q1, o2 a fun r hr => q1 r (List.mem_append_left _ hr), o1 a (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega)]
  · have vt : ∀ {x : VT} {i : Nat}, VTAt v (BitVec.ofNat 64 T.hp) x i → VTAt w (BitVec.ofNat 64 T.hp) x i := fun {x} => by
      induction x with
      | low a n _ => intro i h; simpa only [VTAt, NodeAt, r5] using h
      | up a x y _ hx hy => intro i h; exact ⟨by simpa only [NodeAt, r5] using h.1, hx h.2.1, hy h.2.2⟩
    have res := fin.res
    cases y with
    | none => exact r4.trans res
    | some p => exact ⟨r4.trans res.1, vt res.2.1, vt res.2.2⟩

/-- **`ms_search` is `searchP`**, for any table without the flag of the joint search (`SimImpl`). -/
theorem top_specI {I : SimImpl M} (plain : Signer.Plain c) {δ : Nat} (hc : WalkAt image b T δ) {cL c0 : Nat} {W : Tab → Tr → Nat → Nat} (hZ : LazyTopI I image b cL c0) (hB : BatchTopI I image b cL W) (small : T.tip0 ≤ 512) (hT : TabOK T) (hM : TabM M T) (hL : Lim T) (h4 : 4 ≤ T.tip0) {β n k : Nat} {tl tr : Tr}
    (f : Fits T c (.join β n tl tr) 1 k 0) (w1 : cL * tl.hardAt ≤ W T tl 2) (w2 : cL * tr.hardAt ≤ W T tr 3) {s : MachineState} (P : Pre T s) (fl0 : T.w 0 3 = 0#64) (hpc : s.pc = ad b 0) :
    AmtI I image s (searchP c (.join β n tl tr) k) (topC δ T c0 W (.join β n tl tr)) fun u y _ m =>
      (u.pc = s.getReg .x1 &&& ~~~1#64) ∧ RegsPreserved callerClob s u ∧ MemEqOutside (WrH T ++ [(T.F, T.F + 144)]) s u ∧ m ≤ tl.hardAt + tr.hardAt ∧
      match y with
      | none => u.getReg .x10 = 0#64
      | some p => u.getReg .x10 = 1#64 ∧ VTAt u (BitVec.ofNat 64 T.hp) p.1 2 ∧ VTAt u (BitVec.ofNat 64 T.hp) p.2 3 := by
  have hF := hT.F
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  have code42 := CodeAt.sub hc.search 0 42 (by decide)
  rw [Nat.mul_zero, BitVec.add_zero, List.drop_zero] at code42
  obtain ⟨s0, h0, e2, m0⟩ := tE0M (M := M) code42 s hpc
  have e2' : s0.getReg .x2 = BitVec.ofNat 64 T.F := by
    rw [e2]; exact spk (k := 0) P.sp (by change T.F < 2 ^ 60; omega) rfl (by decide)
  have P0 : PreBody T s0 := ⟨e2', (h0.keep .x10).trans P.a0, (h0.keep .x11).trans P.a1, (h0.keep .x12).trans P.a2,
    fun d hd k hk => (m0 _).trans (P.tab d hd k hk),
    P.inp.frame hT (fun a _ _ => m0 _), P.w0, P.hi, P.cleared⟩
  have hB' := top_spec_bodyI plain hc.toCold (SortOps.ofCode I hc.codeSort) hZ hB small hT hM (fun _ => trivial) hL h4 f w1 w2 P0 fl0 h0.pc
  rw [topCOf_std] at hB'
  refine (AmtI.steps (k1 := 1) h0.run le_rfl le_rfl (hB'.mono le_rfl fun u y _ m _ ⟨h1, hsp, h2, h3, h4, h5⟩ => ?_)).mono (by simp only [topC]; omega) (fun _ _ _ _ _ h => h)
  refine ⟨by rw [h1, h0.keep .x1], fun r hr => ?_, fun a ha => (h3 a ha).trans (m0 a), h4, h5⟩
  by_cases h2r : r = .x2
  · subst h2r; exact hsp.trans P.sp.symm
  · exact (h2 r (by simp [h2r, hr])).trans (h0.regs r (by simp [h2r]))

/-- **`ms_search` is `searchP`**, for any table without the flag of the joint search. -/
theorem top_spec (plain : Signer.Plain c) {δ : Nat} (hc : WalkAt image b T δ) {cL c0 : Nat} {W : Tab → Tr → Nat → Nat} (hZ : LazyTop image b cL c0) (hB : BatchTop image b cL W) (small : T.tip0 ≤ 512) (hT : TabOK T) (hL : Lim T) (h4 : 4 ≤ T.tip0) {β n k : Nat} {tl tr : Tr}
    (f : Fits T c (.join β n tl tr) 1 k 0) (w1 : cL * tl.hardAt ≤ W T tl 2) (w2 : cL * tr.hardAt ≤ W T tr 3) {s : MachineState} (P : Pre T s) (fl0 : T.w 0 3 = 0#64) (hpc : s.pc = ad b 0) :
    Amt image s (searchP c (.join β n tl tr) k) (topC δ T c0 W (.join β n tl tr)) fun u y _ m =>
      (u.pc = s.getReg .x1 &&& ~~~1#64) ∧ RegsPreserved callerClob s u ∧ MemEqOutside (WrH T ++ [(T.F, T.F + 144)]) s u ∧ m ≤ tl.hardAt + tr.hardAt ∧
      match y with
      | none => u.getReg .x10 = 0#64
      | some p => u.getReg .x10 = 1#64 ∧ VTAt u (BitVec.ofNat 64 T.hp) p.1 2 ∧ VTAt u (BitVec.ofNat 64 T.hp) p.2 3 :=
  top_specI (I := SimImpl.plain) plain hc hZ.toI hB.toI small hT (tabM_any T) hL h4 f w1 w2 P fl0 hpc

end ShrincsGolfCandidate.S2769.Machine.Sr.Top

end E1SrTopMain
