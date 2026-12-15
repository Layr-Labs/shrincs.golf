import ShrincsGolfCandidate.Match.Machine.SrLazyEnd
import ShrincsGolfCandidate.Match.Machine.SrBatchAll
import ShrincsGolfCandidate.Match.Machine.SrTopMain
import ShrincsGolfCandidate.Match.Machine.SrSum
import ShrincsGolfCandidate.Match.Machine.ImgSign
import ShrincsGolfCandidate.Match.Machine.ImgKeygen

/-! # Search tables, query words and return contracts

The concrete keygen inputs discharge the table, staging, query and price
requirements. The phase composition is factored out so both hash
contracts can be checked independently on the current image.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.TopE

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Machine.Img (ADDR_L3_HEAP ADDR_HT_HEAP)
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Machine.Sr.Wk ShrincsGolfCandidate.S2769.Machine.Sr.Top
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

/-! ### Tree 3 in the two images -/

theorem hard_le {T : Tab} : ∀ (t : Tr) (i : Nat), 263 * t.hardAt ≤ wW T t i
  | .tip r, i => by
    simp only [Tr.hardAt, wW, cEnt, wTip, tailC]
    by_cases h : r ≤ 3
    · omega
    by_cases four : r = 4
    · subst r; rw [show Nat.clog 2 4 = 2 by decide]; omega
    have hc : 3 ≤ Nat.clog 2 r := Nat.clog_mono_right 2 (show 5 ≤ r by omega)
    have := Nat.mul_le_mul_right (16 * r + 21) hc
    omega
  | .join _ n l r, i => by
    have h1 := hard_le (T := T) l (2 * i)
    have h2 := hard_le (T := T) r (2 * i + 1)
    simp only [Tr.hardAt, wW, cEnt, cHlf, wJoin, tailC]
    by_cases h : n ≤ 2
    · omega
    have hc : 3 ≤ Nat.clog 2 (2 * n) := Nat.clog_mono_right 2 (show 5 ≤ 2 * n by omega)
    have := Nat.mul_le_mul_right (16 * (2 * n) + 21) hc
    omega

def hardOK (sC : Nat → Nat) (cL : Nat) : Tr → Bool
  | .tip _ => true
  | .join β _ tl tr =>
      decide (cL * tl.hardAt ≤ wSOf sC tl 1 + (cL - cEnt) * tl.cap) &&
      decide (cL * tr.hardAt ≤ wSOf sC tr (2 ^ β) + (cL - cEnt) * tr.cap)

/-- End-to-end return and cost for `ms_search` body starting at `ad b 1` (right after `ADDI sp, sp, -144`),
parameterized by `I : SimImpl M` and `SortOps I image b sC`. -/
theorem ms_core_bodyI {M : MemPred} {I : SimImpl M} {image : Image} {b : Word} {T : Tab} {δ cL : Nat} {dead : Prop} {sC : Nat → Nat}
    (hc : WalkCold image b T δ dead) (hso : SortOps I image b sC)
    (lazyRun : LazyTopI I image b cL 280 dead) (batchRun : BatchTopI I image b cL (wTOf sC cL) dead)
    {s : MachineState} {c : Ctx} {t : Tr} {H cyc : Nat}
    (plain : Signer.Plain c) (small : T.tip0 ≤ 512) (hT : TabOK T) (hM : TabM M T) (hdead : T.tip0 ≠ 412 → dead) (hL : Lim T)
    (h4 : 4 ≤ T.tip0) (f : Fits T c t 1 H 0) (P : PreBody T s) (fl : T.w 0 3 = 0#64)
    (hpc : s.pc = ad b 1)
    (hhard : hardOK sC cL t = true)
    (room : cIn + 280 + wAllOf sC cL t + twCOf sC T (2 * T.tip0 - 2) 2 +
      (74 + 4 * δ) * T.tip0 + frC t ≤ cyc) :
    I.Run image s (searchP c t H) (cyc - 1 + t.hard) (fun u r cst =>
      u.pc = s.getReg .x1 &&& ~~~1#64 ∧
      u.getReg .x2 = BitVec.ofNat 64 (T.F + 144) ∧
      RegsPreserved (.x2 :: callerClob) s u ∧
      MemEqOutside [(0x1000, 0x1060), (T.hp + 64, T.hp + 64 * T.tip0),
        (MS_STATE, MS_TAB_END), (T.F, T.F + 144)] s u ∧
      Cost cst (cyc - 1) t.hard ∧
      match r with
      | none => u.getReg .x10 = 0#64
      | some p => u.getReg .x10 = 1#64 ∧ PairAt u (BitVec.ofNat 64 T.hp) t p) := by
  cases t with
  | tip r => have := f.1; omega
  | join β n tl tr =>
    have e := wAllOf_eq sC hT cL f
    have ⟨f1, f2, _, f4, _, f6, f7⟩ := f
    obtain ⟨z1, z2⟩ := zW_kids hT f1 f2 f4
    simp only [hardOK, Bool.and_eq_true, decide_eq_true_eq] at hhard
    have wl_eq : wTOf sC cL T tl 2 = wSOf sC tl 1 + (cL - cEnt) * tl.cap := by
      rw [wTOf, wWOf_eq sC hT f6, z1]
    have wr_eq : wTOf sC cL T tr 3 = wSOf sC tr (2 ^ β) + (cL - cEnt) * tr.cap := by
      rw [wTOf, wWOf_eq sC hT f7, z2]
    have top := I.inv ((top_spec_bodyI plain hc hso lazyRun batchRun
      small hT hM hdead hL h4 f (wl_eq ▸ hhard.1) (wr_eq ▸ hhard.2) P fl hpc).run
      (B := tl.hardAt + tr.hardAt) fun _ _ _ _ h => h.2.2.2.2.1)
      (fit_search c plain (.join β n tl tr) H)
    have le : topCOf δ sC T 280 (wTOf sC cL) (.join β n tl tr) ≤ cyc := by
      rw [topCOf, e]
      simp only [cIn, Nat.add_mul, Nat.mul_assoc] at room ⊢
      omega
    simp only [Tr.hard]
    refine I.conseq top (by omega) fun u y cst ⟨⟨⟨κ, m, _, h1, hsp, h2, h3, _, h5⟩, c1, c2⟩, hf⟩ _ =>
      ⟨h1, hsp, h2, out_sub h3 ?_, ⟨by omega, c2⟩, ?_⟩
    · change ∀ x ∈ [(0x1000, 0x1060), (0x110000, srTabHi), (T.F + 112, T.F + 144)] ++
        [(T.hp + 64, T.hp + 64 * T.tip0)] ++ [(T.F, T.F + 144)], _
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_imp, forall_and,
        forall_eq, exists_eq_or_imp, exists_eq_left, MS_STATE, MS_TAB_END]
      omega
    · cases y with
      | none => exact h5
      | some p => exact ⟨h5.1, hf p rfl, h5.2.1, h5.2.2⟩

/-- End-to-end return and cost once the call's machine table, inputs and
query refinement are established (`SimImpl`). -/
theorem ms_coreI {M : MemPred} {I : SimImpl M} {image : Image} {b : Word} {T : Tab} {δ cL : Nat}
    (hc : WalkAt image b T δ) (rate : cL ≤ 263)
    (lazyRun : LazyTopI I image b cL 280) (batchRun : BatchTopI I image b cL (wT cL))
    {s : MachineState} {c : Ctx} {t : Tr} {H cyc : Nat}
    (plain : Signer.Plain c) (small : T.tip0 ≤ 512) (hT : TabOK T) (hM : TabM M T) (hL : Lim T)
    (h4 : 4 ≤ T.tip0) (f : Fits T c t 1 H 0) (P : Pre T s) (fl : T.w 0 3 = 0#64)
    (hpc : s.pc = b) (room : cIn + 280 + wAll cL t + twC T (2 * T.tip0 - 2) 2 +
      (74 + 4 * δ) * T.tip0 + frC t ≤ cyc) :
    I.Run image s (searchP c t H) (cyc + t.hard) (fun u r cst =>
      Ret s u callerClob [(0x1000, 0x1060), (T.hp + 64, T.hp + 64 * T.tip0),
        (MS_STATE, MS_TAB_END), stk s 144] ∧
      Cost cst cyc t.hard ∧
      match r with
      | none => u.getReg .x10 = 0#64
      | some p => u.getReg .x10 = 1#64 ∧ PairAt u (BitVec.ofNat 64 T.hp) t p) := by
  cases t with
  | tip r => have := f.1; omega
  | join β n tl tr =>
    have e := wAll_eq hT cL f
    have w1 : ∀ (t : Tr) i, cL * t.hardAt ≤ wT cL T t i :=
      fun t i => (Nat.mul_le_mul_right _ rate).trans ((hard_le t i).trans (Nat.le_add_right _ _))
    have top := I.inv ((top_specI plain hc lazyRun batchRun
      small hT hM hL h4 f (w1 tl 2) (w1 tr 3) P fl (hpc.trans (BitVec.add_zero _).symm)).run
      (B := tl.hardAt + tr.hardAt) fun _ _ _ _ h => h.2.2.2.1)
      (fit_search c plain (.join β n tl tr) H)
    have le : topC δ T 280 (wT cL) (.join β n tl tr) ≤ cyc := by
      rw [topC, e]
      simp only [cIn, Nat.add_mul, Nat.mul_assoc] at room ⊢
      omega
    simp only [Tr.hard]
    refine I.conseq top (by omega) fun u y cst ⟨⟨⟨κ, m, _, h1, h2, h3, _, h5⟩, c1, c2⟩, hf⟩ _ =>
      ⟨⟨h1, h2, out_sub h3 ?_⟩, ⟨by omega, c2⟩, ?_⟩
    · have hsp := P.sp
      have hF := hT.F
      have h : (s.getReg .x2).toNat = T.F + 144 := by
        rw [hsp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; unfold MEMORY_BYTES at hF; omega
      change ∀ x ∈ [(0x1000, 0x1060), (0x110000, srTabHi), (T.F + 112, T.F + 144)] ++
        [(T.hp + 64, T.hp + 64 * T.tip0)] ++ [(T.F, T.F + 144)], _
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_imp, forall_and,
        forall_eq, exists_eq_or_imp, exists_eq_left, stk, MS_STATE, MS_TAB_END]
      omega
    · cases y with
      | none => exact h5
      | some p => exact ⟨h5.1, hf p rfl, h5.2.1, h5.2.2⟩

/-- End-to-end return and cost once the call's machine table, inputs and
query refinement are established. -/
theorem ms_core {image : Image} {b : Word} {T : Tab} {δ cL : Nat} (hc : WalkAt image b T δ)
    (rate : cL ≤ 263) (lazyRun : LazyTop image b cL 280) (batchRun : BatchTop image b cL (wT cL))
    {s : MachineState} {c : Ctx} {t : Tr} {H cyc : Nat}
    (plain : Signer.Plain c) (small : T.tip0 ≤ 512) (hT : TabOK T) (hL : Lim T)
    (h4 : 4 ≤ T.tip0) (f : Fits T c t 1 H 0) (P : Pre T s) (fl : T.w 0 3 = 0#64)
    (hpc : s.pc = b) (room : cIn + 280 + wAll cL t + twC T (2 * T.tip0 - 2) 2 +
      (74 + 4 * δ) * T.tip0 + frC t ≤ cyc) :
    SimRun image s (searchP c t H) (cyc + t.hard) (fun u r cst =>
      Ret s u callerClob [(0x1000, 0x1060), (T.hp + 64, T.hp + 64 * T.tip0),
        (MS_STATE, MS_TAB_END), stk s 144] ∧
      Cost cst cyc t.hard ∧
      match r with
      | none => u.getReg .x10 = 0#64
      | some p => u.getReg .x10 = 1#64 ∧ PairAt u (BitVec.ofNat 64 T.hp) t p) :=
  ms_coreI (I := SimImpl.plain) hc rate lazyRun.toI batchRun.toI plain small hT (tabM_any T) hL h4 f P fl hpc room

/-- The extra 54 cycles per root-child entry cover the larger lazy
allowance. This calculation uses the new batch prices too. -/
theorem room3 :
    cIn + 280 + wAll 260 (tabTr 3) + twN 3 + 74 * tip0 3 + frC (tabTr 3) + 1532861 ≤ msCyc 3 := by
  decide +kernel

/-- The signer pays for both detours on the final walk and three extra cycles per lazy entry. -/
theorem room3sign :
    cIn + 280 + wAll 263 (tabTr 3) + twN 3 + 86 * tip0 3 + frC (tabTr 3) + 1450000 ≤ msCyc 3 := by
  decide +kernel

theorem ht_pre {l tree : Nat} {s : MachineState} {tab heap : Word} {nds : List (List Node)}
    (hl : l < 4) (tabAt : MsTabAt s tab l) (align : tab.toNat % 8 = 0)
    (lo : (s.getReg .x2).toNat ≤ tab.toNat) (up : tab.toNat + 8 * msCount l ≤ MEMORY_BYTES)
    (hh : heap = ADDR_L3_HEAP ∨ heap = ADDR_HT_HEAP) (ends : EndsAt s l nds)
    (sp : StackMS s 144) (a0 : s.getReg .x10 = tab) (a1 : s.getReg .x11 = heap)
    (a2 : s.getReg .x12 = BitVec.ofNat 64 tree) :
    let T := msT l ((s.getReg .x2).toNat - 144) tab.toNat heap.toNat (BitVec.ofNat 64 tree) (htInputs nds)
    TabOK T ∧ Pre T s := by
  have hk : l < 7 := by omega
  have lim : tip0 l ≤ 1024 := (heads_ok l hk).2.1
  have mem : MEMORY_BYTES = 2 ^ 24 := rfl
  have sf := sp
  unfold StackMS MS_TAB_END at sf
  have tab' : BitVec.ofNat 64 tab.toNat = tab := by simp
  have hp' : BitVec.ofNat 64 heap.toNat = heap := by simp
  have th := (ht_rows l hl).1
  dsimp only
  constructor
  · apply msT_ok hk (by omega) (by omega)
    · rcases hh with rfl | rfl <;> simp only [ADDR_L3_HEAP, ADDR_HT_HEAP, BitVec.toNat_ofNat] <;> refine ⟨trivial, ?_⟩ <;> omega
    · rcases hh with rfl | rfl <;> simp only [ADDR_L3_HEAP, ADDR_HT_HEAP, BitVec.toNat_ofNat] <;> omega
  · refine ⟨?_, a0.trans tab'.symm, a1.trans hp'.symm, a2, msT_w hk (by change MsTabAt s (BitVec.ofNat 64 tab.toNat) l; rwa [tab']), ?_,
      msT_head hk, ?_, ?_⟩
    · change _ = BitVec.ofNat 64 ((s.getReg .x2).toNat - 144 + 144)
      rw [Nat.sub_add_cancel (by omega)]; simp
    · intro _ lf h j hj
      change lf < tip0 l at h
      exact ends.mem lf (by omega) j hj
    · change (s.getReg .x2).toNat - 144 + 144 ≤ tab.toNat
      omega
    · intro i hi
      have u := (msT_layout hk).lb i hi
      unfold clearHi
      change _ ≤ if tip0 l = 412 then _ else _
      rw [clear_end hk]
      exact u.2.2.2

section Keygen
variable (lazyRun : LazyTop keygenImage KG_PC_ms_search 260 280)
variable (batchRun : BatchTop keygenImage KG_PC_ms_search 260 (wT 260))

include lazyRun batchRun in
theorem ms_spec_keygen_of : MsSpec3 keygenImage KG_PC_ms_search := by
  intro s tree nds tab heap pc hw ht ha hlo hup hh ends sp a0 a1 a2
  obtain ⟨ok,pre⟩ := ht_pre (by decide : 3 < 4) ht ha hlo hup hh ends sp a0 a1 a2
  have run := ms_core (srAt_keygen.walk _) (cL := 260) (by decide) lazyRun batchRun
    (c := htCtx 3 tree nds) (cyc := msCyc 3) (fun _ _ _ => rfl)
    (by change tip0 3 ≤ 512; decide) ok (msT_lim (by decide)) (by change 4 ≤ tip0 3; decide)
    (ht_fits (by decide) ends.size) pre (by rfl) pc
  specialize run (by
    change cIn + 280 + wAll 260 (htShape 3) +
      twC (msT 3 _ _ _ _ _) (2 * tip0 3 - 2) 2 + 74 * tip0 3 + frC (htShape 3) ≤ msCyc 3
    rw [twC_eq]
    exact (Nat.le_add_right _ _).trans room3)
  have he : BitVec.ofNat 64 heap.toNat = heap := by simp
  simpa only [msT, he] using! run

end Keygen

theorem join_keygen : BatchJoinHash keygenImage KG_PC_ms_search :=
  fun {_} => Z.hjoin_spec srAt_keygen

theorem tip_keygen : BatchTipHash keygenImage KG_PC_ms_search :=
  fun {_} => Z.htip_spec srAt_keygen

/-- The keygen call, with the concrete lazy walk and both batch hashes. -/
theorem ms_spec_keygen : MsSpec3 keygenImage KG_PC_ms_search :=
  ms_spec_keygen_of (lazyTop srAt_keygen)
    (batch_of_hash srAt_keygen join_keygen tip_keygen (by decide))

section Signer
variable (tipSign : TipStmt signImage SG_PC_ms_search)
variable (joinSign : JoinHT signImage SG_PC_ms_search)

include tipSign joinSign in
theorem ms_spec_sign_of : MsSpec3 signImage SG_PC_ms_search := by
  intro s tree nds tab heap pc hw ht ha hlo hup hh ends sp a0 a1 a2
  obtain ⟨ok,pre⟩ := ht_pre (by decide : 3 < 4) ht ha hlo hup hh ends sp a0 a1 a2
  have run := ms_core (srAt_sign.walk (by rfl)) (cL := 263) le_rfl lazyTopSign
    (batchHT (Or.inr srAt_sign.search) tipSign joinSign (by decide))
    (c := htCtx 3 tree nds) (cyc := msCyc 3) (fun _ _ _ => rfl)
    (by change tip0 3 ≤ 512; decide) ok (msT_lim (by decide)) (by change 4 ≤ tip0 3; decide)
    (ht_fits (by decide) ends.size) pre (by rfl) pc
  specialize run (by
    change cIn + 280 + wAll 263 (htShape 3) +
      twC (msT 3 _ _ _ _ _) (2 * tip0 3 - 2) 2 + 86 * tip0 3 + frC (htShape 3) ≤ msCyc 3
    rw [twC_eq]
    exact (Nat.le_add_right _ _).trans room3sign)
  have he : BitVec.ofNat 64 heap.toNat = heap := by simp
  simpa only [msT, he] using! run

end Signer

theorem ht_pre_body {l tree : Nat} {s : MachineState} {tab heap : Word} {nds : List (List Node)}
    (hl : l < 4) (tabAt : MsTabAt s tab l) (align : tab.toNat % 8 = 0)
    (lo : (s.getReg .x2).toNat + 144 ≤ tab.toNat) (up : tab.toNat + 8 * msCount l ≤ MEMORY_BYTES)
    (hh : heap = ADDR_L3_HEAP ∨ heap = ADDR_HT_HEAP) (ends : EndsAt s l nds)
    (sp8 : (s.getReg .x2).toNat % 8 = 0) (spLo : MS_TAB_END ≤ (s.getReg .x2).toNat)
    (spHi : (s.getReg .x2).toNat + 144 ≤ MEMORY_BYTES)
    (a0 : s.getReg .x10 = tab) (a1 : s.getReg .x11 = heap)
    (a2 : s.getReg .x12 = BitVec.ofNat 64 tree) :
    let T := msT l (s.getReg .x2).toNat tab.toNat heap.toNat (BitVec.ofNat 64 tree) (htInputs nds)
    TabOK T ∧ PreBody T s := by
  have hk : l < 7 := by omega
  have lim : tip0 l ≤ 1024 := (heads_ok l hk).2.1
  have mem : MEMORY_BYTES = 2 ^ 24 := rfl
  have spLo' : srTabHi ≤ (s.getReg .x2).toNat := spLo
  have tab' : BitVec.ofNat 64 tab.toNat = tab := by simp
  have hp' : BitVec.ofNat 64 heap.toNat = heap := by simp
  have th := (ht_rows l hl).1
  dsimp only
  constructor
  · apply msT_ok hk (by omega) (by omega)
    · rcases hh with rfl | rfl <;> simp only [ADDR_L3_HEAP, ADDR_HT_HEAP, BitVec.toNat_ofNat] <;> refine ⟨trivial, ?_⟩ <;> omega
    · rcases hh with rfl | rfl <;> simp only [ADDR_L3_HEAP, ADDR_HT_HEAP, BitVec.toNat_ofNat] <;> omega
  · refine ⟨(BitVec.eq_of_toNat_eq (by dsimp only [msT]; simp)).symm, a0.trans tab'.symm, a1.trans hp'.symm, a2, msT_w hk (by change MsTabAt s (BitVec.ofNat 64 tab.toNat) l; rwa [tab']), ?_,
      msT_head hk, lo, ?_⟩
    · intro _ lf h j hj
      change lf < tip0 l at h
      exact ends.mem lf (by omega) j hj
    · intro i hi
      have u := (msT_layout hk).lb i hi
      unfold clearHi
      change _ ≤ if tip0 l = 412 then _ else _
      rw [clear_end hk]
      exact u.2.2.2

/-- The signer takes the ordinary tree-3 path through both phases. -/
theorem ms_spec_sign : MsSpec3 signImage SG_PC_ms_search :=
  ms_spec_sign_of tip_sign join_sign

/-- `twCOf` on `msT` depends only on `k` (independent of `F`, `tb`, `hp`, `x2`, `inp`). -/
theorem twCOf_msT_indep (sC : Nat → Nat) (k F tb hp F' tb' hp' : Nat) (x2 x2' : Word) (inp inp' : Inputs) :
    ∀ n i, twCOf sC (msT k F tb hp x2 inp) n i = twCOf sC (msT k F' tb' hp' x2' inp') n i
  | 0, _ => rfl
  | n + 1, i => by
    rw [twCOf, twCOf, twCOf_msT_indep sC k F tb hp F' tb' hp' x2 x2' inp inp' n (i + 1)]
    rfl

/-- Tree-3 signer search body starting right after `ms_search[0]` (`ADDI sp, sp, -144`),
at `s.pc = ad SG_PC_ms_search 1` with `sp` already decremented by 144.
Polymorphic over any cold image with `SrColdSign image SG_PC_ms_search`,
any simulation backend `I : SimImpl M`, hash hooks `ho : Z.SrHashOps I`,
sort hooks `hso : SortOps I image SG_PC_ms_search sC`, and custom budget `cyc3`. -/
theorem ms_body_cold_I {M : MemPred} {image : Image} {dead : Prop} {sC : Nat → Nat} (I : SimImpl M)
    (hc : SrColdSign image SG_PC_ms_search dead) (ho : Z.SrHashOps I image SG_PC_ms_search)
    (hso : SortOps I image SG_PC_ms_search sC) {cyc3 : Nat}
    (hhard : hardOK sC 263 (tabTr 3) = true)
    (hroom : cIn + 280 + wAllOf sC 263 (tabTr 3) + twCOf sC (msT 3 0 0 0 0#64 (htInputs [])) (2 * tip0 3 - 2) 2 +
      86 * tip0 3 + frC (tabTr 3) ≤ cyc3)
    (s : MachineState) (w : Nat) (nds : List (List Node)) (tab heap : Word)
    (hpc : s.pc = ad SG_PC_ms_search 1) (hw : w < 2 ^ 64)
    (ht : MsTabAt s tab 3) (ha : tab.toNat % 8 = 0)
    (hlo : (s.getReg .x2).toNat + 144 ≤ tab.toNat)
    (hup : tab.toNat + 8 * msCount 3 ≤ MEMORY_BYTES)
    (hh : heap = ADDR_L3_HEAP ∨ heap = ADDR_HT_HEAP) (ends : EndsAt s 3 nds)
    (sp8 : (s.getReg .x2).toNat % 8 = 0) (spLo : MS_TAB_END ≤ (s.getReg .x2).toNat)
    (spHi : (s.getReg .x2).toNat + 144 ≤ MEMORY_BYTES)
    (a0 : s.getReg .x10 = tab) (a1 : s.getReg .x11 = heap) (a2 : s.getReg .x12 = BitVec.ofNat 64 w)
    (hM : TabM M (msT 3 (s.getReg .x2).toNat tab.toNat heap.toNat (BitVec.ofNat 64 w) (htInputs nds))) :
    I.Run image s (searchP (htCtx 3 w nds) (htShape 3) (htHeight 3))
      (cyc3 - 1 + (htShape 3).hard) (fun u r cst =>
        u.pc = s.getReg .x1 &&& ~~~1#64 ∧
        u.getReg .x2 = BitVec.ofNat 64 ((s.getReg .x2).toNat + 144) ∧
        RegsPreserved (.x2 :: callerClob) s u ∧
        MemEqOutside [(0x1000, 0x1060), (heap.toNat + 64, heap.toNat + 64 * tip0 3),
          (MS_STATE, MS_TAB_END), ((s.getReg .x2).toNat, (s.getReg .x2).toNat + 144)] s u ∧
        Cost cst (cyc3 - 1) (htShape 3).hard ∧
        match r with
        | none => u.getReg .x10 = 0#64
        | some p => u.getReg .x10 = 1#64 ∧ PairAt u heap (htShape 3) p) := by
  obtain ⟨ok, pre⟩ := ht_pre_body (by decide : 3 < 4) ht ha hlo hup hh ends sp8 spLo spHi a0 a1 a2
  have run := ms_core_bodyI (I := I) (hc.walkCold rfl) hso (cL := 263)
    (lazyTopColdSignI hc ho) (batch_coldSignI hc ho hso (by decide))
    (c := htCtx 3 w nds) (cyc := cyc3) (fun _ _ _ => rfl)
    (by change tip0 3 ≤ 512; decide) ok hM (fun h => absurd rfl h) (msT_lim (by decide)) (by change 4 ≤ tip0 3; decide)
    (ht_fits (by decide) ends.size) pre (by rfl) hpc hhard
  specialize run (by
    change cIn + 280 + wAllOf sC 263 (htShape 3) +
      twCOf sC (msT 3 _ _ _ _ _) (2 * tip0 3 - 2) 2 + 86 * tip0 3 + frC (htShape 3) ≤ cyc3
    rw [twCOf_msT_indep sC 3 _ _ _ 0 0 0 _ 0#64 _ (htInputs [])]
    exact hroom)
  have he : BitVec.ofNat 64 heap.toNat = heap := by simp
  simpa only [msT, he] using! run

/-- Tree-3 signer search body starting right after `ms_search[0]` (`ADDI sp, sp, -144`),
at `s.pc = ad SG_PC_ms_search 1` with `sp` already decremented by 144.
Parameterized over any simulation backend `I : SimImpl M` and hash hooks `ho : Z.SrHashOps I`. -/
theorem ms_body_I {M : MemPred} (I : SimImpl M) (ho : Z.SrHashOps I signImage SG_PC_ms_search)
    (s : MachineState) (w : Nat) (nds : List (List Node)) (tab heap : Word)
    (hpc : s.pc = ad SG_PC_ms_search 1) (hw : w < 2 ^ 64)
    (ht : MsTabAt s tab 3) (ha : tab.toNat % 8 = 0)
    (hlo : (s.getReg .x2).toNat + 144 ≤ tab.toNat)
    (hup : tab.toNat + 8 * msCount 3 ≤ MEMORY_BYTES)
    (hh : heap = ADDR_L3_HEAP ∨ heap = ADDR_HT_HEAP) (ends : EndsAt s 3 nds)
    (sp8 : (s.getReg .x2).toNat % 8 = 0) (spLo : MS_TAB_END ≤ (s.getReg .x2).toNat)
    (spHi : (s.getReg .x2).toNat + 144 ≤ MEMORY_BYTES)
    (a0 : s.getReg .x10 = tab) (a1 : s.getReg .x11 = heap) (a2 : s.getReg .x12 = BitVec.ofNat 64 w)
    (hM : TabM M (msT 3 (s.getReg .x2).toNat tab.toNat heap.toNat (BitVec.ofNat 64 w) (htInputs nds))) :
    I.Run signImage s (searchP (htCtx 3 w nds) (htShape 3) (htHeight 3))
      (msCyc 3 - 1 + (htShape 3).hard) (fun u r cst =>
        u.pc = s.getReg .x1 &&& ~~~1#64 ∧
        u.getReg .x2 = BitVec.ofNat 64 ((s.getReg .x2).toNat + 144) ∧
        RegsPreserved (.x2 :: callerClob) s u ∧
        MemEqOutside [(0x1000, 0x1060), (heap.toNat + 64, heap.toNat + 64 * tip0 3),
          (MS_STATE, MS_TAB_END), ((s.getReg .x2).toNat, (s.getReg .x2).toNat + 144)] s u ∧
        Cost cst (msCyc 3 - 1) (htShape 3).hard ∧
        match r with
        | none => u.getReg .x10 = 0#64
        | some p => u.getReg .x10 = 1#64 ∧ PairAt u heap (htShape 3) p) :=
  ms_body_cold_I I srAt_sign.toSrColdSign ho
    (SortOps.ofCode I (srAt_sign.walk (T := msT 3 0 0 0 0#64 (htInputs [])) (by rfl)).codeSort)
    (by decide +kernel)
    (by rw [wAllOf_std, twCOf_std, twC_eq]; exact (Nat.le_add_right _ _).trans room3sign)
    s w nds tab heap hpc hw ht ha hlo hup hh ends sp8 spLo spHi a0 a1 a2 hM

/-- Tree-3 signer search from `SG_PC_ms_search`, parameterized over any simulation backend `I : SimImpl M`
and hash hooks `ho : Z.SrHashOps I`. -/
theorem ms_spec_sign_I {M : MemPred} (I : SimImpl M) (ho : Z.SrHashOps I signImage SG_PC_ms_search)
    (s : MachineState) (w : Nat) (nds : List (List Node)) (tab heap : Word)
    (pc : s.pc = SG_PC_ms_search) (hw : w < 2 ^ 64)
    (ht : MsTabAt s tab 3) (ha : tab.toNat % 8 = 0)
    (hlo : (s.getReg .x2).toNat ≤ tab.toNat) (hup : tab.toNat + 8 * msCount 3 ≤ MEMORY_BYTES)
    (hh : heap = ADDR_L3_HEAP ∨ heap = ADDR_HT_HEAP) (ends : EndsAt s 3 nds)
    (sp : StackMS s 144) (a0 : s.getReg .x10 = tab) (a1 : s.getReg .x11 = heap)
    (a2 : s.getReg .x12 = BitVec.ofNat 64 w)
    (hM : TabM M (msT 3 ((s.getReg .x2).toNat - 144) tab.toNat heap.toNat (BitVec.ofNat 64 w) (htInputs nds))) :
    I.Run signImage s (searchP (htCtx 3 w nds) (htShape 3) (htHeight 3))
      (msCyc 3 + (htShape 3).hard) (fun u r cst =>
        Ret s u callerClob [(0x1000, 0x1060), (heap.toNat + 64, heap.toNat + 64 * tip0 3),
          (MS_STATE, MS_TAB_END), stk s 144] ∧
        Cost cst (msCyc 3) (htShape 3).hard ∧
        match r with
        | none => u.getReg .x10 = 0#64
        | some p => u.getReg .x10 = 1#64 ∧ PairAt u heap (htShape 3) p) := by
  obtain ⟨ok, pre⟩ := ht_pre (by decide : 3 < 4) ht ha hlo hup hh ends sp a0 a1 a2
  have run := ms_coreI (I := I) (srAt_sign.walk (by rfl)) (cL := 263) le_rfl
    (lazyTopSignI ho) (batch_signI ho (by decide))
    (c := htCtx 3 w nds) (cyc := msCyc 3) (fun _ _ _ => rfl)
    (by change tip0 3 ≤ 512; decide) ok hM (msT_lim (by decide)) (by change 4 ≤ tip0 3; decide)
    (ht_fits (by decide) ends.size) pre (by rfl) pc
  specialize run (by
    change cIn + 280 + wAll 263 (htShape 3) +
      twC (msT 3 _ _ _ _ _) (2 * tip0 3 - 2) 2 + 86 * tip0 3 + frC (htShape 3) ≤ msCyc 3
    rw [twC_eq]
    exact (Nat.le_add_right _ _).trans room3sign)
  have he : BitVec.ofNat 64 heap.toNat = heap := by simp
  simpa only [msT, he] using! run

/-- Tree-3 signer search with VM-window memory safety (`SafeSimRun signImage`). -/
theorem ms_spec_sign_safe
    (s : MachineState) (w : Nat) (nds : List (List Node)) (tab heap : Word)
    (pc : s.pc = SG_PC_ms_search) (hw : w < 2 ^ 64)
    (ht : MsTabAt s tab 3) (ha : tab.toNat % 8 = 0)
    (hlo : (s.getReg .x2).toNat ≤ tab.toNat) (hup : tab.toNat + 8 * msCount 3 ≤ MEMORY_BYTES)
    (hh : heap = ADDR_L3_HEAP ∨ heap = ADDR_HT_HEAP) (ends : EndsAt s 3 nds)
    (sp : StackMS s 144) (a0 : s.getReg .x10 = tab) (a1 : s.getReg .x11 = heap)
    (a2 : s.getReg .x12 = BitVec.ofNat 64 w)
    (hspSafe : (s.getReg .x2).toNat ≤ VmSafe.VM_LO ∨ VmSafe.VM_HI + 144 ≤ (s.getReg .x2).toNat)
    (htabSafe : VmSafe.VM_HI ≤ tab.toNat) :
    VmSafe.SafeSimRun signImage s (searchP (htCtx 3 w nds) (htShape 3) (htHeight 3))
      (msCyc 3 + (htShape 3).hard) (fun u r cst =>
        Ret s u callerClob [(0x1000, 0x1060), (heap.toNat + 64, heap.toNat + 64 * tip0 3),
          (MS_STATE, MS_TAB_END), stk s 144] ∧
        Cost cst (msCyc 3) (htShape 3).hard ∧
        match r with
        | none => u.getReg .x10 = 0#64
        | some p => u.getReg .x10 = 1#64 ∧ PairAt u heap (htShape 3) p) :=
  (ms_spec_sign_I (SimImpl.mem M_vm)
    (Z.SrHashOps.ofCode (SimImpl.mem M_vm) srAt_sign.toSrShared loM_vm)
    s w nds tab heap pc hw ht ha hlo hup hh ends sp a0 a1 a2
    (tabM_vm
      (by
        change ((s.getReg .x2).toNat - 144) + 144 ≤ VmSafe.VM_LO ∨ VmSafe.VM_HI ≤ (s.getReg .x2).toNat - 144
        have := sp.2.1
        simp only [MS_TAB_END] at this
        omega)
      (Or.inr htabSafe))).toSafeSimRun

end ShrincsGolfCandidate.S2769.Machine.Sr.TopE
