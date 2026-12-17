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
      | some p => u.getReg .x10 = 1#64 ∧ PairAt u (BitVec.ofNat 64 T.hp) t p) := by
  cases t with
  | tip r => have := f.1; omega
  | join β n tl tr =>
    have e := wAll_eq hT cL f
    have w1 : ∀ (t : Tr) i, cL * t.hardAt ≤ wT cL T t i :=
      fun t i => (Nat.mul_le_mul_right _ rate).trans ((hard_le t i).trans (Nat.le_add_right _ _))
    have top := SimRun.inv ((top_spec plain hc lazyRun batchRun
      small hT hL h4 f (w1 tl 2) (w1 tr 3) P fl (hpc.trans (BitVec.add_zero _).symm)).run
      (B := tl.hardAt + tr.hardAt) fun _ _ _ _ h => h.2.2.2.1)
      (fit_search c plain (.join β n tl tr) H)
    have le : topC δ T 280 (wT cL) (.join β n tl tr) ≤ cyc := by
      rw [topC,e]
      simp only [cIn,Nat.add_mul,Nat.mul_assoc] at room ⊢
      omega
    simp only [Tr.hard]
    refine top.conseq (by omega) fun u y cst ⟨⟨⟨κ, m, _, h1, h2, h3, _, h5⟩, c1, c2⟩, hf⟩ _ =>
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

/-- The signer takes the ordinary tree-3 path through both phases. -/
theorem ms_spec_sign : MsSpec3 signImage SG_PC_ms_search :=
  ms_spec_sign_of tip_sign join_sign

end ShrincsGolfCandidate.S2769.Machine.Sr.TopE
