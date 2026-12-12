import ShrincsGolfCandidate.Match.Machine.TreeLeaf
import ShrincsGolfCandidate.Match.Machine.TreeLeafPos
import ShrincsGolfCandidate.Match.Machine.SrAll
import ShrincsGolfCandidate.Match.Machine.USearch

/-! # Sign HT tree (`CODE_SG_ht_tree`): `HtTreeSpec3` and `HtTreeUSpec` -/

namespace ShrincsGolfCandidate.S2769.Machine.SgTree

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.S2769.Scheme.Fold (wireFoldLeafN)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.FieldRun ShrincsGolfCandidate.S2769.Machine.HtS ShrincsGolfCandidate.S2795.Machine.TreeT
open ShrincsGolfCandidate.S2769.Machine.SgLeaf

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Metadata table & leaf-to-heap-slot bijection -/

theorem meta_tree_tab : ∀ l < 4,
    roWords.getD (16 * l + 0) 0 = BitVec.ofNat 64 (htHeight l) ∧
    roWords.getD (16 * l + 1) 0 = BitVec.ofNat 64 (htN l) ∧
    roWords.getD (16 * l + 3) 0 = BitVec.ofNat 64 (htL l) ∧
    roWords.getD (16 * l + 4) 0 = BitVec.ofNat 64 (htW l) ∧
    roWords.getD (16 * l + 13) 0 = BitVec.ofNat 64 (htDeep l) := by decide

theorem grp_all4 {l g : Nat} (hl : l < 4) (hg : g < nGrps l) :
    grpLeaves l g = 4 ∧ htN l = 4 * nGrps l := by
  have h : htN l = 4 * nGrps l := by interval_cases l <;> decide
  refine ⟨?_, h⟩
  unfold grpLeaves; omega

def leafSlot (l lf : Nat) : Nat := 2 ^ (htHeight l - shallow l lf) + leafIdx l lf

theorem leafSlot_bd {l lf : Nat} (hl : l < 4) (hlf : lf < htN l) :
    tip0 l ≤ leafSlot l lf ∧ leafSlot l lf < 2 * tip0 l := by
  interval_cases l <;> simp only [leafSlot, shallow, leafIdx, tip0, htHeight, htDeep, htN] at * <;> split_ifs <;> omega

theorem leafSlot_inj {l a b : Nat} (hl : l < 4) (ha : a < htN l) (hb : b < htN l) (h : leafSlot l a = leafSlot l b) : a = b := by
  interval_cases l <;> simp only [leafSlot, shallow, leafIdx, htHeight, htDeep, htN] at * <;> split_ifs at h <;> omega

theorem tip_slot {l s : Nat} (hl : l < 4) (h1 : tip0 l ≤ s) (h2 : s < 2 * tip0 l) :
    ∃ lf < htN l, leafSlot l lf = s ∧
      ∀ tree tips j, msTipBlk (htCtx l tree tips) (htHeight l) s j = leafBlkW l tree lf j (tips.getD lf []) := by
  interval_cases l
  · -- l = 0: htN = 512, htDeep = 512, htHeight = 9
    have ht0 : tip0 0 = 512 := by decide
    rw [ht0] at h1 h2
    refine ⟨s - 512, by simp only [htN]; omega, by simp only [leafSlot, shallow, leafIdx, htHeight, htDeep]; split_ifs <;> omega, fun tree tips j => ?_⟩
    have hlg : s.log2 = 9 := (Nat.log2_eq_iff (by omega)).2 ⟨by omega, by omega⟩
    unfold msTipBlk htCtx leafBlkW; dsimp only
    rw [show htHeight 0 = 9 from rfl, hlg]
    have his : isLeafTip 0 (9 - 9) (s - 2 ^ 9) = true := by unfold isLeafTip; simp
    have hlf : leafAtIdx 0 (9 - 9) (s - 2 ^ 9) = s - 512 := by unfold leafAtIdx; simp
    rw [his, if_pos rfl, hlf]
  · -- l = 1: htN = 992, htDeep = 960, htHeight = 10
    have ht0 : tip0 1 = 992 := by decide
    rw [ht0] at h1 h2
    by_cases hs : s < 1024
    · refine ⟨s - 32, by simp only [htN]; omega, by simp only [leafSlot, shallow, leafIdx, htHeight, htDeep]; split_ifs <;> omega, fun tree tips j => ?_⟩
      have hlg : s.log2 = 9 := (Nat.log2_eq_iff (by omega)).2 ⟨by omega, by omega⟩
      unfold msTipBlk htCtx leafBlkW; dsimp only
      rw [show htHeight 1 = 10 from rfl, hlg]
      have his : isLeafTip 1 (10 - 9) (s - 2 ^ 9) = true := by
        unfold isLeafTip; rw [show htDeep 1 = 960 from rfl]; simp only [decide_eq_true_eq, show 10 - 9 = 1 by decide, show 2 ^ 9 = 512 by decide, show 960 / 2 = 480 by decide]
        right; exact ⟨trivial, by omega⟩
      have hlf : leafAtIdx 1 (10 - 9) (s - 2 ^ 9) = s - 32 := by
        unfold leafAtIdx; rw [show htDeep 1 = 960 from rfl]; simp only [show (10 - 9 = 0) = False by decide, ↓reduceIte, show 2 ^ 9 = 512 by decide, show 960 / 2 = 480 by decide]; omega
      rw [his, if_pos rfl, hlf]
    · refine ⟨s - 1024, by simp only [htN]; omega, by simp only [leafSlot, shallow, leafIdx, htHeight, htDeep]; split_ifs <;> omega, fun tree tips j => ?_⟩
      have hlg : s.log2 = 10 := (Nat.log2_eq_iff (by omega)).2 ⟨by omega, by omega⟩
      unfold msTipBlk htCtx leafBlkW; dsimp only
      rw [show htHeight 1 = 10 from rfl, hlg]
      have his : isLeafTip 1 (10 - 10) (s - 2 ^ 10) = true := by unfold isLeafTip; simp
      have hlf : leafAtIdx 1 (10 - 10) (s - 2 ^ 10) = s - 1024 := by unfold leafAtIdx; simp
      rw [his, if_pos rfl, hlf]
  · -- l = 2: htN = 512, htDeep = 512, htHeight = 9
    have ht0 : tip0 2 = 512 := by decide
    rw [ht0] at h1 h2
    refine ⟨s - 512, by simp only [htN]; omega, by simp only [leafSlot, shallow, leafIdx, htHeight, htDeep]; split_ifs <;> omega, fun tree tips j => ?_⟩
    have hlg : s.log2 = 9 := (Nat.log2_eq_iff (by omega)).2 ⟨by omega, by omega⟩
    unfold msTipBlk htCtx leafBlkW; dsimp only
    rw [show htHeight 2 = 9 from rfl, hlg]
    have his : isLeafTip 2 (9 - 9) (s - 2 ^ 9) = true := by unfold isLeafTip; simp
    have hlf : leafAtIdx 2 (9 - 9) (s - 2 ^ 9) = s - 512 := by unfold leafAtIdx; simp
    rw [his, if_pos rfl, hlf]
  · -- l = 3: htN = 412, htDeep = 312, htHeight = 9
    have ht0 : tip0 3 = 412 := by decide
    rw [ht0] at h1 h2
    by_cases hs : s < 512
    · refine ⟨s - 100, by simp only [htN]; omega, by simp only [leafSlot, shallow, leafIdx, htHeight, htDeep]; split_ifs <;> omega, fun tree tips j => ?_⟩
      have hlg : s.log2 = 8 := (Nat.log2_eq_iff (by omega)).2 ⟨by omega, by omega⟩
      unfold msTipBlk htCtx leafBlkW; dsimp only
      rw [show htHeight 3 = 9 from rfl, hlg]
      have his : isLeafTip 3 (9 - 8) (s - 2 ^ 8) = true := by
        unfold isLeafTip; rw [show htDeep 3 = 312 from rfl]; simp only [decide_eq_true_eq, show 9 - 8 = 1 by decide, show 2 ^ 8 = 256 by decide, show 312 / 2 = 156 by decide]
        right; exact ⟨trivial, by omega⟩
      have hlf : leafAtIdx 3 (9 - 8) (s - 2 ^ 8) = s - 100 := by
        unfold leafAtIdx; rw [show htDeep 3 = 312 from rfl]; simp only [show (9 - 8 = 0) = False by decide, ↓reduceIte, show 2 ^ 8 = 256 by decide, show 312 / 2 = 156 by decide]; omega
      rw [his, if_pos rfl, hlf]
    · refine ⟨s - 512, by simp only [htN]; omega, by simp only [leafSlot, shallow, leafIdx, htHeight, htDeep]; split_ifs <;> omega, fun tree tips j => ?_⟩
      have hlg : s.log2 = 9 := (Nat.log2_eq_iff (by omega)).2 ⟨by omega, by omega⟩
      unfold msTipBlk htCtx leafBlkW; dsimp only
      rw [show htHeight 3 = 9 from rfl, hlg]
      have his : isLeafTip 3 (9 - 9) (s - 2 ^ 9) = true := by unfold isLeafTip; simp
      have hlf : leafAtIdx 3 (9 - 9) (s - 2 ^ 9) = s - 512 := by unfold leafAtIdx; simp
      rw [his, if_pos rfl, hlf]

/-! ### Symbolic blocks of `CODE_SG_ht_tree` (50 insns) -/

private abbrev TR (k : Nat) : Word := SG_PC_ht_tree + BitVec.ofNat 64 (4 * k)
private abbrev trC (i n : Nat) : List (BitVec 32) := (CODE_SG_ht_tree.drop i).take n
shrincs_block trP := symRun { noAlias := true } (trC 2 10) (TR 2) 30
shrincs_block trMod := symRun {} (trC 12 2) (TR 12) 30
shrincs_block trCf := symRun {} (trC 14 5) (TR 14) 30
shrincs_block trLp := symRun {} (trC 20 2) (TR 20) 30
shrincs_block trPos := symRun {} (trC 23 9) (TR 23) 30
shrincs_block trSv := symRun {} (trC 32 1) (TR 32) 30
shrincs_block trLt := symRun {} (trC 33 7) (TR 33) 30
shrincs_block trInc := symRun {} (trC 41 3) (TR 41) 30
shrincs_block trMs := symRun {} (trC 44 3) (TR 44) 30
shrincs_block trE := symRun {} (trC 48 2) (TR 48) 30

private theorem tr_steps (k n : Nat) {cfg} {r : Result} (h : symRun cfg (trC k n) (TR k) 30 = some r)
    (hin : k + n ≤ CODE_SG_ht_tree.length) (s : MachineState) (hpc : s.pc = TR k) (ho : r.obligs s) :
    Steps signImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (CodeAt.sub codeAt_SG_ht_tree k n hin) s hpc ho

private def trClob : List Reg :=
  callerClob ++ [.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25]

private def trSaveEnd (saveBuf l : Nat) : Nat :=
  if saveBuf = 0 then 0 else saveBuf + 32 * htL l * htW l

private def leafM (l tree : Nat) (saveLf : Option Nat) (co : List Nat) (lf : Nat) :
    OracleComp HashSpec (List Node × List (List Node)) :=
  if saveLf == some lf then htLeafSaveAllM l tree lf co
  else do let ts ← htLeafTipsM l tree lf co; pure (ts, [])

private def grpM (seed : BitVec 128) (l tree : Nat) (saveLf : Option Nat) (g : Nat) :
    OracleComp HashSpec (List (List Node × List (List Node))) := do
  let co ← coefsM seed l tree g
  seqM (fun j => leafM l tree saveLf co (4 * g + j)) (grpLeaves l g) 0

private structure TrInv (F l tree saveBuf : Nat) (saveLf : Option Nat) (heap m tab : Word) (s : MachineState)
    (lf : Nat) (xs : List (List Node × List (List Node))) (t : MachineState) : Prop where
  pc : t.pc = if lf < htN l then TR 12 else TR 44
  r2 : t.getReg .x2 = BitVec.ofNat 64 F
  r3 : t.getReg .x3 = 0x1000#64
  r8 : t.getReg .x8 = BitVec.ofNat 64 l
  r9 : t.getReg .x9 = BitVec.ofNat 64 tree
  r18 : t.getReg .x18 = heap
  r19 : t.getReg .x19 = optR saveLf
  r20 : t.getReg .x20 = BitVec.ofNat 64 saveBuf
  r21 : t.getReg .x21 = m
  r22 : t.getReg .x22 = BitVec.ofNat 64 lf
  r23 : t.getReg .x23 = ADDR_COEF_A
  keep : RegsPreserved trClob s t
  sav : sgSaved2 F s t
  tabSlot : t.getMem (BitVec.ofNat 64 (F + 96)) = tab
  mem : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x40a0), (0x4100, 0x4228),
    (heap.toNat + 64 * tip0 l, heap.toNat + 128 * tip0 l), (saveBuf, trSaveEnd saveBuf l), (F - 160, F + 104)] s t
  len : xs.length = lf
  blks : ∀ i < lf, ∀ j < 8,
    t.getMem (heap + BitVec.ofNat 64 (64 * leafSlot l i + 8 * j)) = leafBlkW l tree i j (xs.getD i ([], [])).1
  saved : ∀ slf, saveLf = some slf → slf < lf → SavedAt t (BitVec.ofNat 64 saveBuf) l (xs.getD slf ([], [])).2

/-! ### Helper: memory preservation of metadata row and `SkSeedInMem` -/

private theorem meta_keep' {s t : MachineState} {l : Nat} {m : Word} {rs : List (Nat × Nat)}
    (hm : MetaAt s m l) (hmHi : m.toNat + 128 ≤ MEMORY_BYTES) (hmem : MemEqOutside rs s t)
    (hdisj : ∀ r ∈ rs, r.2 ≤ m.toNat ∨ m.toNat + 128 ≤ r.1) : MetaAt t m l := fun i hi => by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have h1 : (m + BitVec.ofNat 64 (8 * i)).toNat = m.toNat + 8 * i := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact (hmem _ fun r hr => by rw [h1]; rcases hdisj r hr with h | h <;> omega).trans (hm i hi)

private theorem seed_keep {s t : MachineState} {seed : BitVec 128} {rs : List (Nat × Nat)}
    (hs : SkSeedInMem s seed) (hmem : MemEqOutside rs s t)
    (hdisj : ∀ r ∈ rs, r.2 ≤ 16 ∨ 32 ≤ r.1) : SkSeedInMem t seed := by
  have h0 : t.getMem 16#64 = s.getMem 16#64 := hmem 16#64 fun r hr => by
    rw [show (16#64 : Word).toNat = 16 from rfl]; rcases hdisj r hr with h | h <;> omega
  have h1 : t.getMem 24#64 = s.getMem 24#64 := hmem 24#64 fun r hr => by
    rw [show (24#64 : Word).toNat = 24 from rfl]; rcases hdisj r hr with h | h <;> omega
  exact ⟨h0.trans hs.1, h1.trans hs.2⟩

/-! ### One leaf (`TR 20..43`, after `coefs` is in `ADDR_COEF_A`) -/

set_option maxHeartbeats 600000 in
private theorem tr_one_leaf {F l tree saveBuf : Nat} {saveLf : Option Nat} {heap m tab : Word} {cs : List Nat} {s : MachineState}
    (hl : l < 4) (hF8 : F % 8 = 0) (hFlo : 0x2000a0 ≤ F) (hFhi : F + 112 ≤ MEMORY_BYTES)
    (hm8 : m.toNat % 8 = 0) (hmLo : F + 112 ≤ m.toNat) (hmHi : m.toNat + 128 ≤ MEMORY_BYTES) (hm : MetaAt s m l)
    (hheap8 : heap.toNat % 32 = 0) (hheapLo : 0x5000 ≤ heap.toNat) (hheapHi : heap.toNat + 128 * tip0 l ≤ MS_STATE)
    (hsb : (saveLf = none ∧ saveBuf = 0) ∨
      (∃ slf, saveLf = some slf ∧ slf < htN l ∧ saveBuf % 32 = 0 ∧ 0x70000 ≤ saveBuf ∧
        saveBuf + 32 * htL l * htW l ≤ 0x90000 ∧
        (heap.toNat + 128 * tip0 l ≤ saveBuf ∨ saveBuf + 32 * htL l * htW l ≤ heap.toNat + 64 * tip0 l)))
    {lf : Nat} {xs : List (List Node × List (List Node))} {t : MachineState}
    (hlf : lf < htN l) (hpc : t.pc = TR 20) (hcs : CoefAt t ADDR_COEF_A cs)
    (I : TrInv F l tree saveBuf saveLf heap m tab s lf xs { t with pc := TR 12 }) :
    SimRun signImage t (leafM l tree saveLf cs lf)
      (if saveLf == some lf then 105040 else 41040) (fun u res k =>
      TrInv F l tree saveBuf saveLf heap m tab s (lf + 1) (xs ++ [res]) u ∧
      (lf + 1 < htN l → CoefAt u ADDR_COEF_A cs) ∧
      Cost k (if saveLf == some lf then 115040 else 48040) (htL l * (htW l - 1))) := by
  have hbd := TreeT.htL_bd hl
  have hN := TreeT.htN_bd hl
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hMS : MS_STATE = 0x110000 := rfl
  have hsb_bd : (saveBuf = 0 ∧ trSaveEnd saveBuf l = 0) ∨ (0x70000 ≤ saveBuf ∧ trSaveEnd saveBuf l ≤ 0x90000) := by
    rcases hsb with ⟨-, rfl⟩ | ⟨_, _, _, _, hlo, hhi, _⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · have hnz : saveBuf ≠ 0 := by omega
      exact Or.inr ⟨hlo, by simp only [trSaveEnd, if_neg hnz]; omega⟩
  have hmt := meta_tree_tab l hl
  have hmT : MetaAt t m l := meta_keep' hm hmHi I.mem (by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hsb_bd with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
  have r2_t : t.getReg .x2 = BitVec.ofNat 64 F := I.r2
  have r3_t : t.getReg .x3 = 0x1000#64 := I.r3
  have r8_t : t.getReg .x8 = BitVec.ofNat 64 l := I.r8
  have r9_t : t.getReg .x9 = BitVec.ofNat 64 tree := I.r9
  have r18_t : t.getReg .x18 = heap := I.r18
  have r19_t : t.getReg .x19 = optR saveLf := I.r19
  have r20_t : t.getReg .x20 = BitVec.ofNat 64 saveBuf := I.r20
  have r21_t : t.getReg .x21 = m := I.r21
  have r22_t : t.getReg .x22 = BitVec.ofNat 64 lf := I.r22
  have r23_t : t.getReg .x23 = ADDR_COEF_A := I.r23
  have hm_add : ∀ k < 16, accessValid (m + BitVec.ofNat 64 (8 * k)) 8 = true := fun k hk => by
    have hmEq : m = BitVec.ofNat 64 m.toNat := by apply BitVec.eq_of_toNat_eq; rw [bv_ofNat_toNat_of_lt (by omega)]
    have he : m + BitVec.ofNat 64 (8 * k) = BitVec.ofNat 64 (m.toNat + 8 * k) := by conv_lhs => rw [hmEq]; exact bv_ofNat_add ..
    rw [he]; exact accN0 (by omega) (by omega)
  -- 20..21 + call leaf_pos
  have sLp := tr_steps 20 2 trLp (by decide) t hpc (by ev [trLp.res, r21_t]; exact hm_add 13 (by decide))
  set t1 := trLp.res.toState t
  have rLp : RegsPreserved [.x10, .x11] t t1 := SymState.regsPreserved rfl t _
  have mLp : ∀ a, t1.getMem a = t.getMem a := SymState.memEq_of_nil rfl t _
  have hcallLP : CallAt signImage (TR 22) SG_PC_leaf_pos := ⟨0xbc4ff0ef#32, _, CodeAt.sub codeAt_SG_ht_tree 22 1 (by decide +kernel), rfl, by decide⟩
  obtain ⟨t2, sCLP, pCLP, raLP, rCLP, mCLP⟩ := call_step hcallLP t1 (by dsimp only [t1]; ev [trLp.res])
  have r02 : RegsPreserved [.x1, .x10, .x11] t t2 := rLp.trans rCLP (by decide) (by decide)
  have m02 : ∀ a, t2.getMem a = t.getMem a := fun a => (mCLP a).trans (mLp a)
  obtain ⟨t3, sLP, x10_3, x11_3, p3, rLP, mLP⟩ := leafPos_spec codeAt_SG_leaf_pos t2 pCLP l lf hl hlf
    ((rCLP .x10 (by decide)).trans (by dsimp only [t1]; ev [trLp.res, r22_t]))
    ((rCLP .x11 (by decide)).trans (by dsimp only [t1]; ev [trLp.res, r21_t]; exact (hmT 13 (by decide)).trans hmt.2.2.2.2))
  have r03 : RegsPreserved [.x1, .x5, .x10, .x11] t t3 := r02.trans rLP (by decide) (by decide)
  have m03 : ∀ a, t3.getMem a = t.getMem a := fun a => (mLP a (by simp)).trans (m02 a)
  -- 23..31: compute dst64 = heap + 64 * leafSlot l lf, branch on lf == saveLf
  have r18_3 : t3.getReg .x18 = heap := (r03 .x18 (by decide)).trans r18_t
  have r19_3 : t3.getReg .x19 = optR saveLf := (r03 .x19 (by decide)).trans r19_t
  have r21_3 : t3.getReg .x21 = m := (r03 .x21 (by decide)).trans r21_t
  have r22_3 : t3.getReg .x22 = BitVec.ofNat 64 lf := (r03 .x22 (by decide)).trans r22_t
  have sPos := tr_steps 23 9 trPos (by decide) t3 (by rw [p3, raLP]; decide) (by ev [trPos.res, r21_3]; simpa using hm_add 0 (by decide))
  set t4 := trPos.res.toState t3
  have rPos : RegsPreserved [.x5, .x6, .x13, .x17] t3 t4 := SymState.regsPreserved rfl t3 _
  have mPos : ∀ a, t4.getMem a = t3.getMem a := SymState.memEq_of_nil rfl t3 _
  have hm0 : t.getMem m = roWords.getD (16 * l + 0) 0 := by simpa using hmT 0 (by decide)
  have hH_val : t3.getMem m = BitVec.ofNat 64 (htHeight l) := (m03 m).trans (hm0.trans hmt.1)
  have hsh_le : shallow l lf ≤ 1 ∧ htHeight l ≤ 10 ∧ 1 ≤ htHeight l := by
    interval_cases l <;> simp only [shallow, htHeight, htDeep] <;> split_ifs <;> omega
  have hslot_bd := leafSlot_bd hl hlf
  have htip_bd : tip0 l ≤ 992 := by interval_cases l <;> decide
  set dst := heap.toNat + 64 * leafSlot l lf
  have hx17_4 : t4.getReg .x17 = BitVec.ofNat 64 dst := by
    dsimp only [t4]; ev [trPos.res, r18_3, r21_3, x10_3, x11_3, hH_val]
    have hsub : BitVec.ofNat 64 (htHeight l) - BitVec.ofNat 64 (shallow l lf) = BitVec.ofNat 64 (htHeight l - shallow l lf) :=
      bv_ofNat_sub (by omega) (by omega)
    have hpow : 2 ^ (htHeight l - shallow l lf) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) (by omega)
    have hsh1 : (1#64 : Word) <<< (BitVec.ofNat 64 (htHeight l - shallow l lf)).toNat = BitVec.ofNat 64 (2 ^ (htHeight l - shallow l lf)) := by
      rw [bv_ofNat_toNat_of_lt (by omega), show (1#64 : Word) = BitVec.ofNat 64 1 from rfl,
          bv_shl_ofNat_eq 1 _ (by omega) (by omega), Nat.one_mul]
    have hsh6 : BitVec.ofNat 64 (leafSlot l lf) <<< 6 = BitVec.ofNat 64 (64 * leafSlot l lf) := by
      rw [bv_shl_ofNat_eq (leafSlot l lf) 6 (by decide) (by omega)]; congr 1; omega
    have hheap_eq : heap = BitVec.ofNat 64 heap.toNat := by apply BitVec.eq_of_toNat_eq; rw [bv_ofNat_toNat_of_lt (by omega)]
    rw [hsub, show (BitVec.ofNat 64 (htHeight l - shallow l lf)).toNat % 64 = (BitVec.ofNat 64 (htHeight l - shallow l lf)).toNat by
      rw [bv_ofNat_toNat_of_lt (by omega)]; omega, hsh1, bv_ofNat_add]
    change heap + (BitVec.ofNat 64 (leafSlot l lf) <<< 6) = BitVec.ofNat 64 dst
    rw [hsh6]; conv_lhs => rw [hheap_eq]; exact bv_ofNat_add ..
  have hcmp : (BitVec.ofNat 64 lf == optR saveLf) = (saveLf == some lf) := by
    apply Bool.eq_iff_iff.2
    cases saveLf with
    | none =>
      simp only [optR, beq_iff_eq, reduceCtorEq, iff_false]
      intro e; have := congrArg BitVec.toNat e
      rw [bv_ofNat_toNat_of_lt (by omega), show (-1 : Word).toNat = 2 ^ 64 - 1 from rfl] at this; omega
    | some slf =>
      have hsl_lt : slf < htN l := by
        rcases hsb with ⟨h, _⟩ | ⟨_, h, hlt, _⟩
        · exact absurd h (by simp)
        · cases h; exact hlt
      simp only [optR, beq_iff_eq, Option.some.injEq]
      constructor
      · intro e; have := congrArg BitVec.toNat e
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact this.symm
      · rintro rfl; rfl
  -- Branch on saveLf == some lf: either 0 steps (skip idx 32) or 1 step (trSv at idx 32)
  have hbr : ∃ t5 k5, k5 ≤ 1 ∧ Steps signImage t4 k5 k5 t5 ∧ t5.pc = TR 33 ∧
      t5.getReg .x13 = (if saveLf == some lf then BitVec.ofNat 64 saveBuf else 0#64) ∧
      RegsPreserved [.x13] t4 t5 ∧ (∀ a, t5.getMem a = t4.getMem a) := by
    by_cases hhit : saveLf = some lf
    · have hp4 : t4.pc = TR 32 := by
        dsimp only [t4]; ev [trPos.res, r22_3, r19_3]
        have heq : BitVec.ofNat 64 lf = optR saveLf := by subst hhit; rfl
        rw [if_neg (by simp [heq])]
      have sSv := tr_steps 32 1 trSv (by decide) t4 hp4 trivial
      refine ⟨trSv.res.toState t4, 1, le_rfl, sSv, by ev [trSv.res], ?_, SymState.regsPreserved rfl t4 _, SymState.memEq_of_nil rfl t4 _⟩
      rw [if_pos (by simp [hhit])]; ev [trSv.res, (rPos .x20 (by decide)).trans ((r03 .x20 (by decide)).trans r20_t)]
    · have hne : BitVec.ofNat 64 lf ≠ optR saveLf := by
        intro e
        have h1 : (BitVec.ofNat 64 lf == optR saveLf) = true := beq_iff_eq.2 e
        rw [hcmp] at h1; exact hhit (beq_iff_eq.1 h1)
      have hp4 : t4.pc = TR 33 := by
        dsimp only [t4]; ev [trPos.res, r22_3, r19_3]; rw [if_pos (by simp [hne])]
      refine ⟨t4, 0, Nat.zero_le _, Steps.refl t4, hp4, ?_, fun _ _ => rfl, fun _ => rfl⟩
      rw [if_neg (by simp [hhit])]; dsimp only [t4]; ev [trPos.res]
  obtain ⟨t5, k5, hk5, s5, p5, x13_5, r5, m5⟩ := hbr
  -- 33..39 + call ht_leaf_tips
  have r05 : RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x13, .x17] t t5 :=
    ((r03.trans rPos (c := [.x1, .x5, .x6, .x10, .x11, .x13, .x17]) (by decide) (by decide)).trans r5 (fun _ h => h) (by decide))
  have m05 : ∀ a, t5.getMem a = t.getMem a := fun a => (m5 a).trans ((mPos a).trans (m03 a))
  have r21_5 : t5.getReg .x21 = m := (r05 .x21 (by decide)).trans r21_t
  have sLt := tr_steps 33 7 trLt (by decide) t5 p5 (by
    ev [trLt.res, r21_5]; exact ⟨by simpa using hm_add 4 (by decide), by simpa using hm_add 3 (by decide)⟩)
  set t6 := trLt.res.toState t5
  have rLt : RegsPreserved [.x10, .x11, .x12, .x14, .x15, .x16] t5 t6 := SymState.regsPreserved rfl t5 _
  have mLt : ∀ a, t6.getMem a = t5.getMem a := SymState.memEq_of_nil rfl t5 _
  have hcallLT : CallAt signImage (TR 40) SG_PC_ht_leaf_tips := ⟨0x2d5010ef#32, _, CodeAt.sub codeAt_SG_ht_tree 40 1 (by decide +kernel), rfl, by decide⟩
  obtain ⟨t7, sCLT, pCLT, raLT, rCLT, mCLT⟩ := call_step hcallLT t6 (by dsimp only [t6]; ev [trLt.res])
  have r07 : RegsPreserved callerClob t t7 :=
    ((r05.trans rLt (c := callerClob) (by decide) (by decide)).trans rCLT (fun _ h => h) (by decide))
  have m07 : ∀ a, t7.getMem a = t.getMem a := fun a => (mCLT a).trans ((mLt a).trans (m05 a))
  have hsp7 : StackOK t7 160 := by
    have h2 : (t7.getReg .x2).toNat = F := by rw [r07 .x2 (by decide), r2_t, bv_ofNat_toNat_of_lt (by omega)]
    exact ⟨by rw [h2]; exact hF8, by rw [h2]; omega, by rw [h2]; omega⟩
  have hcs7 : CoefAt t7 ADDR_COEF_A cs := TreeT.coef_keep (rs := []) (fun a _ => m07 a) hcs (Or.inl rfl) (by simp)
  have ha0 : t7.getReg .x10 = BitVec.ofNat 64 l := (rCLT .x10 (by decide)).trans (by dsimp only [t6]; ev [trLt.res, (r05 .x8 (by decide)).trans r8_t])
  have ha1 : t7.getReg .x11 = BitVec.ofNat 64 tree := (rCLT .x11 (by decide)).trans (by dsimp only [t6]; ev [trLt.res, (r05 .x9 (by decide)).trans r9_t])
  have ha2 : t7.getReg .x12 = BitVec.ofNat 64 lf := (rCLT .x12 (by decide)).trans (by dsimp only [t6]; ev [trLt.res, (r05 .x22 (by decide)).trans r22_t])
  have ha4 : t7.getReg .x14 = BitVec.ofNat 64 (htL l) := (rCLT .x14 (by decide)).trans (by
    dsimp only [t6]; ev [trLt.res, r21_5]; exact (m05 _).trans ((hmT 3 (by decide)).trans hmt.2.2.1))
  have ha5 : t7.getReg .x15 = BitVec.ofNat 64 (htW l - 1) := (rCLT .x15 (by decide)).trans (by
    dsimp only [t6]; ev [trLt.res, r21_5]
    rw [(m05 _).trans ((hmT 4 (by decide)).trans hmt.2.2.2.1)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), show (18446744073709551615#64 : Word).toNat = 2 ^ 64 - 1 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega)
  have ha6 : t7.getReg .x16 = ADDR_COEF_A := (rCLT .x16 (by decide)).trans (by dsimp only [t6]; ev [trLt.res, (r05 .x23 (by decide)).trans r23_t])
  have ha7 : t7.getReg .x17 = BitVec.ofNat 64 dst := (rCLT .x17 (by decide)).trans ((rLt .x17 (by decide)).trans ((r5 .x17 (by decide)).trans hx17_4))
  have sPre : Steps signImage t (2 + 1 + 7 + 9 + k5 + 7 + 1) (2 + 1 + 7 + 9 + k5 + 7 + 1) t7 :=
    ((((((sLp.trans sCLP).trans sLP).trans sPos).trans s5).trans sLt).trans sCLT).of_eq
      (by simp only [trLp.res, trPos.res, trLt.res]) (by simp only [trLp.res, trPos.res, trLt.res])
  -- Helper for the post-call epilogue 41..43 (shared between save and fast!)
  have post : ∀ (t8 : MachineState) (res : List Node × List (List Node)) (kLT : ExecCost),
      Ret t7 t8 callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (dst, dst + 64), (saveBuf, trSaveEnd saveBuf l), stk t7 160] →
      (∀ j < 8, t8.getMem (BitVec.ofNat 64 (dst + 8 * j)) = leafBlkW l tree lf j res.1) →
      (saveLf = some lf → SavedAt t8 (BitVec.ofNat 64 saveBuf) l res.2) →
      (∀ slf, saveLf = some slf → slf < lf → SavedAt t8 (BitVec.ofNat 64 saveBuf) l (xs.getD slf ([], [])).2) →
      ∃ t9, Steps signImage t8 3 3 t9 ∧
        TrInv F l tree saveBuf saveLf heap m tab s (lf + 1) (xs ++ [res]) t9 ∧
        (lf + 1 < htN l → CoefAt t9 ADDR_COEF_A cs) := fun t8 res _ hRet8 hBlk8 hSav8 hSavOld8 => by
    obtain ⟨p8, r8, m8⟩ := hRet8
    have ht7sp : (t7.getReg .x2).toNat = F := by rw [r07 .x2 (by decide), r2_t, bv_ofNat_toNat_of_lt (by omega)]
    have m08 : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (dst, dst + 64), (saveBuf, trSaveEnd saveBuf l), (F - 160, F)] t t8 := fun a ha => by
      rw [m8 a (by simp only [stk, ht7sp]; exact ha), m07]
    have r21_8 : t8.getReg .x21 = m := (r8 .x21 (by decide)).trans ((r07 .x21 (by decide)).trans r21_t)
    have r22_8 : t8.getReg .x22 = BitVec.ofNat 64 lf := (r8 .x22 (by decide)).trans ((r07 .x22 (by decide)).trans r22_t)
    have sInc := tr_steps 41 3 trInc (by decide) t8 (by rw [p8, raLT]; decide) (by ev [trInc.res, r21_8]; exact hm_add 1 (by decide))
    set t9 := trInc.res.toState t8
    have rInc : RegsPreserved [.x5, .x22] t8 t9 := SymState.regsPreserved rfl t8 _
    have mInc : ∀ a, t9.getMem a = t8.getMem a := SymState.memEq_of_nil rfl t8 _
    have r09 : RegsPreserved trClob t t9 := ((r07.trans r8 (c := trClob) (by decide) (by decide)).trans rInc (fun _ h => h) (by decide))
    have hm8_1 : t8.getMem (m + 8#64) = BitVec.ofNat 64 (htN l) :=
      (m08 (m + 8#64) (by
        have h1 : (m + 8#64).toNat = m.toNat + 8 := by rw [BitVec.toNat_add, show (8#64 : Word).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
        rng; rw [h1]; rcases hsb_bd with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)).trans ((hmT 1 (by decide)).trans hmt.2.1)
    have p9 : t9.pc = if lf + 1 < htN l then TR 12 else TR 44 := by
      dsimp only [t9]; ev [trInc.res, r21_8, r22_8, hm8_1]
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      by_cases hlt : lf + 1 < htN l <;> simp [hlt] <;> decide
    have r22_9 : t9.getReg .x22 = BitVec.ofNat 64 (lf + 1) := by dsimp only [t9]; ev [trInc.res, r22_8]
    refine ⟨t9, sInc, ⟨p9, (rInc .x2 (by decide)).trans ((r8 .x2 (by decide)).trans ((r07 .x2 (by decide)).trans r2_t)),
      (rInc .x3 (by decide)).trans ((r8 .x3 (by decide)).trans ((r07 .x3 (by decide)).trans r3_t)),
      (rInc .x8 (by decide)).trans ((r8 .x8 (by decide)).trans ((r07 .x8 (by decide)).trans r8_t)),
      (rInc .x9 (by decide)).trans ((r8 .x9 (by decide)).trans ((r07 .x9 (by decide)).trans r9_t)),
      (rInc .x18 (by decide)).trans ((r8 .x18 (by decide)).trans ((r07 .x18 (by decide)).trans r18_t)),
      (rInc .x19 (by decide)).trans ((r8 .x19 (by decide)).trans ((r07 .x19 (by decide)).trans r19_t)),
      (rInc .x20 (by decide)).trans ((r8 .x20 (by decide)).trans ((r07 .x20 (by decide)).trans r20_t)),
      (rInc .x21 (by decide)).trans r21_8, r22_9,
      (rInc .x23 (by decide)).trans ((r8 .x23 (by decide)).trans ((r07 .x23 (by decide)).trans r23_t)),
      I.keep.trans r09 (fun _ h => h) (fun _ h => h),
      fun i h2 hi => (mInc _).trans ((fr m08 (by omega) (by rng; rcases hsb_bd with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)).trans (I.sav i h2 hi)),
      (mInc _).trans ((fr m08 (by omega) (by rng; rcases hsb_bd with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)).trans I.tabSlot),
      fun a ha => by
        rngat ha
        exact (mInc a).trans ((m08 a (by rng; exact ⟨ha.1, ha.2.1, ha.2.2.1, by omega, ha.2.2.2.2.2.2.1, by omega⟩)).trans (I.mem a (by rng; exact ha))),
      by simp [I.len], fun i hi j hj => ?_, fun slf hsl hlt => ?_⟩, fun _ => ?_⟩
    · rw [getD_snoc _ _ _ _ (by simp [I.len]; omega), I.len]
      have hhe : heap + BitVec.ofNat 64 (64 * leafSlot l i + 8 * j) = BitVec.ofNat 64 (heap.toNat + 64 * leafSlot l i + 8 * j) := by
        have hheap_eq : heap = BitVec.ofNat 64 heap.toNat := by apply BitVec.eq_of_toNat_eq; rw [bv_ofNat_toNat_of_lt (by omega)]
        conv_lhs => rw [hheap_eq]
        rw [bv_ofNat_add]; congr 1; omega
      split_ifs with hlt
      · have hne_slot : leafSlot l i ≠ leafSlot l lf := fun e => by have := leafSlot_inj hl (by omega) hlf e; omega
        have hsi := leafSlot_bd hl (by omega : i < htN l)
        have hdisj_sb : heap.toNat + 64 * leafSlot l i + 8 * j < saveBuf ∨ trSaveEnd saveBuf l ≤ heap.toNat + 64 * leafSlot l i + 8 * j := by
          rcases hsb with ⟨-, rfl⟩ | ⟨_, _, _, _, _, _, hd⟩
          · simp only [trSaveEnd, ↓reduceIte]; omega
          · have hnz : saveBuf ≠ 0 := by omega
            simp only [trSaveEnd, if_neg hnz]
            rcases hd with h1 | h1 <;> omega
        rw [mInc, hhe, fr m08 (by omega) (by rng; exact ⟨by omega, by omega, by omega, by omega, hdisj_sb, by omega⟩), ← hhe]
        exact I.blks i hlt j hj
      · obtain rfl : i = lf := by omega
        rw [mInc, hhe]; exact hBlk8 j hj
    · rw [getD_snoc _ _ _ _ (by rw [I.len]; omega), I.len]
      split_ifs with hlt'
      · intro c hc st hst
        have h := hSavOld8 slf hsl hlt' c hc st hst
        exact ⟨(mInc _).trans h.1, (mInc _).trans h.2.1, (mInc _).trans h.2.2⟩
      · obtain rfl : slf = lf := by omega
        intro c hc st hst
        have h := hSav8 hsl c hc st hst
        exact ⟨(mInc _).trans h.1, (mInc _).trans h.2.1, (mInc _).trans h.2.2⟩
    · have hca : (ADDR_COEF_A : Word).toNat = 0x4100 := rfl
      exact TreeT.coef_keep (fun a ha => (mInc a).trans (m08 a ha)) hcs (Or.inl rfl) (by
        intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hsb_bd with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
  -- Split on saveLf == some lf
  by_cases hhit : saveLf = some lf
  · simp only [leafM, show (saveLf == some lf) = true by simp [hhit], ↓reduceIte]
    rcases hsb with ⟨h, _⟩ | ⟨slf, hEq, _, hsb8, hsbLo, hsbHi, hsbDisj⟩
    · rw [h] at hhit; cases hhit
    · have hdstDisj : dst + 64 ≤ saveBuf ∨ saveBuf + 32 * htL l * htW l ≤ dst := by
        rcases hsbDisj with h1 | h1 <;> [left; right] <;> omega
      have ha3 : t7.getReg .x13 = BitVec.ofNat 64 saveBuf :=
        (rCLT .x13 (by decide)).trans ((rLt .x13 (by decide)).trans (by rw [x13_5, if_pos (by simp [hhit])]))
      have runLT := sg_htLeafSaveAll_spec t7 pCLT l tree lf saveBuf dst cs ADDR_COEF_A hl hlf hsb8 hsbLo hsbHi
        (by omega) (by omega) (by omega) hdstDisj (Or.inl rfl) hcs7 hsp7 ((r07 .x3 (by decide)).trans r3_t) ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7
      refine TreeT.steps_run (m := 105000 + 3) sPre ?_ (by omega)
      refine runLT.then_steps_var (M := 3) ?_
      rintro t8 res kLT ⟨hRet8, _, hBlk8, hSav8, hcLT⟩ _
      have hnz : saveBuf ≠ 0 := by omega
      have hRet8' : Ret t7 t8 callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (dst, dst + 64), (saveBuf, trSaveEnd saveBuf l), stk t7 160] := by
        simpa only [trSaveEnd, if_neg hnz] using hRet8
      obtain ⟨t9, sInc, I9, hcs9⟩ := post t8 res kLT hRet8' hBlk8 (fun _ => hSav8) (fun slf' h1 h2 => by rw [hhit] at h1; cases h1; omega)
      exact ⟨3, 3, t9, le_rfl, sInc, I9, hcs9,
        HtS.cost_mono (HtS.cost_add (TreeT.cost_steps _ _) (HtS.cost_add hcLT (TreeT.cost_steps 3 3))) (by omega) (by omega)⟩
  · simp only [leafM, show (saveLf == some lf) = false by simp [hhit], Bool.false_eq_true, ↓reduceIte]
    have ha3 : t7.getReg .x13 = 0#64 :=
      (rCLT .x13 (by decide)).trans ((rLt .x13 (by decide)).trans (by rw [x13_5, if_neg (by simp [hhit])]))
    have runLT := sg_htLeafTips_spec t7 pCLT l tree lf dst cs ADDR_COEF_A hl hlf
      (by omega) (by omega) (by omega) (Or.inl rfl) hcs7 hsp7 ((r07 .x3 (by decide)).trans r3_t) ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7
    rw [show (do let ts ← htLeafTipsM l tree lf cs; pure (ts, ([] : List (List Node)))) = (fun ts => (ts, [])) <$> htLeafTipsM l tree lf cs from (map_eq_bind_pure_comp ..).symm]
    refine TreeT.steps_run (m := 41000 + 3) sPre ?_ (by omega)
    refine (runLT.map (fun ts => (ts, []))).then_steps_var (M := 3) ?_
    rintro t8 _ kLT ⟨ts, ⟨hRet8, _, hBlk8, hcLT⟩, rfl⟩ _
    have hRet8' : Ret t7 t8 callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (dst, dst + 64), (saveBuf, trSaveEnd saveBuf l), stk t7 160] :=
      ⟨hRet8.1, hRet8.2.1, fun a ha => hRet8.2.2 a (by rngat ha; rng; exact ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.2⟩)⟩
    have hSavOld8 : ∀ slf, saveLf = some slf → slf < lf → SavedAt t8 (BitVec.ofNat 64 saveBuf) l (xs.getD slf ([], [])).2 := fun slf hsl hlt c hc st hst => by
      rcases hsb with ⟨h, _⟩ | ⟨_, _, _, _, hsbLo, hsbHi, hsbDisj⟩
      · rw [h] at hsl; cases hsl
      · have hht : htW l * c + st + 1 ≤ htL l * htW l := by
          calc htW l * c + st + 1 ≤ htW l * c + htW l := by omega
            _ = htW l * (c + 1) := by rw [Nat.mul_add, Nat.mul_one]
            _ ≤ htW l * htL l := Nat.mul_le_mul_left _ (by omega)
            _ = htL l * htW l := Nat.mul_comm _ _
        have h32 : 32 * htL l * htW l = 32 * (htL l * htW l) := Nat.mul_assoc ..
        have ht7sp : (t7.getReg .x2).toNat = F := by rw [r07 .x2 (by decide), r2_t, bv_ofNat_toNat_of_lt (by omega)]
        have hdisj_dst : saveBuf + 32 * (htW l * c + st) + 24 ≤ dst ∨ dst + 64 ≤ saveBuf + 32 * (htW l * c + st) := by
          rcases hsbDisj with h1 | h1 <;> [right; left] <;> omega
        have hsav0 : NodeAt t (BitVec.ofNat 64 (saveBuf + 32 * (htW l * c + st))) (((xs.getD slf ([], [])).2.getD c []).getD st 0) := by
          have h := I.saved slf hsl hlt c hc st hst; rwa [bv_ofNat_add] at h
        rw [bv_ofNat_add]
        exact node_frame (rs := [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (dst, dst + 64), (F - 160, F)])
          (fun a ha => (hRet8.2.2 a (by simp only [stk, ht7sp]; exact ha)).trans (m07 a)) hsav0 (by omega) (by rng; exact ⟨by omega, by omega, by omega, by omega, by omega⟩)
    obtain ⟨t9, sInc, I9, hcs9⟩ := post t8 (ts, []) kLT hRet8' hBlk8 (fun h => absurd h hhit) hSavOld8
    exact ⟨3, 3, t9, le_rfl, sInc, I9, hcs9,
      HtS.cost_mono (HtS.cost_add (TreeT.cost_steps _ _) (HtS.cost_add hcLT (TreeT.cost_steps 3 3))) (by omega) (by omega)⟩

/-! ### One group of 4 leaves (`g < nGrps l`) -/

private def grpHasSave (saveLf : Option Nat) (g : Nat) : Bool :=
  match saveLf with | some slf => decide (slf / 4 = g) | none => false

private theorem tr_one_grp {F l tree saveBuf : Nat} {saveLf : Option Nat} {heap m tab : Word} {seed : BitVec 128} {s : MachineState}
    (hl : l < 4) (hF8 : F % 8 = 0) (hFlo : 0x2000a0 ≤ F) (hFhi : F + 112 ≤ MEMORY_BYTES)
    (hm8 : m.toNat % 8 = 0) (hmLo : F + 112 ≤ m.toNat) (hmHi : m.toNat + 128 ≤ MEMORY_BYTES) (hm : MetaAt s m l)
    (hseed : SkSeedInMem s seed)
    (hheap8 : heap.toNat % 32 = 0) (hheapLo : 0x5000 ≤ heap.toNat) (hheapHi : heap.toNat + 128 * tip0 l ≤ MS_STATE)
    (hsb : (saveLf = none ∧ saveBuf = 0) ∨
      (∃ slf, saveLf = some slf ∧ slf < htN l ∧ saveBuf % 32 = 0 ∧ 0x70000 ≤ saveBuf ∧
        saveBuf + 32 * htL l * htW l ≤ 0x90000 ∧
        (heap.toNat + 128 * tip0 l ≤ saveBuf ∨ saveBuf + 32 * htL l * htW l ≤ heap.toNat + 64 * tip0 l)))
    {g : Nat} {xs : List (List Node × List (List Node))} {t : MachineState}
    (hg : g < nGrps l) (I : TrInv F l tree saveBuf saveLf heap m tab s (4 * g) xs t) :
    SimRun signImage t (grpM seed l tree saveLf g)
      (196200 + if grpHasSave saveLf g then 64000 else 0) (fun u ys k =>
      ys.length = 4 ∧ TrInv F l tree saveBuf saveLf heap m tab s (4 * (g + 1)) (xs ++ ys) u ∧
      Cost k (224200 + if grpHasSave saveLf g then 67000 else 0) (4 * (htL l * (htW l - 1)) + 5)) := by
  have hbd := TreeT.htL_bd hl
  have hN := TreeT.htN_bd hl
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hMS : MS_STATE = 0x110000 := rfl
  obtain ⟨hgl4, hN4⟩ := grp_all4 hl hg
  have hsb_bd : (saveBuf = 0 ∧ trSaveEnd saveBuf l = 0) ∨ (0x70000 ≤ saveBuf ∧ trSaveEnd saveBuf l ≤ 0x90000) := by
    rcases hsb with ⟨-, rfl⟩ | ⟨_, _, _, _, hlo, hhi, _⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · have hnz : saveBuf ≠ 0 := by omega
      exact Or.inr ⟨hlo, by simp only [trSaveEnd, if_neg hnz]; omega⟩
  have hmT : MetaAt t m l := meta_keep' hm hmHi I.mem (by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hsb_bd with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
  have hseedT : SkSeedInMem t seed := seed_keep hseed I.mem (by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hsb_bd with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
  -- 12..13: (4*g) & 3 == 0 -> TR 14; 14..18 + call coefs -> TR 20
  have sMod0 := tr_steps 12 2 trMod (by decide) t (by rw [I.pc, if_pos (by omega)]) trivial
  set t1 := trMod.res.toState t
  have rMod0 : RegsPreserved [.x5] t t1 := SymState.regsPreserved rfl t _
  have mMod0 : ∀ a, t1.getMem a = t.getMem a := SymState.memEq_of_nil rfl t _
  have hp1 : t1.pc = TR 14 := by
    dsimp only [t1]; ev [trMod.res, I.r22]
    have h0 : (BitVec.ofNat 64 (4 * g) &&& 3#64) = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega), show (3#64 : Word).toNat = 2 ^ 2 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod, show (0#64 : Word).toNat = 0 from rfl]; omega
    rw [if_neg (by simp [h0])]
  have r21_1 : t1.getReg .x21 = m := (rMod0 .x21 (by decide)).trans I.r21
  have sCf := tr_steps 14 5 trCf (by decide) t1 hp1 (by
    ev [trCf.res, r21_1]
    have hmEq : m = BitVec.ofNat 64 m.toNat := by apply BitVec.eq_of_toNat_eq; rw [bv_ofNat_toNat_of_lt (by omega)]
    have he : m + 8#64 = BitVec.ofNat 64 (m.toNat + 8) := by conv_lhs => rw [hmEq, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl]; exact bv_ofNat_add ..
    rw [he]; exact accN0 (by omega) (by omega))
  set t2 := trCf.res.toState t1
  have rCf : RegsPreserved [.x10, .x11, .x12, .x13, .x14] t1 t2 := SymState.regsPreserved rfl t1 _
  have mCf : ∀ a, t2.getMem a = t1.getMem a := SymState.memEq_of_nil rfl t1 _
  have hcallCf : CallAt signImage (TR 19) SG_PC_coefs := ⟨0xe8dff0ef#32, _, CodeAt.sub codeAt_SG_ht_tree 19 1 (by decide +kernel), rfl, by decide⟩
  obtain ⟨t3, sCCf, pCCf, raCf, rCCf, mCCf⟩ := call_step hcallCf t2 (by dsimp only [t2]; ev [trCf.res])
  have r03 : RegsPreserved [.x1, .x5, .x10, .x11, .x12, .x13, .x14] t t3 :=
    ((rMod0.trans rCf (c := [.x1, .x5, .x10, .x11, .x12, .x13, .x14]) (by decide) (by decide)).trans rCCf (fun _ h => h) (by decide))
  have m03 : ∀ a, t3.getMem a = t.getMem a := fun a => (mCCf a).trans ((mCf a).trans (mMod0 a))
  have hsp3 : StackOK t3 80 := by
    have h2 : (t3.getReg .x2).toNat = F := by rw [r03 .x2 (by decide), I.r2, bv_ofNat_toNat_of_lt (by omega)]
    exact ⟨by rw [h2]; exact hF8, by rw [h2]; omega, by rw [h2]; omega⟩
  have hmt := meta_tree_tab l hl
  have hshr : BitVec.ofNat 64 (4 * g) >>> (2#64 : Word).toNat = BitVec.ofNat 64 g := by
    apply BitVec.eq_of_toNat_eq
    rw [show (2#64 : Word).toNat = 2 from rfl, BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.shiftRight_eq_div_pow]; omega
  have runCf := coefs_spec fieldSG t3 pCCf seed l tree g ADDR_COEF_A hl hg (Or.inl rfl) hsp3
    ((r03 .x3 (by decide)).trans I.r3) (seed_keep hseedT (rs := []) (fun a _ => m03 a) (by simp))
    ((rCCf .x10 (by decide)).trans (by dsimp only [t2]; ev [trCf.res, (rMod0 .x8 (by decide)).trans I.r8]))
    ((rCCf .x11 (by decide)).trans (by dsimp only [t2]; ev [trCf.res, (rMod0 .x9 (by decide)).trans I.r9]))
    ((rCCf .x12 (by decide)).trans (by dsimp only [t2]; ev [trCf.res, (rMod0 .x22 (by decide)).trans I.r22]; exact hshr))
    ((rCCf .x13 (by decide)).trans (by dsimp only [t2]; ev [trCf.res, r21_1]; exact (mMod0 _).trans ((hmT 1 (by decide)).trans hmt.2.1)))
    ((rCCf .x14 (by decide)).trans (by dsimp only [t2]; ev [trCf.res, (rMod0 .x23 (by decide)).trans I.r23]))
  unfold grpM; rw [hgl4]
  refine TreeT.steps_run (m := 32000 + (4 * 41042 + if grpHasSave saveLf g then 64000 else 0)) ((sMod0.trans sCf).trans sCCf) ?_ (by simp only [trMod.res, trCf.res]; split_ifs <;> omega)
  refine SimRun.bind_flat runCf ?_
  rintro t4 cs kCf ⟨⟨p4, r4, m4⟩, hcs4, -, hcCf⟩ _
  have ht3sp : (t3.getReg .x2).toNat = F := by rw [r03 .x2 (by decide), I.r2, bv_ofNat_toNat_of_lt (by omega)]
  have m04 : MemEqOutside [(0x1000, 0x1040), (0x4000, 0x40a0), (0x4100, 0x4228), (F - 80, F)] t t4 := fun a ha => by
    rw [m4 a (by simp only [stk, ht3sp, show (ADDR_COEF_A : Word).toNat = 0x4100 from rfl]; exact ha), m03]
  have r04 : RegsPreserved callerClob t t4 := r03.trans r4 (by decide) (fun _ h => h)
  have I4 : TrInv F l tree saveBuf saveLf heap m tab s (4 * g) xs { t4 with pc := TR 12 } := by
    refine ⟨by rw [if_pos (by omega)], (r04 .x2 (by decide)).trans I.r2, (r04 .x3 (by decide)).trans I.r3,
      (r04 .x8 (by decide)).trans I.r8, (r04 .x9 (by decide)).trans I.r9, (r04 .x18 (by decide)).trans I.r18,
      (r04 .x19 (by decide)).trans I.r19, (r04 .x20 (by decide)).trans I.r20, (r04 .x21 (by decide)).trans I.r21,
      (r04 .x22 (by decide)).trans I.r22, (r04 .x23 (by decide)).trans I.r23,
      I.keep.trans r04 (fun _ h => h) (by decide),
      fun i h2 hi => (fr m04 (by omega) (by rng; omega)).trans (I.sav i h2 hi),
      (fr m04 (by omega) (by rng; omega)).trans I.tabSlot,
      fun a ha => by rngat ha; exact (m04 a (by rng; exact ⟨by omega, ha.2.2.2.1, ha.2.2.2.2.1, by omega⟩)).trans (I.mem a (by rng; exact ha)),
      I.len, fun i hi j hj => ?_, fun slf hsl hlt c hc st hst => ?_⟩
    · have hsi := leafSlot_bd hl (by omega : i < htN l)
      have hhe : heap + BitVec.ofNat 64 (64 * leafSlot l i + 8 * j) = BitVec.ofNat 64 (heap.toNat + 64 * leafSlot l i + 8 * j) := by
        have hheap_eq : heap = BitVec.ofNat 64 heap.toNat := by apply BitVec.eq_of_toNat_eq; rw [bv_ofNat_toNat_of_lt (by omega)]
        conv_lhs => rw [hheap_eq]
        rw [bv_ofNat_add]; congr 1; omega
      have htip_bd : tip0 l ≤ 992 := by interval_cases l <;> decide
      change t4.getMem _ = _
      rw [hhe, fr m04 (by omega) (by rng; omega), ← hhe]; exact I.blks i hi j hj
    · rcases hsb with ⟨h, _⟩ | ⟨_, _, _, _, hsbLo, hsbHi, _⟩
      · rw [h] at hsl; cases hsl
      · have : htW l * c + st + 1 ≤ htL l * htW l := by
          calc htW l * c + st + 1 ≤ htW l * c + htW l := by omega
            _ = htW l * (c + 1) := by rw [Nat.mul_add, Nat.mul_one]
            _ ≤ htW l * htL l := Nat.mul_le_mul_left _ (by omega)
            _ = htL l * htW l := Nat.mul_comm _ _
        have h32 : 32 * htL l * htW l = 32 * (htL l * htW l) := Nat.mul_assoc ..
        rw [bv_ofNat_add]
        exact node_frame m04 (by simpa only [bv_ofNat_add] using I.saved slf hsl hlt c hc st hst) (by omega) (by rng; omega)
  -- Run 4 leaves: j = 0 (starts at TR 20), then j = 1, 2, 3 (each starts at TR 12, jumps to TR 20 via trMod in 2 steps)
  have oneL : ∀ j < 4, ∀ ys (u : MachineState), (if j = 0 then u.pc = TR 20 else u.pc = TR 12) →
      CoefAt u ADDR_COEF_A cs → TrInv F l tree saveBuf saveLf heap m tab s (4 * g + j) (xs ++ ys) { u with pc := TR 12 } →
      SimRun signImage u (leafM l tree saveLf cs (4 * g + j))
        (if saveLf == some (4 * g + j) then 105042 else 41042) (fun v res k =>
        TrInv F l tree saveBuf saveLf heap m tab s (4 * g + j + 1) ((xs ++ ys) ++ [res]) v ∧
        (4 * g + j + 1 < htN l → CoefAt v ADDR_COEF_A cs) ∧
        Cost k (if saveLf == some (4 * g + j) then 115042 else 48042) (htL l * (htW l - 1))) := fun j hj ys u hpu hcsu Iu => by
    by_cases hj0 : j = 0
    · rw [if_pos hj0] at hpu
      refine (tr_one_leaf hl hF8 hFlo hFhi hm8 hmLo hmHi hm hheap8 hheapLo hheapHi hsb (by omega) hpu hcsu Iu).conseq
        (by split_ifs <;> omega) (by rintro v res k ⟨h1, h2, h3⟩ _; exact ⟨h1, h2, HtS.cost_mono h3 (by split_ifs <;> omega) le_rfl⟩)
    · rw [if_neg hj0] at hpu
      have sM := tr_steps 12 2 trMod (by decide) u hpu trivial
      set u1 := trMod.res.toState u
      have rM : RegsPreserved [.x5] u u1 := SymState.regsPreserved rfl u _
      have mM : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
      have r22_u : u.getReg .x22 = BitVec.ofNat 64 (4 * g + j) := Iu.r22
      have hp1' : u1.pc = TR 20 := by
        dsimp only [u1]; ev [trMod.res, r22_u]
        have hne : (BitVec.ofNat 64 (4 * g + j) &&& 3#64) ≠ 0#64 := fun e => by
          have := congrArg BitVec.toNat e
          rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega), show (3#64 : Word).toNat = 2 ^ 2 - 1 from rfl,
              Nat.and_two_pow_sub_one_eq_mod, show (0#64 : Word).toNat = 0 from rfl] at this; omega
        rw [if_pos (by simp [hne])]
      have Iu1 : TrInv F l tree saveBuf saveLf heap m tab s (4 * g + j) (xs ++ ys) { u1 with pc := TR 12 } :=
        ⟨by rw [if_pos (by omega)], (rM .x2 (by decide)).trans Iu.r2, (rM .x3 (by decide)).trans Iu.r3,
         (rM .x8 (by decide)).trans Iu.r8, (rM .x9 (by decide)).trans Iu.r9, (rM .x18 (by decide)).trans Iu.r18,
         (rM .x19 (by decide)).trans Iu.r19, (rM .x20 (by decide)).trans Iu.r20, (rM .x21 (by decide)).trans Iu.r21,
         (rM .x22 (by decide)).trans Iu.r22, (rM .x23 (by decide)).trans Iu.r23,
         Iu.keep.trans rM (fun _ h => h) (by decide),
         fun i h2 hi => (mM _).trans (Iu.sav i h2 hi), (mM _).trans Iu.tabSlot,
         fun a ha => (mM a).trans (Iu.mem a ha), Iu.len,
         fun i hi j' hj' => (mM _).trans (Iu.blks i hi j' hj'),
         fun slf hsl hlt c hc st hst => by have h := Iu.saved slf hsl hlt c hc st hst; exact ⟨(mM _).trans h.1, (mM _).trans h.2.1, (mM _).trans h.2.2⟩⟩
      have run1 := tr_one_leaf hl hF8 hFlo hFhi hm8 hmLo hmHi hm hheap8 hheapLo hheapHi hsb (by omega) hp1'
        (TreeT.coef_keep (rs := []) (fun a _ => mM a) hcsu (Or.inl rfl) (by simp)) Iu1
      refine TreeT.steps_run (m := if saveLf == some (4 * g + j) then 105040 else 41040) sM
        (run1.conseq le_rfl ?_) (by simp only [trMod.res]; split_ifs <;> omega)
      rintro v res k ⟨h1, h2, h3⟩ _
      exact ⟨h1, h2, HtS.cost_mono (HtS.cost_add (TreeT.cost_steps _ _) h3) (by simp only [trMod.res]; split_ifs <;> omega) (by omega)⟩
  -- Unroll the 4 leaves cleanly: seqM f 4 0 = f 0 >>= fun y0 => f 1 >>= fun y1 => f 2 >>= fun y2 => f 3 >>= fun y3 => pure [y0, y1, y2, y3]
  have hUnroll : seqM (fun j => leafM l tree saveLf cs (4 * g + j)) 4 0 =
      leafM l tree saveLf cs (4 * g + 0) >>= fun y0 =>
      leafM l tree saveLf cs (4 * g + 1) >>= fun y1 =>
      leafM l tree saveLf cs (4 * g + 2) >>= fun y2 =>
      (fun y3 => [y0, y1, y2, y3]) <$> leafM l tree saveLf cs (4 * g + 3) := by
    simp only [seqM, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  rw [hUnroll]
  have hAtMost1 : (if saveLf == some (4 * g + 0) then 1 else 0) + (if saveLf == some (4 * g + 1) then 1 else 0) +
      (if saveLf == some (4 * g + 2) then 1 else 0) + (if saveLf == some (4 * g + 3) then 1 else 0) =
      if grpHasSave saveLf g then 1 else 0 := by
    cases saveLf with
    | none => simp [grpHasSave]
    | some slf =>
      simp only [grpHasSave, beq_iff_eq, Option.some.injEq, decide_eq_true_eq]
      by_cases h : slf / 4 = g
      · have hmod : slf = 4 * g + 0 ∨ slf = 4 * g + 1 ∨ slf = 4 * g + 2 ∨ slf = 4 * g + 3 := by omega
        rcases hmod with rfl | rfl | rfl | rfl <;> simp [h]
      · simp only [if_neg h, if_neg (show slf ≠ 4 * g + 0 by omega), if_neg (show slf ≠ 4 * g + 1 by omega),
          if_neg (show slf ≠ 4 * g + 2 by omega), if_neg (show slf ≠ 4 * g + 3 by omega)]
  have mkPc : ∀ {u : MachineState} {p : Word}, u.pc = p → { u with pc := p } = u := fun {u _} h => by cases u; cases h; rfl
  have r0 := oneL 0 (by decide) [] t4 (by rw [if_pos rfl, p4, raCf]; decide) hcs4 (by simpa using I4)
  refine (SimRun.bind_flat (m₂ := (if saveLf == some (4 * g + 1) then 105042 else 41042) +
    ((if saveLf == some (4 * g + 2) then 105042 else 41042) + (if saveLf == some (4 * g + 3) then 105042 else 41042)))
    r0 fun u0 y0 k0 ⟨I0, c0, hc0⟩ _ => ?_).conseq (by split_ifs at hAtMost1 ⊢ <;> omega) (fun _ _ _ h _ => h)
  have hu0 : u0.pc = TR 12 := by rw [I0.pc, if_pos (by omega)]
  have r1 := oneL 1 (by decide) [y0] u0 (by rw [if_neg (by decide)]; exact hu0) (c0 (by omega)) (by rw [mkPc hu0]; simpa [List.append_assoc] using I0)
  refine SimRun.bind_flat r1 fun u1 y1 k1 ⟨I1, c1, hc1⟩ _ => ?_
  have hu1 : u1.pc = TR 12 := by rw [I1.pc, if_pos (by omega)]
  have r2 := oneL 2 (by decide) [y0, y1] u1 (by rw [if_neg (by decide)]; exact hu1) (c1 (by omega)) (by rw [mkPc hu1]; simpa [List.append_assoc] using I1)
  refine SimRun.bind_flat r2 fun u2 y2 k2 ⟨I2, c2, hc2⟩ _ => ?_
  have hu2 : u2.pc = TR 12 := by rw [I2.pc, if_pos (by omega)]
  have r3 := oneL 3 (by decide) [y0, y1, y2] u2 (by rw [if_neg (by decide)]; exact hu2) (c2 (by omega)) (by rw [mkPc hu2]; simpa [List.append_assoc] using I2)
  refine (r3.map (fun y3 => [y0, y1, y2, y3])).conseq le_rfl ?_
  rintro u3 _ k3 ⟨y3, ⟨I3, -, hc3⟩, rfl⟩ _
  have hI3 : TrInv F l tree saveBuf saveLf heap m tab s (4 * (g + 1)) (xs ++ [y0, y1, y2, y3]) u3 := by
    simpa [show 4 * g + 3 + 1 = 4 * (g + 1) by omega, List.append_assoc] using I3
  refine ⟨rfl, hI3, ?_⟩
  refine HtS.cost_mono (HtS.cost_add (TreeT.cost_steps _ _) (HtS.cost_add hcCf (HtS.cost_add hc0 (HtS.cost_add hc1 (HtS.cost_add hc2 hc3))))) ?_ (by omega)
  have hmc : trMod.res.cycles + trCf.res.cycles + 1 ≤ 32 := by decide
  generalize trMod.res.cycles + trCf.res.cycles + 1 = cMC at hmc ⊢
  clear * - hmc hAtMost1; split_ifs at hAtMost1 ⊢ <;> omega

/-! ### Group loop (`seqM (grpM ...) k g`) -/

private def saveInTail (saveLf : Option Nat) (g : Nat) : Bool :=
  match saveLf with | some slf => decide (g ≤ slf / 4) | none => false

private theorem tr_grp_loop {F l tree saveBuf : Nat} {saveLf : Option Nat} {heap m tab : Word} {seed : BitVec 128} {s : MachineState}
    (hl : l < 4) (hF8 : F % 8 = 0) (hFlo : 0x2000a0 ≤ F) (hFhi : F + 112 ≤ MEMORY_BYTES)
    (hm8 : m.toNat % 8 = 0) (hmLo : F + 112 ≤ m.toNat) (hmHi : m.toNat + 128 ≤ MEMORY_BYTES) (hm : MetaAt s m l)
    (hseed : SkSeedInMem s seed)
    (hheap8 : heap.toNat % 32 = 0) (hheapLo : 0x5000 ≤ heap.toNat) (hheapHi : heap.toNat + 128 * tip0 l ≤ MS_STATE)
    (hsb : (saveLf = none ∧ saveBuf = 0) ∨
      (∃ slf, saveLf = some slf ∧ slf < htN l ∧ saveBuf % 32 = 0 ∧ 0x70000 ≤ saveBuf ∧
        saveBuf + 32 * htL l * htW l ≤ 0x90000 ∧
        (heap.toNat + 128 * tip0 l ≤ saveBuf ∨ saveBuf + 32 * htL l * htW l ≤ heap.toNat + 64 * tip0 l))) :
    ∀ k g (xs : List (List Node × List (List Node))) (t : MachineState), g + k ≤ nGrps l →
      TrInv F l tree saveBuf saveLf heap m tab s (4 * g) xs t →
      SimRun signImage t (seqM (grpM seed l tree saveLf) k g)
        (k * 196200 + if saveInTail saveLf g then 64000 else 0) (fun u gs k' =>
        TrInv F l tree saveBuf saveLf heap m tab s (4 * (g + k)) (xs ++ gs.flatten) u ∧
        Cost k' (k * 224200 + if saveInTail saveLf g then 67000 else 0) (k * (4 * (htL l * (htW l - 1)) + 5)))
  | 0, g, xs, t, _, I => by
    refine (SimRun.of_steps_val [] (Steps.refl t)).conseq (by omega) ?_
    rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
    exact ⟨by simpa using I, HtS.cost_mono (TreeT.cost_steps 0 0) (by omega) (by omega)⟩
  | k + 1, g, xs, t, hgk, I => by
    have hsplit : (if grpHasSave saveLf g then 1 else 0) + (if saveInTail saveLf (g + 1) then 1 else 0) =
        if saveInTail saveLf g then 1 else 0 := by
      cases saveLf with
      | none => simp [grpHasSave, saveInTail]
      | some slf =>
        simp only [grpHasSave, saveInTail, decide_eq_true_eq]
        by_cases h1 : slf / 4 = g <;> by_cases h2 : g + 1 ≤ slf / 4 <;> by_cases h3 : g ≤ slf / 4 <;> simp [h1, h2, h3] <;> omega
    have rG := tr_one_grp hl hF8 hFlo hFhi hm8 hmLo hmHi hm hseed hheap8 hheapLo hheapHi hsb (by omega) I
    unfold seqM
    refine (SimRun.bind_flat (m₂ := k * 196200 + if saveInTail saveLf (g + 1) then 64000 else 0) rG fun u ys k1 ⟨_, I1, hc1⟩ _ => ?_).conseq
      (by split_ifs at hsplit ⊢ <;> ring_nf <;> omega) (fun _ _ _ h _ => h)
    have ih := tr_grp_loop hl hF8 hFlo hFhi hm8 hmLo hmHi hm hseed hheap8 hheapLo hheapHi hsb k (g + 1) (xs ++ ys) u (by omega) I1
    rw [show (do let gs ← seqM (grpM seed l tree saveLf) k (g + 1); pure (ys :: gs)) =
        (fun gs => ys :: gs) <$> seqM (grpM seed l tree saveLf) k (g + 1) from (map_eq_bind_pure_comp ..).symm]
    refine (ih.map (fun gs => ys :: gs)).conseq le_rfl ?_
    rintro v _ k2 ⟨gs, ⟨I2, hc2⟩, rfl⟩ _
    refine ⟨by simpa [show g + (k + 1) = g + 1 + k by omega, List.flatten_cons, List.append_assoc] using I2,
      HtS.cost_mono (HtS.cost_add hc1 hc2) ?_ (by ring_nf; omega)⟩
    split_ifs at hsplit ⊢ <;> ring_nf <;> omega

/-! ### Common `CODE_SG_ht_tree` prefix up to `SG_PC_ms_search` (`TR 0..47`) -/

private theorem tr_to_ms {l tree saveBuf : Nat} {saveLf : Option Nat} {heap m tab : Word} {seed : BitVec 128} {s : MachineState}
    (hl : l < 4) (hpc : s.pc = SG_PC_ht_tree) (hgp : s.getReg .x3 = 0x1000#64)
    (hm : MetaAt s m l) (hm8 : m.toNat % 8 = 0) (hmLo : (s.getReg .x2).toNat ≤ m.toNat) (hmHi : m.toNat + 128 ≤ MEMORY_BYTES)
    (hseed : SkSeedInMem s seed)
    (hheap8 : heap.toNat % 32 = 0) (hheapLo : 0x5000 ≤ heap.toNat) (hheapHi : heap.toNat + 128 * tip0 l ≤ MS_STATE)
    (hsb : (saveLf = none ∧ saveBuf = 0) ∨
      (∃ slf, saveLf = some slf ∧ slf < htN l ∧ saveBuf % 32 = 0 ∧ 0x70000 ≤ saveBuf ∧
        saveBuf + 32 * htL l * htW l ≤ 0x90000 ∧
        (heap.toNat + 128 * tip0 l ≤ saveBuf ∨ saveBuf + 32 * htL l * htW l ≤ heap.toNat + 64 * tip0 l)))
    (hsp : StackMS s 272)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : s.getReg .x12 = heap) (ha3 : s.getReg .x13 = optR saveLf)
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 saveBuf) (ha5 : s.getReg .x15 = m) (ha6 : s.getReg .x16 = tab) :
    let F := (s.getReg .x2).toNat - 112
    SimRun signImage s (seqM (grpM seed l tree saveLf) (nGrps l) 0) (nGrps l * 196200 + 64100) (fun u gs c =>
      u.pc = SG_PC_ms_search ∧ u.getReg .x1 &&& ~~~1#64 = TR 48 ∧ u.getReg .x2 = BitVec.ofNat 64 F ∧
      u.getReg .x3 = 0x1000#64 ∧ u.getReg .x10 = tab ∧ u.getReg .x11 = heap ∧ u.getReg .x12 = BitVec.ofNat 64 tree ∧
      RegsPreserved trClob s u ∧ sgSaved2 F s u ∧
      MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x40a0), (0x4100, 0x4228),
        (heap.toNat + 64 * tip0 l, heap.toNat + 128 * tip0 l), (saveBuf, trSaveEnd saveBuf l), (F - 160, F + 104)] s u ∧
      TipInputsAt u heap (htCtx l tree (gs.flatten.map Prod.fst)) (htHeight l) l ∧
      (∀ slf, saveLf = some slf → SavedAt u (BitVec.ofNat 64 saveBuf) l (gs.flatten.getD slf ([], [])).2) ∧
      Cost c (nGrps l * 224200 + 67100) (nGrps l * (4 * (htL l * (htW l - 1)) + 5))) := by
  intro F
  have hbd := TreeT.htL_bd hl
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hMS : MS_STATE = 0x110000 := rfl
  have hTE : MS_TAB_END = 0xe10000 := rfl
  obtain ⟨sp8, splo, sphi⟩ := hsp
  have hF : (s.getReg .x2).toNat = F + 112 := by omega
  have hx2 : s.getReg .x2 = BitVec.ofNat 64 (F + 112) := by rw [← hF, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hF] at sp8 splo sphi hmLo
  -- Prologue: save+8 (14 steps) + trP (10 steps)
  obtain ⟨t0, s0, p0, u2, r0, sv0, m0⟩ := SgSave.pro_spec (CodeAt.sub codeAt_SG_ht_tree 0 2 (by decide +kernel)) 2 (by decide)
    0xf90#12 0x1b40#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide) s (hpc.trans (by decide)) F
    (SgSave.sp_sub 112 _ hx2 (by decide) (by decide) (by omega)) (by omega) (by omega)
  have m0' : MemEqOutside [(F, F + 88)] s t0 := SgSave.save_out (by omega) m0 88 (by decide)
  have r0' : RegsPreserved trClob s t0 := fun r hr => r0 r (by revert hr; cases r <;> decide) (by revert hr; cases r <;> decide)
  have s1 := tr_steps 2 10 trP (by decide) t0 (p0.trans (by decide)) (by ev [trP.res, u2]; exact accN0 (by omega) (by omega))
  set t1 := trP.res.toState t0
  have r1 : RegsPreserved [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23] t0 t1 := SymState.regsPreserved rfl t0 _
  have m1 : MemEqOutside [(F + 96, F + 104)] t0 t1 := memOne (by omega) fun a ha => by
    dsimp only [t1]; ev [trP.res, u2]; rw [if_neg (ha _ (by omega) (by omega))]
  have htab1 : t1.getMem (BitVec.ofNat 64 (F + 96)) = tab := by
    have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x2), 96#64⟩) (ws := trP.res.st.mem) rfl t0 (by simp)
    dsimp only [t1]; rw [Result.toState, SymState.toState_getMem]
    simp only [Addr.eval, E.eval, u2, show (96#64 : Word) = BitVec.ofNat 64 96 from rfl, bv_ofNat_add] at h
    exact h.trans ((r0 .x16 (by decide) (by decide)).trans ha6)
  have hNpos : 0 < htN l := by interval_cases l <;> decide
  have I0 : TrInv F l tree saveBuf saveLf heap m tab s 0 [] t1 :=
    ⟨by rw [if_pos hNpos]; dsimp only [t1]; ev [trP.res], (r1 .x2 (by decide)).trans u2,
     (r1 .x3 (by decide)).trans ((r0 .x3 (by decide) (by decide)).trans hgp),
     by dsimp only [t1]; ev [trP.res, r0 .x10 (by decide) (by decide), ha0],
     by dsimp only [t1]; ev [trP.res, r0 .x11 (by decide) (by decide), ha1],
     by dsimp only [t1]; ev [trP.res, r0 .x12 (by decide) (by decide), ha2],
     by dsimp only [t1]; ev [trP.res, r0 .x13 (by decide) (by decide), ha3],
     by dsimp only [t1]; ev [trP.res, r0 .x14 (by decide) (by decide), ha4],
     by dsimp only [t1]; ev [trP.res, r0 .x15 (by decide) (by decide), ha5],
     by dsimp only [t1]; ev [trP.res], by dsimp only [t1]; ev [trP.res],
     r0'.trans r1 (fun _ h => h) (by decide),
     fun i h2 hi => (fr m1 (by omega) (by rng; omega)).trans (sv0 i h2 hi), htab1,
     fun a ha => by rngat ha; rw [m1 a (by rng; omega), m0' a (by rng; omega)],
     rfl, fun _ h => absurd h (by omega), fun _ _ h => absurd h (by omega)⟩
  have loop := tr_grp_loop hl (by omega) (by omega) sphi hm8 hmLo hmHi hm hseed hheap8 hheapLo hheapHi hsb (nGrps l) 0 [] t1 (by omega) I0
  refine TreeT.steps_run (m := (nGrps l * 196200 + if saveInTail saveLf 0 then 64000 else 0) + 4) (s0.trans s1) ?_
    (by simp only [trP.res]; have hif : (if saveInTail saveLf 0 = true then 64000 else 0) ≤ 64000 := by split_ifs <;> omega
        omega)
  refine loop.then_steps_var (M := 4) ?_
  rintro t2 gs kG ⟨I2, hcG⟩ _
  rw [List.nil_append, Nat.zero_add] at I2
  have hN4 : htN l = 4 * nGrps l := (grp_all4 hl (by interval_cases l <;> decide : 0 < nGrps l)).2
  have sMs := tr_steps 44 3 trMs (by decide) t2 (by rw [I2.pc, if_neg (by omega)]) (by ev [trMs.res, I2.r2]; exact accN0 (by omega) (by omega))
  set t3 := trMs.res.toState t2
  have rMs : RegsPreserved [.x10, .x11, .x12] t2 t3 := SymState.regsPreserved rfl t2 _
  have mMs : ∀ a, t3.getMem a = t2.getMem a := SymState.memEq_of_nil rfl t2 _
  have hcallMS : CallAt signImage (TR 47) SG_PC_ms_search := ⟨0xb98ff0ef#32, _, CodeAt.sub codeAt_SG_ht_tree 47 1 (by decide +kernel), rfl, by decide⟩
  obtain ⟨t4, sCMS, pCMS, raMS, rCMS, mCMS⟩ := call_step hcallMS t3 (by dsimp only [t3]; ev [trMs.res])
  have r24 : RegsPreserved [.x1, .x10, .x11, .x12] t2 t4 := rMs.trans rCMS (by decide) (by decide)
  have m24 : ∀ a, t4.getMem a = t2.getMem a := fun a => (mCMS a).trans (mMs a)
  refine ⟨4, 4, t4, le_rfl, (sMs.trans sCMS).of_eq (by simp only [trMs.res]) (by simp only [trMs.res]), pCMS, raMS,
    (r24 .x2 (by decide)).trans I2.r2, (r24 .x3 (by decide)).trans I2.r3,
    (rCMS .x10 (by decide)).trans (by dsimp only [t3]; ev [trMs.res, I2.r2, I2.tabSlot]),
    (rCMS .x11 (by decide)).trans (by dsimp only [t3]; ev [trMs.res, I2.r18]),
    (rCMS .x12 (by decide)).trans (by dsimp only [t3]; ev [trMs.res, I2.r9]),
    I2.keep.trans r24 (fun _ h => h) (by decide),
    fun i h2 hi => (m24 _).trans (I2.sav i h2 hi),
    fun a ha => (m24 a).trans (I2.mem a ha), ?_, ?_,
    HtS.cost_mono (HtS.cost_add (TreeT.cost_steps _ _) (HtS.cost_add hcG (TreeT.cost_steps 4 4))) (by
      have h1 : trP.res.cycles = 10 := rfl
      have h2 : (if saveInTail saveLf 0 = true then 67000 else 0) ≤ 67000 := by split_ifs <;> omega
      clear * - h1 h2; omega) (by omega)⟩
  · -- TipInputsAt
    intro i hi1 hi2
    rw [if_pos hl]
    obtain ⟨lf, hlf, hslot, hblkEq⟩ := tip_slot hl hi1 hi2
    intro j hj
    rw [hblkEq, m24, ← hslot]
    have hget : (gs.flatten.map Prod.fst).getD lf [] = (gs.flatten.getD lf ([], [])).1 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]; cases gs.flatten[lf]? <;> rfl
    rw [hget]; exact I2.blks lf (by omega) j hj
  · -- SavedAt
    intro slf hsl
    have hsl_lt : slf < htN l := by
      rcases hsb with ⟨h, _⟩ | ⟨_, hEq, hlt, _⟩
      · rw [h] at hsl; cases hsl
      · rw [hEq] at hsl; cases hsl; exact hlt
    intro c hc st hst
    have h := I2.saved slf hsl (by omega) c hc st hst
    exact ⟨(m24 _).trans h.1, (m24 _).trans h.2.1, (m24 _).trans h.2.2⟩

/-! ### Top-level `HtTreeSpec3` and `HtTreeUSpec` -/

private theorem htTreeS_eq (seed : BitVec 128) (l tree : Nat) :
    htTreeS searchP seed l tree =
      seqM (grpM seed l tree none) (nGrps l) 0 >>= fun gs =>
        (fun t => (⟨gs.flatten.map Prod.fst, t⟩ : TreeOut)) <$> searchP (htCtx l tree (gs.flatten.map Prod.fst)) (htShape l) (htHeight l) := by
  unfold htTreeS htLeavesM grpM leafM
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]

private theorem htTreeU_eq (seed : BitVec 128) (l tree saveLf tr lf cr : Nat) :
    htTreeU fullUP seed l tree saveLf tr lf cr =
      seqM (grpM seed l tree (some saveLf)) (nGrps l) 0 >>= fun gs =>
        (fun t => (⟨gs.flatten.map Prod.fst, (gs.flatten.getD saveLf ([], [])).2, t⟩ : TreeU)) <$>
          fullUP (upCtx (htCtx l tree (gs.flatten.map Prod.fst)) (htHeight l) (l + 1) tr lf) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l) := by
  unfold htTreeU htLeavesM grpM leafM
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]

private theorem tr_num3 :
    nGrps 3 * 224200 + 67100 + (msCyc 3 + 15) ≤ trCyc 3 + msCyc 3 ∧
    nGrps 3 * 196200 + 64100 + (msCyc 3 + (htShape 3).hard + 15) ≤ trCyc 3 + msCyc 3 + trBl 3 ∧
    nGrps 3 * (4 * (htL 3 * (htW 3 - 1)) + 5) + ((htShape 3).hard + 0) ≤ trBl 3 := by decide

private theorem tr_numU (l : Nat) (hl : l < 3) :
    nGrps l * 224200 + 67100 + (msCyc l + PC * mTop l + 15) ≤ trCyc l + msCyc l + PC * mTop l ∧
    nGrps l * 196200 + 64100 + (msCyc l + PC * mTop l + (mTop l + (htShape l).hard) + 15) ≤ trCyc l + msCyc l + PC * mTop l + (trBl l + mTop l) ∧
    nGrps l * (4 * (htL l * (htW l - 1)) + 5) + ((mTop l + (htShape l).hard) + 0) ≤ trBl l + mTop l := by
  interval_cases l <;> decide

/-- **`HtTreeSpec3` for `signImage` (`CODE_SG_ht_tree`, layer 3)**. -/
theorem htTree3_spec : HtTreeSpec3 signImage SG_PC_ht_tree := by
  intro s seed l tree heap m tab hpc hgp hl htr hheap hm hm8 hmLo hmHi htab htab8 htabLo htabHi hseed hsp ha0 ha1 ha2 ha3 ha4 ha5 ha6
  subst hl
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hMS : MS_STATE = 0x110000 := rfl
  have hTE : MS_TAB_END = 0xe10000 := rfl
  have hheap_bd : heap.toNat % 32 = 0 ∧ 0x5000 ≤ heap.toNat ∧ heap.toNat + 128 * tip0 3 ≤ MS_STATE := by
    rcases hheap with rfl | rfl <;> decide
  obtain ⟨sp8, splo, sphi⟩ := hsp
  set F := (s.getReg .x2).toNat - 112
  have hF : (s.getReg .x2).toNat = F + 112 := by omega
  have hx2 : s.getReg .x2 = BitVec.ofNat 64 (F + 112) := by rw [← hF, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have pre := tr_to_ms (l := 3) (tree := tree) (saveBuf := 0) (saveLf := none) (heap := heap) (m := m) (tab := tab) (seed := seed)
    (by decide) hpc hgp hm hm8 hmLo hmHi hseed hheap_bd.1 hheap_bd.2.1 hheap_bd.2.2 (Or.inl ⟨rfl, rfl⟩)
    ⟨sp8, splo, sphi⟩ ha0 ha1 ha2 ha3 ha4 ha5 ha6
  dsimp only at pre
  rw [htTreeS_eq]
  refine (SimRun.bind_flat (m₂ := msCyc 3 + (htShape 3).hard + 15) pre fun t4 gs kG ⟨p4, ra4, r2_4, r3_4, r10_4, r11_4, r12_4, rKeep, sav4, m4, hTips, _, hcG⟩ _ => ?_).conseq
    tr_num3.2.1 (fun _ _ _ h _ => h)
  have ht4sp : (t4.getReg .x2).toNat = F := by rw [r2_4, bv_ofNat_toNat_of_lt (by omega)]
  have htab4 : MsTabAt t4 tab 3 := fun i hi => by
    have htb : msWordsLen 3 = 80 ∧ msTabBytes 3 = 640 := by decide
    have h1 : (tab + BitVec.ofNat 64 (8 * i)).toNat = tab.toNat + 8 * i := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact (m4 _ (by rng; rw [h1]; simp only [trSaveEnd, ↓reduceIte]; omega)).trans (htab i hi)
  have hMs := Sr.TopE.ms_spec_sign t4 (htCtx 3 tree (gs.flatten.map Prod.fst)) (htShape 3) (htHeight 3) 3 tree tab heap
    p4 r3_4 (.ht 3 tree _ (by decide) htr) rfl htab4 htab8 (by rw [ht4sp]; omega) htabHi
    hheap_bd.1 hheap_bd.2.1 hheap_bd.2.2 hTips ⟨by rw [ht4sp]; omega, by rw [ht4sp]; omega, by rw [ht4sp]; omega⟩ r10_4 r11_4 r12_4
  refine (hMs.map (fun t => (⟨gs.flatten.map Prod.fst, t⟩ : TreeOut))).then_steps_var (M := 15) ?_
  rintro t5 _ kM ⟨r, ⟨⟨p5, r5, m5⟩, hcM, hres⟩, rfl⟩ _
  have sE := tr_steps 48 2 trE (by decide) t5 (p5.trans ra4) trivial
  set t6 := trE.res.toState t5
  have rE : RegsPreserved [.x5] t5 t6 := SymState.regsPreserved rfl t5 _
  have mE : ∀ a, t6.getMem a = t5.getMem a := SymState.memEq_of_nil rfl t5 _
  have m46 : MemEqOutside [(0x1000, 0x1060), (heap.toNat + 64, heap.toNat + 64 * tip0 3), (MS_STATE, MS_TAB_END), (F - 144, F)] t4 t6 := fun a ha => by
    rw [mE, m5 a (by simp only [stk, ht4sp]; exact ha)]
  have r2_5 : t5.getReg .x2 = BitVec.ofNat 64 F := (r5 .x2 (by decide)).trans r2_4
  have t6_5 : t6.getReg .x5 = BitVec.ofNat 64 (F + 112) := by dsimp only [t6]; ev [trE.res, r2_5]
  obtain ⟨w, sR, pR, rR, mR, rArgs⟩ := sgRestore2_spec (s := s) (t := t6) (F := F) (N := 112)
    (by dsimp only [t6]; ev [trE.res]) (by omega) (by omega) (by decide) ((rE .x2 (by decide)).trans r2_5) t6_5 hx2
    (fun i h2 hi => (fr m46 (by omega) (by rng; omega)).trans (sav4 i h2 hi))
    ((rKeep.trans r5 (fun _ h => h) (by decide)).trans rE (fun _ h => h) (by decide))
  refine ⟨15, 15, w, le_rfl, (sE.trans sR).of_eq (by simp only [trE.res]) (by simp only [trE.res]),
    ⟨pR, rR, fun a ha => by
      rngat ha
      have hstk := ha.2.2.2.2.2.2.2; simp only [stk, hF] at hstk
      rw [mR, m46 a (by rng; exact ⟨ha.1, by omega, ha.2.2.2.2.2.2.1, by omega⟩),
          m4 a (by rng; exact ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, by omega, by simp only [trSaveEnd, ↓reduceIte]; omega, by omega⟩)]⟩,
    HtS.cost_mono (HtS.cost_add hcG (HtS.cost_add hcM (TreeT.cost_steps 15 15))) tr_num3.1 tr_num3.2.2, ?_⟩
  cases r with
  | none => exact (rArgs .x10 (by decide)).trans ((rE .x10 (by decide)).trans hres)
  | some p =>
    refine ⟨(rArgs .x10 (by decide)).trans ((rE .x10 (by decide)).trans hres.1), ?_⟩
    exact ⟨hres.2.fit,
      (by have hm : ∀ a, w.getMem a = t5.getMem a := fun a => (mR a).trans (mE a)
          clear *- hm hres
          have go : ∀ vt idx, VTAt t5 heap vt idx → VTAt w heap vt idx := by
            intro vt; induction vt with
            | low v n => intro idx ⟨⟨h0, h8, h16⟩, h24⟩; exact ⟨⟨(hm _).trans h0, (hm _).trans h8, (hm _).trans h16⟩, (hm _).trans h24⟩
            | up v x y ihx ihy => intro idx ⟨⟨h0, h8, h16⟩, hx, hy⟩; exact ⟨⟨(hm _).trans h0, (hm _).trans h8, (hm _).trans h16⟩, ihx _ hx, ihy _ hy⟩
          exact go _ 2 hres.2.left),
      (by have hm : ∀ a, w.getMem a = t5.getMem a := fun a => (mR a).trans (mE a)
          clear *- hm hres
          have go : ∀ vt idx, VTAt t5 heap vt idx → VTAt w heap vt idx := by
            intro vt; induction vt with
            | low v n => intro idx ⟨⟨h0, h8, h16⟩, h24⟩; exact ⟨⟨(hm _).trans h0, (hm _).trans h8, (hm _).trans h16⟩, (hm _).trans h24⟩
            | up v x y ihx ihy => intro idx ⟨⟨h0, h8, h16⟩, hx, hy⟩; exact ⟨⟨(hm _).trans h0, (hm _).trans h8, (hm _).trans h16⟩, ihx _ hx, ihy _ hy⟩
          exact go _ 3 hres.2.right)⟩

/-- **`HtTreeUSpec` for `signImage` (`CODE_SG_ht_tree`, layers 0..2)**. -/
theorem htTreeU_spec (hU : MsUSpec) : HtTreeUSpec := by
  intro s seed l tree saveLf tr lf cr saveBuf m mu tab hpc hgp hl htr hslf htrUp hlfUp hcr hub hup hm hm8 hmLo hmHi htab htab8 htabLo htabHi hseed hsb8 hsbLo hsbHi hsp ha0 ha1 ha2 ha3 ha4 ha5 ha6
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hMS : MS_STATE = 0x110000 := rfl
  have hTE : MS_TAB_END = 0xe10000 := rfl
  have hnz : saveBuf.toNat ≠ 0 := by omega
  have hheap_bd : ADDR_HT_HEAP_2757.toNat % 32 = 0 ∧ 0x5000 ≤ ADDR_HT_HEAP_2757.toNat ∧
      ADDR_HT_HEAP_2757.toNat + 128 * tip0 l ≤ MS_STATE ∧ 0x90000 ≤ ADDR_HT_HEAP_2757.toNat + 64 * tip0 l := by
    interval_cases l <;> decide
  obtain ⟨sp8, splo, sphi⟩ := hsp
  set F := (s.getReg .x2).toNat - 112
  have hF : (s.getReg .x2).toNat = F + 112 := by omega
  have hx2 : s.getReg .x2 = BitVec.ofNat 64 (F + 112) := by rw [← hF, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hsb_eq : BitVec.ofNat 64 saveBuf.toNat = saveBuf := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have pre := tr_to_ms (l := l) (tree := tree) (saveBuf := saveBuf.toNat) (saveLf := some saveLf) (heap := ADDR_HT_HEAP_2757) (m := m) (tab := tab) (seed := seed)
    (by omega) hpc hgp hm hm8 hmLo hmHi hseed hheap_bd.1 hheap_bd.2.1 hheap_bd.2.2.1
    (Or.inr ⟨saveLf, rfl, hslf, hsb8, hsbLo, hsbHi, Or.inr (by omega)⟩)
    ⟨sp8, by omega, sphi⟩ ha0 ha1 ha2 ha3 (by rw [hsb_eq]; exact ha4) ha5 ha6
  dsimp only at pre
  rw [htTreeU_eq]
  refine (SimRun.bind_flat (m₂ := msCyc l + PC * mTop l + (mTop l + (htShape l).hard) + 15) pre fun t4 gs kG ⟨p4, ra4, r2_4, r3_4, r10_4, r11_4, r12_4, rKeep, sav4, m4, hTips, hSav4, hcG⟩ _ => ?_).conseq
    (tr_numU l hl).2.1 (fun _ _ _ h _ => h)
  have ht4sp : (t4.getReg .x2).toNat = F := by rw [r2_4, bv_ofNat_toNat_of_lt (by omega)]
  have hse : trSaveEnd saveBuf.toNat l = saveBuf.toNat + 32 * htL l * htW l := if_neg hnz
  have htab4 : MsTabAt t4 tab l := fun i hi => by
    have htb : msWordsLen l ≤ 88 ∧ 8 * msWordsLen l = msTabBytes l := by interval_cases l <;> decide
    have h1 : (tab + BitVec.ofNat 64 (8 * i)).toNat = tab.toNat + 8 * i := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact (m4 _ (by rng; rw [h1, hse]; omega)).trans (htab i hi)
  have hub4 : UBAt t4 l tr lf cr mu := by
    have hm_ub : ∀ o < 0xb8, t4.getMem (ubA o) = s.getMem (ubA o) := fun o ho =>
      m4 _ (by unfold ubA ADDR_UB; rng; rw [bv_ofNat_toNat_of_lt (by omega), hse]; omega)
    exact ⟨(hm_ub 0 (by decide)).trans hub.hdr, (hm_ub 8 (by decide)).trans hub.tree,
      (hm_ub 48 (by decide)).trans hub.z0, (hm_ub 56 (by decide)).trans hub.z1,
      (hm_ub 96 (by decide)).trans hub.carry, (hm_ub 104 (by decide)).trans hub.row,
      (hm_ub 112 (by decide)).trans hub.offers, (hm_ub 120 (by decide)).trans hub.refused,
      (hm_ub 144 (by decide)).trans hub.state⟩
  have hup4 : UpAt t4 l mu := by
    refine ⟨meta_keep' hup.row hup.hi m4 (by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      have hlo := hup.lo
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try rw [hse]) <;> omega),
      hup.al, by rw [ht4sp]; have := hup.lo; omega, hup.hi, fun k hk x hx => ?_⟩
    have hdp_bd : 0x10000 ≤ dpA (l + 1) ∧ dpA (l + 1) + 8192 * 11 + 512 + 8 * htV (l + 1) < 0x40000 := by
      interval_cases l <;> decide
    have hdp_lt : dpA (l + 1) + 8192 * k + 512 + 8 * x < 0x40000 := by
      have : 8192 * k ≤ 8192 * 11 := Nat.mul_le_mul_left _ hk
      omega
    exact (m4 _ (by rng; rw [bv_ofNat_toNat_of_lt (by omega), hse]; omega)).trans (hup.dp k hk x hx)
  have hMs := hU t4 l tree tr lf cr (gs.flatten.map Prod.fst) mu tab ADDR_HT_HEAP_2757
    p4 r3_4 hl htr htrUp hlfUp hcr hub4 hup4 htab4 htab8 (by rw [ht4sp]; omega) htabHi
    hheap_bd.1 hheap_bd.2.1 hheap_bd.2.2.1 hTips
    ⟨by rw [ht4sp]; omega, by rw [ht4sp]; omega, by rw [ht4sp]; omega⟩ r10_4 r11_4 r12_4
  refine (hMs.map (fun t => (⟨gs.flatten.map Prod.fst, (gs.flatten.getD saveLf ([], [])).2, t⟩ : TreeU))).then_steps_var (M := 15) ?_
  rintro t5 _ kM ⟨r, ⟨⟨p5, r5, m5⟩, hcM, hres⟩, rfl⟩ _
  have sE := tr_steps 48 2 trE (by decide) t5 (p5.trans ra4) trivial
  set t6 := trE.res.toState t5
  have rE : RegsPreserved [.x5] t5 t6 := SymState.regsPreserved rfl t5 _
  have mE : ∀ a, t6.getMem a = t5.getMem a := SymState.memEq_of_nil rfl t5 _
  have m46 : MemEqOutside (uMem ++ [(ADDR_HT_HEAP_2757.toNat + 64, ADDR_HT_HEAP_2757.toNat + 64 * tip0 l), (MS_STATE, MS_TAB_END), (F - 192, F)]) t4 t6 := fun a ha => by
    rw [mE, m5 a (by simp only [stk, ht4sp]; exact ha)]
  have r2_5 : t5.getReg .x2 = BitVec.ofNat 64 F := (r5 .x2 (by decide)).trans r2_4
  have t6_5 : t6.getReg .x5 = BitVec.ofNat 64 (F + 112) := by dsimp only [t6]; ev [trE.res, r2_5]
  obtain ⟨w, sR, pR, rR, mR, rArgs⟩ := sgRestore2_spec (s := s) (t := t6) (F := F) (N := 112)
    (by dsimp only [t6]; ev [trE.res]) (by omega) (by omega) (by decide) ((rE .x2 (by decide)).trans r2_5) t6_5 hx2
    (fun i h2 hi => (fr m46 (by omega) (by simp only [uMem, ADDR_UB, List.cons_append, List.nil_append]; rng; omega)).trans (sav4 i h2 hi))
    ((rKeep.trans r5 (fun _ h => h) (by decide)).trans rE (fun _ h => h) (by decide))
  refine ⟨15, 15, w, le_rfl, (sE.trans sR).of_eq (by simp only [trE.res]) (by simp only [trE.res]),
    ⟨pR, rR, fun a ha => by
      simp only [uMem, List.cons_append, List.nil_append] at ha
      rngat ha
      have hstk := ha.2.2.2.2.2.2.2.2.2.2; simp only [stk, hF] at hstk
      rw [mR, m46 a (by simp only [uMem, List.cons_append, List.nil_append]; rng; exact ⟨ha.1, ha.2.1, ha.2.2.1, by omega, ha.2.2.2.2.2.2.2.2.2.1, by omega⟩),
          m4 a (by rng; exact ⟨ha.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1, by omega, by rw [hse]; exact ha.2.2.2.2.2.2.2.1, by omega⟩)]⟩,
    HtS.cost_mono (HtS.cost_add hcG (HtS.cost_add hcM (TreeT.cost_steps 15 15))) (tr_numU l hl).1 (tr_numU l hl).2.2, ?_, ?_⟩
  · -- SavedAt w saveBuf l
    have hbd := TreeT.htL_bd (by omega : l < 4)
    intro c hc st hst
    have hlt : htW l * c + st + 1 ≤ htL l * htW l := by
      calc htW l * c + st + 1 ≤ htW l * c + htW l := by omega
        _ = htW l * (c + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ htW l * htL l := Nat.mul_le_mul_left _ (by omega)
        _ = htL l * htW l := Nat.mul_comm _ _
    have h32 : 32 * htL l * htW l = 32 * (htL l * htW l) := Nat.mul_assoc ..
    have hsav := hSav4 saveLf rfl c hc st hst
    rw [hsb_eq] at hsav
    have haddr : saveBuf + BitVec.ofNat 64 (32 * (htW l * c + st)) = BitVec.ofNat 64 (saveBuf.toNat + 32 * (htW l * c + st)) := by
      conv_lhs => rw [← hsb_eq]
      exact bv_ofNat_add ..
    have hheapD : ADDR_HT_HEAP_2757.toNat = 0xd0000 := rfl
    rw [haddr] at hsav ⊢
    exact node_frame (rs := uMem ++ [(ADDR_HT_HEAP_2757.toNat + 64, ADDR_HT_HEAP_2757.toNat + 64 * tip0 l), (MS_STATE, MS_TAB_END), (F - 192, F)])
      (fun a ha => (mR a).trans (m46 a ha)) hsav (by omega)
      (by simp only [uMem, ADDR_UB, List.cons_append, List.nil_append]; rng; omega)
  · cases r with
    | none => exact (rArgs .x10 (by decide)).trans ((rE .x10 (by decide)).trans hres)
    | some pa =>
      have hm : ∀ a, w.getMem a = t5.getMem a := fun a => (mR a).trans (mE a)
      refine ⟨(rArgs .x10 (by decide)).trans ((rE .x10 (by decide)).trans hres.1), ?_, fun c hc => (hm _).trans (hres.2.2 c hc)⟩
      exact ⟨hres.2.1.fit,
        (by clear *- hm hres
            have go : ∀ vt idx, VTAt t5 ADDR_HT_HEAP_2757 vt idx → VTAt w ADDR_HT_HEAP_2757 vt idx := by
              intro vt; induction vt with
              | low v n => intro idx ⟨⟨h0, h8, h16⟩, h24⟩; exact ⟨⟨(hm _).trans h0, (hm _).trans h8, (hm _).trans h16⟩, (hm _).trans h24⟩
              | up v x y ihx ihy => intro idx ⟨⟨h0, h8, h16⟩, hx, hy⟩; exact ⟨⟨(hm _).trans h0, (hm _).trans h8, (hm _).trans h16⟩, ihx _ hx, ihy _ hy⟩
            exact go _ 2 hres.2.1.left),
        (by clear *- hm hres
            have go : ∀ vt idx, VTAt t5 ADDR_HT_HEAP_2757 vt idx → VTAt w ADDR_HT_HEAP_2757 vt idx := by
              intro vt; induction vt with
              | low v n => intro idx ⟨⟨h0, h8, h16⟩, h24⟩; exact ⟨⟨(hm _).trans h0, (hm _).trans h8, (hm _).trans h16⟩, (hm _).trans h24⟩
              | up v x y ihx ihy => intro idx ⟨⟨h0, h8, h16⟩, hx, hy⟩; exact ⟨⟨(hm _).trans h0, (hm _).trans h8, (hm _).trans h16⟩, ihx _ hx, ihy _ hy⟩
            exact go _ 3 hres.2.1.right)⟩

end ShrincsGolfCandidate.S2769.Machine.SgTree
