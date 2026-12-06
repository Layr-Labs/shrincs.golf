import ShrincsGolfCandidate.F5_2871.Machine.Base

/-!
# F5_2871 RV64IM Keygen Refinement Proof (`KeygenProof.lean`)

Proves exact query-for-query bisimulation between `Riscv.execute keygenImage CYCLE_LIMIT
(initialState submission .keygen sk)` and `keygenIdeal sk`, establishing:
- `keygen_output`: `(evalWithAnswerFn h (submission.run .keygen sk)).output = some (keygenF h sk)`
- `keygen_compressions`: `(evalWithAnswerFn h (submission.run .keygen sk)).compressions = KEYGEN_COMPS` (`355,071`)
- `keygen_calls`: `Spec.hashCalls h (submission.run .keygen sk) = KEYGEN_CALLS` (`353,791`)
- `keygen_bounded`: `AllQueriesBounded (submission.run .keygen sk)`
- `keygen_termination`: `(evalWithAnswerFn h (Riscv.execute ...)).exit = .success`.
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.KeygenProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec BigOperators
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.Spec
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base

set_option maxRecDepth 8000
set_option exponentiation.threshold 4096
set_option linter.unusedSimpArgs false

/-! ### Section 1: Monadic Ideal Computation Matching `keygenImage` -/

def kgWotsEndsFrom (skSeed : Node) (lf : Nat) :
    Nat → Nat → (Fin 20 → NodeC) → OracleComp HashSpec (Fin 20 → NodeC)
  | 0, _, acc => pure acc
  | rem + 1, c, acc => do
    let prfAns ← qQuery (reqPrfWots 3 lf c 0#64 skSeed)
    let endC ← chainIdealC (w0WotsStep 3 lf c 0) 0#64 32 0 (loNodeC prfAns) 68
    kgWotsEndsFrom skSeed lf rem (c + 1) (fun j => if j.val = c then endC else acc j)

def kgLeafIdeal (skSeed : Node) (lf : Nat) : OracleComp HashSpec NodeM := do
  let ends ← kgWotsEndsFrom skSeed lf 20 0 (fun _ => zeroNodeC)
  let ans ← qQuery (reqWotsCompress 20 (by decide) 3 lf 0#64 ends)
  pure (loNodeM ans)

def kgSubtreeIdeal (skSeed : Node) : Nat → Nat → OracleComp HashSpec NodeM
  | 0, p => kgLeafIdeal skSeed p
  | k + 1, p => do
    let l ← kgSubtreeIdeal skSeed k (2 * p)
    let r ← kgSubtreeIdeal skSeed k (2 * p + 1)
    let ans ← qQuery (reqXmssNode 3 (k + 1) p 0#64 l r)
    pure (loNodeM ans)

def keygenIdeal (sk : SecretKey) : OracleComp HashSpec PublicKey := do
  let root ← kgSubtreeIdeal (skSeedOf sk) 8 0
  pure (packNode16 (packNodeM root))

theorem evalWithAnswerFn_kgWotsEndsFrom (h : Hash) (skSeed : Node) (lf : Nat) :
    ∀ (rem c : Nat) (acc : Fin 20 → NodeC) (j : Fin 20),
      evalWithAnswerFn h (kgWotsEndsFrom skSeed lf rem c acc) j =
        if c ≤ j.val ∧ j.val < c + rem then
          wotsChainF h ⟨3, by decide⟩ lf j.val 0#64 0 (loNodeC (h (reqPrfWots 3 lf j.val 0#64 skSeed))) 68
        else acc j := by
  intro rem
  induction rem with
  | zero =>
    intro c acc j
    simp [kgWotsEndsFrom]
  | succ r ih =>
    intro c acc j
    simp only [kgWotsEndsFrom, evalWithAnswerFn_bind, evalWithAnswerFn_qQuery]
    rw [ih (c + 1) _ j]
    rw [evalWithAnswerFn_chainIdealC_wots h ⟨3, by decide⟩ lf c 0#64 0 68 (by decide)]
    by_cases hcj : j.val = c
    · have h1 : ¬ (c + 1 ≤ j.val ∧ j.val < c + 1 + r) := by omega
      have h2 : c ≤ j.val ∧ j.val < c + (r + 1) := by omega
      rw [if_neg h1, if_pos h2, if_pos hcj, hcj]
    · by_cases h1 : c + 1 ≤ j.val ∧ j.val < c + 1 + r
      · have h2 : c ≤ j.val ∧ j.val < c + (r + 1) := by omega
        rw [if_pos h1, if_pos h2]
      · have h2 : ¬ (c ≤ j.val ∧ j.val < c + (r + 1)) := by omega
        rw [if_neg h1, if_neg h2, if_neg hcj]

theorem evalWithAnswerFn_kgLeafIdeal (h : Hash) (skSeed : Node) (lf : Nat) :
    evalWithAnswerFn h (kgLeafIdeal skSeed lf) = wotsLeafF h skSeed ⟨3, by decide⟩ 0#64 lf := by
  unfold kgLeafIdeal wotsLeafF
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_qQuery, evalWithAnswerFn_pure]
  have hends : evalWithAnswerFn h (kgWotsEndsFrom skSeed lf 20 0 (fun _ => zeroNodeC)) =
      fun c : Fin 20 => wotsChainF h ⟨3, by decide⟩ lf c.val 0#64 0
        (loNodeC (h (reqPrfWots 3 lf c.val 0#64 skSeed))) 68 := by
    funext j
    simpa [j.isLt] using evalWithAnswerFn_kgWotsEndsFrom h skSeed lf 20 0 (fun _ => zeroNodeC) j
  rw [hends]; rfl

theorem evalWithAnswerFn_kgSubtreeIdeal (h : Hash) (skSeed : Node) :
    ∀ (k p : Nat),
      evalWithAnswerFn h (kgSubtreeIdeal skSeed k p) = xmssNodeMF h skSeed ⟨3, by decide⟩ 0#64 k p := by
  intro k
  induction k with
  | zero => intro p; exact evalWithAnswerFn_kgLeafIdeal h skSeed p
  | succ k ih =>
    intro p
    simp only [kgSubtreeIdeal, xmssNodeMF, evalWithAnswerFn_bind, evalWithAnswerFn_qQuery,
      evalWithAnswerFn_pure, ih]

theorem evalWithAnswerFn_keygenIdeal (h : Hash) (sk : SecretKey) :
    evalWithAnswerFn h (keygenIdeal sk) = keygenF h sk := by
  simp [keygenIdeal, keygenF, evalWithAnswerFn_kgSubtreeIdeal]

theorem kgWotsEndsFrom_bounded (skSeed : Node) (lf : Nat) :
    ∀ (rem c : Nat) (acc : Fin 20 → NodeC), AllQueriesBounded (kgWotsEndsFrom skSeed lf rem c acc) := by
  intro rem
  induction rem with
  | zero => intro _ _; exact trivial
  | succ r ih =>
    intro c acc
    unfold kgWotsEndsFrom
    exact allQueriesBounded_bind
      (by exact ⟨by simp [reqPrfWots, qBlock1, Query.blocks], fun _ => trivial⟩)
      fun ans => allQueriesBounded_bind (chainIdealC_bounded _ _ _ _ _ _) fun _ => ih (c + 1) _

theorem kgLeafIdeal_bounded (skSeed : Node) (lf : Nat) :
    AllQueriesBounded (kgLeafIdeal skSeed lf) :=
  allQueriesBounded_bind (kgWotsEndsFrom_bounded skSeed lf 20 0 _) fun _ =>
    ⟨by simp [reqWotsCompress, qBlock6, Query.blocks], fun _ => trivial⟩

theorem kgSubtreeIdeal_bounded (skSeed : Node) :
    ∀ k p, AllQueriesBounded (kgSubtreeIdeal skSeed k p) := by
  intro k
  induction k with
  | zero => intro p; exact kgLeafIdeal_bounded skSeed p
  | succ k ih =>
    intro p
    exact allQueriesBounded_bind (ih (2 * p)) fun _ =>
      allQueriesBounded_bind (ih (2 * p + 1)) fun _ =>
        ⟨by simp [reqXmssNode, qBlock1, Query.blocks], fun _ => trivial⟩

theorem keygenIdeal_bounded (sk : SecretKey) : AllQueriesBounded (keygenIdeal sk) :=
  allQueriesBounded_bind (kgSubtreeIdeal_bounded (skSeedOf sk) 8 0) fun _ => trivial

/-! ### Section 2: Symbolic Execution of Straight-Line Blocks of `KG_CODE_start` -/

private def kgBlkInit : List (BitVec 32) := KG_CODE_start.take 2
private def kgBlkWotsInit : List (BitVec 32) := (KG_CODE_start.drop 2).take 4
private def kgBlkPrfPre : List (BitVec 32) := (KG_CODE_start.drop 6).take 13
private def kgBlkChainSetup : List (BitVec 32) := (KG_CODE_start.drop 21).take 5
private def kgBlkWotsPost : List (BitVec 32) := (KG_CODE_start.drop 27).take 12
private def kgBlkCompPre : List (BitVec 32) := (KG_CODE_start.drop 39).take 5
private def kgBlkCompMid : List (BitVec 32) := (KG_CODE_start.drop 45).take 2
private def kgBlkStackCheck : List (BitVec 32) := (KG_CODE_start.drop 48).take 4
private def kgBlkStackPush : List (BitVec 32) := (KG_CODE_start.drop 52).take 3
private def kgBlkMergePre : List (BitVec 32) := (KG_CODE_start.drop 64).take 9
private def kgBlkMergePost : List (BitVec 32) := (KG_CODE_start.drop 75).take 1
private def kgBlkLeafNext : List (BitVec 32) := (KG_CODE_start.drop 55).take 2
private def kgBlkEp : List (BitVec 32) := (KG_CODE_start.drop 57).take 6

shrincs_block kgSymInit := symRun {} kgBlkInit 0x1000#64 4
shrincs_block kgSymWotsInit := symRun {} kgBlkWotsInit 0x1000#64 12
shrincs_block kgSymPrfPre := symRun { noAlias := true } kgBlkPrfPre 0x1000#64 24
shrincs_block kgSymChainSetup := symRun {} kgBlkChainSetup 0x1000#64 12
shrincs_block kgSymWotsPost := symRun {} kgBlkWotsPost 0x1000#64 20
shrincs_block kgSymCompPre := symRun {} kgBlkCompPre 0x1000#64 12
shrincs_block kgSymCompMid := symRun {} kgBlkCompMid 0x1000#64 4
shrincs_block kgSymStackCheck := symRun {} kgBlkStackCheck 0x1000#64 8
shrincs_block kgSymStackPush := symRun {} kgBlkStackPush 0x1000#64 12
shrincs_block kgSymMergePre := symRun {} kgBlkMergePre 0x1000#64 20
shrincs_block kgSymMergePost := symRun {} kgBlkMergePost 0x1000#64 4
shrincs_block kgSymLeafNext := symRun {} kgBlkLeafNext 0x1000#64 4
shrincs_block kgSymEp := symRun {} kgBlkEp 0x1000#64 10

private theorem kgIndepInit : allPcIndep kgBlkInit = true := rfl
private theorem kgIndepWotsInit : allPcIndep kgBlkWotsInit = true := rfl
private theorem kgIndepPrfPre : allPcIndep kgBlkPrfPre = true := rfl
private theorem kgIndepChainSetup : allPcIndep kgBlkChainSetup = true := rfl
private theorem kgIndepWotsPost : allPcIndep kgBlkWotsPost = true := rfl
private theorem kgIndepCompPre : allPcIndep kgBlkCompPre = true := rfl
private theorem kgIndepCompMid : allPcIndep kgBlkCompMid = true := rfl
private theorem kgIndepStackCheck : allPcIndep kgBlkStackCheck = true := rfl
private theorem kgIndepStackPush : allPcIndep kgBlkStackPush = true := rfl
private theorem kgIndepMergePre : allPcIndep kgBlkMergePre = true := rfl
private theorem kgIndepMergePost : allPcIndep kgBlkMergePost = true := rfl
private theorem kgIndepLeafNext : allPcIndep kgBlkLeafNext = true := rfl
private theorem kgIndepEp : allPcIndep kgBlkEp = true := rfl

private theorem kgMemNilInit : kgSymInit.res.st.mem = [] := rfl
private theorem kgMemNilChainSetup : kgSymChainSetup.res.st.mem = [] := rfl
private theorem kgMemNilCompMid : kgSymCompMid.res.st.mem = [] := rfl
private theorem kgMemNilStackCheck : kgSymStackCheck.res.st.mem = [] := rfl
private theorem kgMemNilMergePre : kgSymMergePre.res.st.mem = [] := rfl
private theorem kgMemNilMergePost : kgSymMergePost.res.st.mem = [] := rfl
private theorem kgMemNilLeafNext : kgSymLeafNext.res.st.mem = [] := rfl

private def kgWorkRange : List (Nat × Nat) := [(0x1000, 0x1060), (0x1600, 0x1780)]

/-- Memory invariant on `WBUF` during the `c = 0..20` WOTS chain loop for leaf `lf`: word `0`,
the `c` finished slots (words `1..2c`) and the never-written tail (words `41..46`, zero). -/
private def WbufInv (s : MachineState) (lf c : Nat) (hc : c ≤ 20) (acc : Fin 20 → NodeC) : Prop :=
  s.getMem ADDR_WBUF = w0WotsCompress 3 lf 0#64 ∧
  ∀ j : Fin 48, 0 < j.val → (j.val < 1 + 2 * c ∨ (41 ≤ j.val ∧ j.val < 47)) →
    s.getMem (ADDR_WBUF + BitVec.ofNat 64 (8 * j.val)) =
      if h : j.val < 1 + 2 * c then
        let idx : Fin 20 := ⟨(j.val - 1) / 2, by omega⟩
        if (j.val - 1) % 2 = 0 then (wotsSlotWords (acc idx)).1
        else (wotsSlotWords (acc idx)).2
      else 0#64

/-- `WBUF` words `41..46` (`0x1748..0x1778`): never written by keygen, zero from `initialState`. -/
private def WbufTailZero (s : MachineState) : Prop :=
  ∀ j : Nat, 41 ≤ j → j < 47 → s.getMem (ADDR_WBUF + BitVec.ofNat 64 (8 * j)) = 0#64

private theorem wbuf_word_toNat (j : Nat) (hj : j < 48) :
    (ADDR_WBUF + BitVec.ofNat 64 (8 * j)).toNat = 0x1600 + 8 * j := by
  simp only [ADDR_WBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem wbufTailZero_of_eq {s t : MachineState} (h : WbufTailZero s)
    (hm : ∀ a : Word, 0x1748 ≤ a.toNat → a.toNat < 0x1778 → t.getMem a = s.getMem a) :
    WbufTailZero t := fun j h1 h2 => by
  have ha := wbuf_word_toNat j (by omega)
  rw [hm (ADDR_WBUF + BitVec.ofNat 64 (8 * j)) (by omega) (by omega)]
  exact h j h1 h2

private theorem wbufTailZero_of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : WbufTailZero s) (hm : MemEqOutside ranges s t)
    (hr : ∀ rng ∈ ranges, rng.2 ≤ 0x1748 ∨ 0x1778 ≤ rng.1) : WbufTailZero t :=
  wbufTailZero_of_eq h fun a h1 h2 => hm a fun rng hrng => by
    rcases hr rng hrng with h3 | h3
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)

private theorem wbufTailZero_of_wbufInv {s : MachineState} {lf : Nat} {acc : Fin 20 → NodeC}
    (h : WbufInv s lf 20 le_rfl acc) : WbufTailZero s := fun j h1 h2 =>
  (h.2 ⟨j, by omega⟩ (show 0 < j by omega) (Or.inr ⟨h1, h2⟩)).trans
    (dif_neg (show ¬ (j < 1 + 2 * 20) by omega))

/-- Memory invariant for `skSeed` at `0x0000..0x0010` (`LAYOUT_SK`). -/
private def SkSeedInMem (s : MachineState) (skSeed : Node) : Prop :=
  s.getMem 0#64 = skSeed.1 ∧ s.getMem 8#64 = skSeed.2

private theorem skSeedInMem_of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    {skSeed : Node} (h : SkSeedInMem s skSeed) (hm : MemEqOutside ranges s t)
    (hr : ∀ rng ∈ ranges, 16 ≤ rng.1) : SkSeedInMem t skSeed := by
  refine ⟨?_, ?_⟩
  · rw [hm 0#64 fun rng hrng => Or.inl (by have := hr rng hrng; simp; omega)]; exact h.1
  · rw [hm 8#64 fun rng hrng => Or.inl (by have := hr rng hrng; simp; omega)]; exact h.2

/-- Keygen-local Merkle stack base `s4 + 1920 = 0x1780`, directly above `WBUF` (`0x1600..0x1780`):
slot `k` (`k ≤ 8`) at `0x1780 + 32 * k`, so the whole stack is `0x1780..0x1898`, clear of `HBUF`
(`0x1000..0x1060`), `WBUF` (incl. the zero tail `0x1748..0x1778`), `SK` and the output `0x20..0x30`. -/
private abbrev KG_MSTACK : Word := 0x1780#64

/-- Memory invariant for `MSTACK[k]` (`KG_MSTACK + 32 * k`). -/
private def MStackSlot (s : MachineState) (k : Nat) (n : NodeM) : Prop :=
  s.getMem (KG_MSTACK + BitVec.ofNat 64 (32 * k)) = n.1 ∧
  s.getMem (KG_MSTACK + BitVec.ofNat 64 (32 * k + 8)) = n.2.1.zeroExtend 64 ∧
  s.getMem (KG_MSTACK + BitVec.ofNat 64 (32 * k + 16)) = quint64 n.2.2

private def MStackPreservedFrom (k0 : Nat) (s t : MachineState) : Prop :=
  ∀ a : Word, KG_MSTACK.toNat + 32 * k0 ≤ a.toNat → t.getMem a = s.getMem a

private theorem mStackPreservedFrom_of_memEqOutside {ranges : List (Nat × Nat)} {k0 : Nat}
    {s t : MachineState} (hm : MemEqOutside ranges s t)
    (hr : ∀ rng ∈ ranges, rng.2 ≤ KG_MSTACK.toNat) : MStackPreservedFrom k0 s t :=
  fun a ha => hm a fun rng hrng => Or.inr (by have := hr rng hrng; omega)

private theorem mStackSlot_of_preserved {k0 k : Nat} {s t : MachineState} {n : NodeM}
    (hk : k0 ≤ k) (hklt : k < 10) (hs : MStackSlot s k n) (hp : MStackPreservedFrom k0 s t) :
    MStackSlot t k n := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hp _ (by simp [BitVec.toNat_add, KG_MSTACK]; omega)]; exact hs.1
  · rw [hp _ (by simp [BitVec.toNat_add, KG_MSTACK]; omega)]; exact hs.2.1
  · rw [hp _ (by simp [BitVec.toNat_add, KG_MSTACK]; omega)]; exact hs.2.2

/-! ### Section 3: Helper Lemmas for Shifts, Addresses, JAL State, and W0 Packing -/

private theorem bv_ult_eq (a b : Word) : a.ult b = decide (a.toNat < b.toNat) := rfl

private theorem reg_mem_of_subset {a b : List Reg} (h : a.all (fun r => b.contains r) = true)
    {r : Reg} (hr : r ∈ a) : r ∈ b := by
  simpa using List.all_eq_true.mp h r hr

private theorem jal_getReg_x1 (s : MachineState) (ra pc : Word) :
    ((s.setReg .x1 ra).setPC pc).getReg .x1 = ra := by
  rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq (by decide)

private theorem jal_getReg_ne (s : MachineState) (ra pc : Word) {r : Reg} (hr : r ≠ .x1) :
    ((s.setReg .x1 ra).setPC pc).getReg r = s.getReg r := by
  rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne s .x1 r ra hr.symm

private theorem jal_getMem (s : MachineState) (ra pc a : Word) :
    ((s.setReg .x1 ra).setPC pc).getMem a = s.getMem a := by
  rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

private theorem bv_shl_ofNat_toNat (x sh : Nat) (_hsh : sh < 64) (hbound : x * 2 ^ sh < 2 ^ 64) :
    (BitVec.ofNat 64 x <<< sh).toNat = x * 2 ^ sh := by
  have hx : x < 2 ^ 64 := by
    have : 1 ≤ 2 ^ sh := Nat.one_le_pow sh 2 (by decide)
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_right x (by omega)) hbound
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt hbound]

/-- `s0` holds `lf <<< 12` (`s0 += s4 = 0x1000` per leaf): shifting back gives `lf` (`srli s8,s0,12`). -/
private theorem kg_shl12_shr12 (n : Nat) (hn : n < 256) :
    (BitVec.ofNat 64 n <<< 12) >>> 12 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bv_shl_ofNat_toNat n 12 (by decide) (by omega), Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat]
  omega

private theorem kg_shl12_add (n : Nat) (hn : n + 1 < 2 ^ 52) :
    BitVec.ofNat 64 n <<< 12 + 0x1000#64 = BitVec.ofNat 64 (n + 1) <<< 12 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_shl_ofNat_toNat n 12 (by decide) (by omega),
    bv_shl_ofNat_toNat (n + 1) 12 (by decide) (by omega), BitVec.toNat_ofNat]
  omega

private theorem kg_shl12_ult_true (n : Nat) (hn : n < 256) :
    (BitVec.ofNat 64 n <<< 12).ult 0x100000#64 = true := by
  rw [bv_ult_eq, bv_shl_ofNat_toNat n 12 (by decide) (by omega)]
  simp only [BitVec.toNat_ofNat, decide_eq_true_eq]; omega

/-- `WBUF` chain slot `c`: `s4 + (c << 4) + 1544 = WBUF + 8 * (1 + 2c)` (and `+ 1552`). -/
private theorem kg_wbuf_slot0 (c : Nat) (hc : c < 20) :
    0x1000#64 + (BitVec.ofNat 64 c <<< 4) + 1544#64 = ADDR_WBUF + BitVec.ofNat 64 (8 * (1 + 2 * c)) := by
  apply BitVec.eq_of_toNat_eq
  have hs := bv_shl_ofNat_toNat c 4 (by decide) (by omega)
  simp only [BitVec.toNat_add, hs, BitVec.toNat_ofNat, ADDR_WBUF]
  omega

private theorem kg_wbuf_slot1 (c : Nat) (hc : c < 20) :
    0x1000#64 + (BitVec.ofNat 64 c <<< 4) + 1552#64 = ADDR_WBUF + BitVec.ofNat 64 (8 * (2 + 2 * c)) := by
  apply BitVec.eq_of_toNat_eq
  have hs := bv_shl_ofNat_toNat c 4 (by decide) (by omega)
  simp only [BitVec.toNat_add, hs, BitVec.toNat_ofNat, ADDR_WBUF]
  omega

/-- Merkle stack slot `k`: `s4 + (k << 5) + 1920 + off = KG_MSTACK + 32 * k + off`. -/
private theorem kg_mstack_addr (k off : Nat) (hk : k < 10) (_hoff : off ≤ 16) :
    0x1000#64 + (BitVec.ofNat 64 k <<< 5) + BitVec.ofNat 64 (1920 + off) =
      KG_MSTACK + BitVec.ofNat 64 (32 * k + off) := by
  apply BitVec.eq_of_toNat_eq
  have hs := bv_shl_ofNat_toNat k 5 (by decide) (by omega)
  simp only [BitVec.toNat_add, hs, BitVec.toNat_ofNat, KG_MSTACK]
  omega

private theorem or3_swap (a b c : Word) : (a ||| b) ||| c = (a ||| c) ||| b := by
  rw [BitVec.or_assoc, BitVec.or_comm b c, ← BitVec.or_assoc]

private theorem w0PrfWots_kg (lf c : Nat) (hlf : lf < 256) (hc : c < 20) :
    ((BitVec.ofNat 64 lf <<< 12) ||| (BitVec.ofNat 64 c <<< 24)) ||| 0x305#64 =
      w0PrfWots 3 lf c := by
  rw [or3_swap]
  have h1 : (0x305 : Nat) < 2 ^ 12 := by decide
  rw [BitVec.or_comm (BitVec.ofNat 64 lf <<< 12), show (0x305#64 : Word) = BitVec.ofNat 64 0x305 from rfl,
    bv_or_shift_eq_add h1 (by decide) (by omega),
    bv_or_shift_eq_add (by omega : 0x305 + lf * 2 ^ 12 < 2 ^ 24) (by decide) (by omega)]
  unfold w0PrfWots; congr 1
  rw [Nat.mod_eq_of_lt (by omega : lf < 4096), Nat.mod_eq_of_lt (by omega : c < 256)]; omega

private theorem w0WotsStep_kg (lf c : Nat) (hlf : lf < 256) (hc : c < 20) :
    ((BitVec.ofNat 64 lf <<< 12) ||| (BitVec.ofNat 64 c <<< 24)) ||| 0x318#64 =
      w0WotsStep 3 lf c 0 := by
  rw [or3_swap]
  have h1 : (0x318 : Nat) < 2 ^ 12 := by decide
  rw [BitVec.or_comm (BitVec.ofNat 64 lf <<< 12), show (0x318#64 : Word) = BitVec.ofNat 64 0x318 from rfl,
    bv_or_shift_eq_add h1 (by decide) (by omega),
    bv_or_shift_eq_add (by omega : 0x318 + lf * 2 ^ 12 < 2 ^ 24) (by decide) (by omega)]
  unfold w0WotsStep; congr 1
  rw [Nat.mod_eq_of_lt (by omega : lf < 4096), Nat.mod_eq_of_lt (by omega : c < 256)]; omega

private theorem w0WotsCompress_kg (lf : Nat) (hlf : lf < 256) :
    (BitVec.ofNat 64 lf <<< 12) ||| 0x31c#64 = w0WotsCompress 3 lf 0#64 := by
  have h1 : (0x31c : Nat) < 2 ^ 12 := by decide
  rw [BitVec.or_comm, show (0x31c#64 : Word) = BitVec.ofNat 64 0x31c from rfl,
    bv_or_shift_eq_add h1 (by decide) (by omega)]
  unfold w0WotsCompress; congr 1
  rw [Nat.mod_eq_of_lt (by omega : lf < 4096)]; simp; omega

private theorem w0XmssNode_kg (ht p : Nat) (hht : ht ≤ 8) (hp : p < 256) :
    ((BitVec.ofNat 64 ht <<< 12) ||| 0x320#64) ||| (BitVec.ofNat 64 p <<< 16) =
      w0XmssNode 3 ht p := by
  have h1 : (0x320 : Nat) < 2 ^ 12 := by decide
  rw [BitVec.or_comm (BitVec.ofNat 64 ht <<< 12), show (0x320#64 : Word) = BitVec.ofNat 64 0x320 from rfl,
    bv_or_shift_eq_add h1 (by decide) (by omega),
    bv_or_shift_eq_add (by omega : 0x320 + ht * 2 ^ 12 < 2 ^ 16) (by decide) (by omega)]
  unfold w0XmssNode; congr 1
  rw [Nat.mod_eq_of_lt (by omega : ht < 16), Nat.mod_eq_of_lt (by omega : p < 4096)]; omega

private theorem quint_shl62 (q : Fin 5) : quint64 q <<< 62 = BitVec.ofNat 64 (q.val % 4) <<< 62 := by
  fin_cases q <;> decide

private theorem quint_shr2 (q : Fin 5) : quint64 q >>> 2 = BitVec.ofNat 64 (q.val / 4) := by
  fin_cases q <;> decide

private theorem sum_ovf_lt (c : Nat) (f : Fin 20 → NodeC) (hc : c ≤ 20) :
    (∑ i : Fin c, ((f ⟨i.val, by omega⟩).2.2.val / 4) * 2 ^ i.val) < 2 ^ c := by
  induction c with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    have h1 := ih (by omega)
    have hq := (f ⟨k, by omega⟩).2.2.isLt
    have h2 : (f ⟨k, by omega⟩).2.2.val / 4 ≤ 1 := by omega
    have h3 : ((f ⟨k, by omega⟩).2.2.val / 4) * 2 ^ k ≤ 2 ^ k := by
      simpa using Nat.mul_le_mul_right (2 ^ k) h2
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    omega

/-! ### Section 5: `kg_wots_loop` (20 WOTS Chains for One Layer-3 Leaf `lf`) -/

private def kgPrfClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x21, .x28, .x29, .x30, .x31]

private def kgWotsClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x21, .x28, .x29, .x30,
   .x31]

private theorem kg_wots_loop (skSeed : Node) (lf : Nat) (hlf : lf < 256) :
    ∀ (rem c : Nat) (hc : c + rem = 20) (hpos : 0 < rem) (acc : Fin 20 → NodeC) (s : MachineState),
      s.pc = 0x1018#64 →
      s.getReg .x8 = BitVec.ofNat 64 lf <<< 12 →
      s.getReg .x18 = BitVec.ofNat 64 c →
      s.getReg .x19 = BitVec.ofNat 64 (∑ i : Fin c, ((acc ⟨i.val, by omega⟩).2.2.val / 4) * 2 ^ i.val) →
      s.getReg .x20 = 0x1000#64 →
      SkSeedInMem s skSeed →
      WbufInv s lf c (by omega) acc →
      SimRun keygenImage s (kgWotsEndsFrom skSeed lf rem c acc) (2044 * rem)
        (fun t ends cCost =>
          t.pc = 0x109c#64 ∧
          t.getReg .x19 = wotsOverflowMask ends ∧
          WbufInv t lf 20 le_rfl ends ∧
          SkSeedInMem t skSeed ∧
          RegsPreserved kgWotsClob s t ∧
          MemEqOutside kgWorkRange s t ∧
          cCost.steps ≤ 2044 * rem ∧
          cCost.cycles ≤ (2609 + 69 * ORACLE_QUERY_RISCV_CYCLES) * rem ∧
          cCost.blocks = 69 * rem ∧ cCost.calls = 69 * rem) := by
  intro rem
  induction rem with
  | zero =>
    intro _ _ hpos; omega
  | succ r ih =>
    intro c hc _ acc s hpc h8 h18 h19 h20 hsk hwbuf
    have hclt : c < 20 := by omega
    have hsh24 : (24#64 : Word).toNat % 64 = 24 := rfl
    -- 1. kgBlkPrfPre (13 insns): 0x1018 -> 0x104c, then `[19]` `jal ra, hash64`
    have hsubPrf : CodeAt keygenImage 0x1018#64 kgBlkPrfPre := by
      simpa [kgBlkPrfPre] using CodeAt.sub codeAt_KG_start 6 13 (by decide)
    have hoblPrf : kgSymPrfPre.res.obligs s := by
      (simp only [Result.obligs, kgSymPrfPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h20,
        BitVec.reduceAdd]); decide
    have hstPrf := symRun_reloc kgSymPrfPre kgIndepPrfPre hsubPrf s hpc hoblPrf
    set s1b := kgSymPrfPre.res.st.toState s (kgSymPrfPre.res.pc.eval s + (0x1018#64 - 0x1000#64)) with hs1b
    have hs1bpc : s1b.pc = 0x104c#64 := by
      simp only [hs1b, SymState.toState_pc, kgSymPrfPre.res, E.eval]; decide
    have hreg1B : RegsPreserved kgPrfClob s s1b := SymState.regsPreserved (by decide) s _
    have hmem1B : MemEqOutside hashBufRange s s1b := by
      apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
      simp only [kgSymPrfPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (intro heq; simp only [Addr.eval, E.eval, BitVec.add_zero, h20, BitVec.reduceAdd] at heq
         have := congrArg BitVec.toNat heq; simp at h0 this; omega)
    have hs1b_21 : s1b.getReg .x21 = (BitVec.ofNat 64 lf <<< 12) ||| (BitVec.ofNat 64 c <<< 24) := by
      simp only [hs1b, SymState.toState_getReg, kgSymPrfPre.res, RegFile.get, E.eval, BinOp.eval, h8, h18, hsh24]
    have hfJPrf : fetch keygenImage s1b = some (.base (.JAL .x1 (BitVec.ofNat 21 0x178))) := by
      rw [CodeAt.fetch_at codeAt_KG_start 19 0x178000ef#32 rfl s1b hs1bpc]; rfl
    set s1 := hash64Pre s1b with hs1
    have hs1pc : s1.pc = 0x104c#64 := by rw [hs1, hash64Pre_pc]; exact hs1bpc
    have hreg1 : RegsPreserved kgPrfClob s s1 := hreg1B.hash64Pre (fun _ h => h) (by decide)
    have hmem1 : MemEqOutside hashBufRange s s1 := hmem1B.hash64Pre
    have hs1_12 : s1.getReg .x12 = ADDR_HOUT := hash64Pre_x12 s1b
    have hs1_21 : s1.getReg .x21 = (BitVec.ofNat 64 lf <<< 12) ||| (BitVec.ofNat 64 c <<< 24) := by
      rw [hs1, hash64Pre_getReg _ (by decide)]; exact hs1b_21
    have hqPrf : hashInput s1 = reqPrfWots 3 lf c 0#64 skSeed := by
      apply hashInput_hash64Pre s1b
      · simp only [hs1b, SymState.toState_getMem, kgSymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
          h8, h18, h20, ADDR_HBUF, hsh24, BitVec.reduceAdd, BitVec.add_zero, eq_self_iff_true,
          show (4096#64 : Word) ≠ 4152#64 by decide, show (4096#64 : Word) ≠ 4144#64 by decide,
          show (4096#64 : Word) ≠ 4136#64 by decide, show (4096#64 : Word) ≠ 4128#64 by decide,
          show (4096#64 : Word) ≠ 4120#64 by decide, show (4096#64 : Word) ≠ 4112#64 by decide,
          show (4096#64 : Word) ≠ 4104#64 by decide, ↓reduceIte]
        exact w0PrfWots_kg lf c hlf hclt
      · simp [hs1b, SymState.toState_getMem, kgSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF, h20]
      · simp [hs1b, SymState.toState_getMem, kgSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF, h20, hsk.1]
      · simp [hs1b, SymState.toState_getMem, kgSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF, h20, hsk.2]
      · simp [hs1b, SymState.toState_getMem, kgSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF, h20]
      · simp [hs1b, SymState.toState_getMem, kgSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF, h20]
      · simp [hs1b, SymState.toState_getMem, kgSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF, h20]
      · simp [hs1b, SymState.toState_getMem, kgSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF, h20]
    have hHPrf := SimRun.of_hash64 (hmk_hash64 codeAt_KG_hash_merge_m) hfJPrf
      (by rw [hs1bpc]; decide) (by rw [hs1bpc]; decide) hqPrf
    rw [← hs1] at hHPrf
    -- 2. Combine `jal hash64` (PRF) -> jal hout_nodec -> chain setup -> jal run_chain_c
    have hPrfStep : SimRun keygenImage s (qQuery (reqPrfWots 3 lf c 0#64 skSeed)) 46
        (fun s3 prfAns c1 =>
          s3.pc = 0x11dc#64 ∧
          s3.getReg .x1 = 0x106c#64 ∧
          s3.getReg .x10 = (loNodeC prfAns).1 ∧
          s3.getReg .x11 = (loNodeC prfAns).2.1.zeroExtend 64 ∧
          s3.getReg .x12 = quint64 (loNodeC prfAns).2.2 ∧
          s3.getReg .x13 = w0WotsStep 3 lf c 0 ∧
          s3.getReg .x14 = 0#64 ∧
          s3.getReg .x15 = 32#64 ∧
          s3.getReg .x16 = 0#64 ∧
          s3.getReg .x17 = 68#64 ∧
          RegsPreserved kgPrfClob s s3 ∧
          MemEqOutside hashBufRange s s3 ∧
          c1 = ⟨41, 49 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
      have h1 := SimRun.steps_then hstPrf hHPrf
      refine (h1.then_steps_var (M := 21) (fun t prfAns c1 hP _ => by
        obtain ⟨c', ⟨rfl, rfl⟩, _, rfl⟩ := hP
        have hw := writeHash_getMem_words s1 prfAns; rw [hs1_12] at hw
        have hpc2 : (writeHash s1 prfAns).pc = 0x1050#64 := by rw [writeHash_pc, hs1pc]; decide
        have hfJal1 : fetch keygenImage (writeHash s1 prfAns) =
            some (.base (.JAL .x1 (BitVec.ofNat 21 0x10c))) := by
          rw [CodeAt.fetch_at codeAt_KG_start 20 0x10c000ef#32 rfl _ hpc2]; rfl
        have hstJal1 := Steps.of_jal_ra hfJal1
        set s2a := ((writeHash s1 prfAns).setReg .x1 ((writeHash s1 prfAns).pc + 4#64)).setPC
          ((writeHash s1 prfAns).pc + signExtend21 (BitVec.ofNat 21 0x10c)) with hs2a
        have hs2a_pc : s2a.pc = 0x115c#64 := by
          change (writeHash s1 prfAns).pc + signExtend21 (BitVec.ofNat 21 0x10c) = 0x115c#64
          rw [hpc2]; rfl
        have hs2a_ra : s2a.getReg .x1 = 0x1054#64 := by rw [hs2a, jal_getReg_x1, hpc2]; rfl
        obtain ⟨s2b, hstHnc, hs2b_pc, hs2b_10, hs2b_11, hs2b_12, hregHnc, hmemHnc⟩ :=
          houtNodeC_spec codeAt_KG_hout_nodec s2a hs2a_pc prfAns
            (by rw [hs2a, jal_getMem]; exact hw.1) (by rw [hs2a, jal_getMem]; exact hw.2.1)
            (by rw [hs2a, jal_getMem]; exact hw.2.2.1) (by rw [hs2a, jal_getMem]; exact hw.2.2.2)
        rw [hs2a_ra] at hs2b_pc; change s2b.pc = 0x1054#64 at hs2b_pc
        have hsubCS : CodeAt keygenImage 0x1054#64 kgBlkChainSetup := by
          simpa [kgBlkChainSetup] using CodeAt.sub codeAt_KG_start 21 5 (by decide)
        have hoblCS : kgSymChainSetup.res.obligs s2b := by simp [Result.obligs, kgSymChainSetup.res, Oblig.all]
        have hstCS := symRun_reloc kgSymChainSetup kgIndepChainSetup hsubCS s2b hs2b_pc hoblCS
        set s2c := kgSymChainSetup.res.st.toState s2b (kgSymChainSetup.res.pc.eval s2b + (0x1054#64 - 0x1000#64)) with hs2c
        have hs2c_pc : s2c.pc = 0x1068#64 := by
          simp only [hs2c, SymState.toState_pc, kgSymChainSetup.res, E.eval]; decide
        have hfJal2 : fetch keygenImage s2c = some (.base (.JAL .x1 (BitVec.ofNat 21 0x174))) := by
          rw [CodeAt.fetch_at codeAt_KG_start 26 0x174000ef#32 rfl s2c hs2c_pc]; rfl
        have hstJal2 := Steps.of_jal_ra hfJal2
        have hregCS : RegsPreserved kgPrfClob s2b s2c := SymState.regsPreserved (by decide) s2b _
        have hmemCS : ∀ a, s2c.getMem a = s2b.getMem a := SymState.memEq_of_nil kgMemNilChainSetup s2b _
        have hs2b_21 : s2b.getReg .x21 = (BitVec.ofNat 64 lf <<< 12) ||| (BitVec.ofNat 64 c <<< 24) := by
          rw [hregHnc .x21 (by decide), hs2a, jal_getReg_ne _ _ _ (by decide), writeHash_getReg, hs1_21]
        refine ⟨21, 30, _, le_rfl,
          Steps.of_eq (((hstJal1.trans hstHnc).trans hstCS).trans hstJal2) (by decide) (by decide),
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · change s2c.pc + signExtend21 (BitVec.ofNat 21 0x174) = 0x11dc#64; rw [hs2c_pc]; rfl
        · rw [jal_getReg_x1, hs2c_pc]; rfl
        · rw [jal_getReg_ne _ _ _ (by decide)]; simp [hs2c, kgSymChainSetup.res, RegFile.get, E.eval, hs2b_10]
        · rw [jal_getReg_ne _ _ _ (by decide)]; simp [hs2c, kgSymChainSetup.res, RegFile.get, E.eval, hs2b_11]
        · rw [jal_getReg_ne _ _ _ (by decide)]; simp [hs2c, kgSymChainSetup.res, RegFile.get, E.eval, hs2b_12]
        · rw [jal_getReg_ne _ _ _ (by decide)]
          simp only [hs2c, SymState.toState_getReg, kgSymChainSetup.res, RegFile.get, E.eval, BinOp.eval,
            hs2b_21]
          exact w0WotsStep_kg lf c hlf hclt
        · rw [jal_getReg_ne _ _ _ (by decide)]; simp [hs2c, kgSymChainSetup.res, RegFile.get, E.eval]
        · rw [jal_getReg_ne _ _ _ (by decide)]; simp [hs2c, kgSymChainSetup.res, RegFile.get, E.eval]
        · rw [jal_getReg_ne _ _ _ (by decide)]; simp [hs2c, kgSymChainSetup.res, RegFile.get, E.eval]
        · rw [jal_getReg_ne _ _ _ (by decide)]; simp [hs2c, kgSymChainSetup.res, RegFile.get, E.eval]
        · intro reg hreg
          have hne1 : reg ≠ .x1 := fun h => hreg (by subst h; decide)
          rw [jal_getReg_ne _ _ _ hne1, hregCS reg hreg,
            hregHnc reg (fun hm => hreg (reg_mem_of_subset rfl hm)),
            hs2a, jal_getReg_ne _ _ _ hne1, writeHash_getReg, hreg1 reg hreg]
        · intro a ha
          have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
          rw [jal_getMem, hmemCS a, hmemHnc a, hs2a, jal_getMem, writeHash_getMem_ne s1 prfAns a]
          · exact hmem1 a ha
          all_goals (rw [hs1_12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
        · simp [ExecCost.add, kgSymPrfPre.res, reqPrfWots, qBlock1, Query.blocks]; decide)).conseq (by decide) (fun _ _ _ h _ => h)
    -- 3. Bind run_chain_c (68 steps) -> kgBlkWotsPost (12 insns)
    have hChainAndPost := hPrfStep.bind (m₂ := 1995)
      (ideal₂ := fun prfAns => chainIdealC (w0WotsStep 3 lf c 0) 0#64 32 0 (loNodeC prfAns) 68)
      (P₂ := fun s3 prfAns _ s5 endC c2 =>
        s5.pc = (if c + 1 < 20 then 0x1018#64 else 0x109c#64) ∧
        s5.getReg .x18 = BitVec.ofNat 64 (c + 1) ∧
        s5.getReg .x19 = BitVec.ofNat 64
          (∑ i : Fin (c + 1), (((fun j : Fin 20 => if j.val = c then endC else acc j) ⟨i.val, by omega⟩).2.2.val / 4) * 2 ^ i.val) ∧
        WbufInv s5 lf (c + 1) (by omega) (fun j => if j.val = c then endC else acc j) ∧
        RegsPreserved kgWotsClob s3 s5 ∧
        MemEqOutside kgWorkRange s3 s5 ∧
        c2.steps ≤ 1995 ∧ c2.cycles ≤ 2549 + 68 * ORACLE_QUERY_RISCV_CYCLES ∧
        c2.blocks = 68 ∧ c2.calls = 68) (fun s3 prfAns c1 hP1 _ => by
        obtain ⟨hs3pc, hs3ra, hs3_10, hs3_11, hs3_12, hs3_13, hs3_14, hs3_15, hs3_16, hs3_17, hreg13, hmem13, _⟩ := hP1
        have hrc := runChainC_spec rcAt_KG s3 hs3pc (fun h => by cases h) (w0WotsStep 3 lf c 0) 0#64 32 0 68
          (by decide) (by decide) (loNodeC prfAns) hs3_10 hs3_11 hs3_12 hs3_13 hs3_14 hs3_15 hs3_16 hs3_17
        refine (hrc.then_steps_var (M := 14) (fun s4 endC c2 hP2 _ => by
          obtain ⟨hs4pc, hs4_10, hs4_11, hs4_12, hregRC, hmemRC, hstRC, hcycRC, hblkRC, hcalRC⟩ := hP2
          rw [hs3ra] at hs4pc; change s4.pc = 0x106c#64 at hs4pc
          have hsubWP : CodeAt keygenImage 0x106c#64 kgBlkWotsPost := by
            simpa [kgBlkWotsPost] using CodeAt.sub codeAt_KG_start 27 12 (by decide)
          have hs4_18 : s4.getReg .x18 = BitVec.ofNat 64 c := by
            rw [hregRC .x18 (by decide), hreg13 .x18 (by decide), h18]
          have hs4_19 : s4.getReg .x19 = BitVec.ofNat 64 (∑ i : Fin c, ((acc ⟨i.val, by omega⟩).2.2.val / 4) * 2 ^ i.val) := by
            rw [hregRC .x19 (by decide), hreg13 .x19 (by decide), h19]
          have hs4_20 : s4.getReg .x20 = 0x1000#64 := by
            rw [hregRC .x20 (by decide), hreg13 .x20 (by decide), h20]
          have hsh4 : (4#64 : Word).toNat % 64 = 4 := rfl
          have hslot0_eq := kg_wbuf_slot0 c hclt
          have hslot1_eq := kg_wbuf_slot1 c hclt
          have hoblWP : kgSymWotsPost.res.obligs s4 := by
            simp only [Result.obligs, kgSymWotsPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
              hs4_18, hs4_20, hsh4, hslot0_eq, hslot1_eq, and_true, true_and]
            constructor <;> apply accessValid_of_nat <;>
              (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_WBUF, MEMORY_BYTES]; omega)
          have hstWP := symRun_reloc kgSymWotsPost kgIndepWotsPost hsubWP s4 hs4pc hoblWP
          set s5 := kgSymWotsPost.res.st.toState s4 (kgSymWotsPost.res.pc.eval s4 + (0x106c#64 - 0x1000#64)) with hs5
          have hregWP : RegsPreserved kgWotsClob s4 s5 := SymState.regsPreserved (by decide) s4 _
          have hmemWP : MemEqOutside [(0x1608, 0x1780)] s4 s5 := by
            apply SymState.memEqOutside s4 _
            intro kv hkv a ha
            have h0 := ha (0x1608, 0x1780) (by simp)
            simp only [kgSymWotsPost.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
            rcases hkv with rfl | rfl <;>
              (intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hs4_18, hs4_20, hsh4,
                hslot0_eq, hslot1_eq] at heq
               have := congrArg BitVec.toNat heq; simp [BitVec.toNat_add, ADDR_WBUF] at this; omega)
          have hreg35 : RegsPreserved kgWotsClob s3 s5 := fun r hr => by
            rw [hregWP r hr, hregRC r (fun hm => hr (reg_mem_of_subset rfl hm))]
          have hmem35 : MemEqOutside kgWorkRange s3 s5 := fun a ha => by
            have ha0 := ha (0x1000, 0x1060) (by simp [kgWorkRange])
            have ha1 := ha (0x1600, 0x1780) (by simp [kgWorkRange])
            rw [hmemWP a (fun rng hrng => by simp at hrng; subst hrng; rcases ha1 with h | h <;> omega),
              hmemRC a (fun rng hrng => by simp [hashBufRange] at hrng; subst hrng; exact ha0)]
          have hmem14_wbuf : ∀ a : Word, 0x1600 ≤ a.toNat → s4.getMem a = s.getMem a := fun a ha => by
            rw [hmemRC a (fun rng hrng => Or.inr (by simp [hashBufRange] at hrng; subst hrng; omega)),
              hmem13 a (fun rng hrng => Or.inr (by simp [hashBufRange] at hrng; subst hrng; omega))]
          refine ⟨12, 12, s5, by decide, Steps.of_eq hstWP rfl rfl, ?_, ?_, ?_, ?_, hreg35, hmem35, ?_, ?_, ?_, ?_⟩
          · simp only [hs5, SymState.toState_pc, kgSymWotsPost.res, E.eval, BinOp.eval, CmpOp.eval, hs4_18]
            have hcmp : (BitVec.ofNat 64 c + 1#64).ult 20#64 = decide (c + 1 < 20) := by
              rw [bv_ult_eq, bv_ofNat_add]; simp only [BitVec.toNat_ofNat]
              by_cases h : c + 1 < 20 <;> simp [h] <;> omega
            rw [hcmp]
            by_cases hc20 : c + 1 < 20 <;> simp [hc20]
          · simp only [hs5, SymState.toState_getReg, kgSymWotsPost.res, RegFile.get, E.eval, BinOp.eval, hs4_18]
            exact bv_ofNat_add c 1
          · simp only [hs5, SymState.toState_getReg, kgSymWotsPost.res, RegFile.get, E.eval, BinOp.eval,
              hs4_19, hs4_12, hs4_18, show (2#64 : Word).toNat % 64 = 2 from rfl]
            have hsh_mod : (BitVec.ofNat 64 c).toNat % 64 = c := by
              rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hsh_mod, quint_shr2]
            have hltS := sum_ovf_lt c acc (by omega)
            have hq4 : endC.2.2.val / 4 < 2 := by have := endC.2.2.isLt; omega
            have hmul : (endC.2.2.val / 4) * 2 ^ c < 2 ^ 64 := by
              have h2c : 2 ^ c < 2 ^ 20 := Nat.pow_lt_pow_right (by decide) hclt
              have hle : (endC.2.2.val / 4) * 2 ^ c ≤ 1 * 2 ^ c := Nat.mul_le_mul_right _ (by omega)
              omega
            rw [bv_or_shift_eq_add hltS (by omega) hmul]
            congr 1
            rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, ↓reduceIte]
            congr 1; apply Finset.sum_congr rfl; intro i _
            have hne : i.val ≠ c := by omega
            simp [hne]
          · constructor
            · rw [hmemWP ADDR_WBUF (by intro rng hrng; simp at hrng; subst hrng; left; decide),
                hmem14_wbuf ADDR_WBUF (by decide)]
              exact hwbuf.1
            · intro j hj hg
              set a := ADDR_WBUF + BitVec.ofNat 64 (8 * j.val)
              have hjlt : j.val < 48 := j.isLt
              have ha_eq : a.toNat = 0x1600 + 8 * j.val := by
                simp only [a, BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_WBUF]; omega
              simp only [hs5, SymState.toState_getMem, kgSymWotsPost.res, memEval, Addr.eval, E.eval, BinOp.eval,
                hs4_18, hs4_20, hs4_10, hs4_11, hs4_12, hsh4, hslot0_eq, hslot1_eq,
                show (62#64 : Word).toNat % 64 = 62 from rfl]
              by_cases h2 : j.val = 2 + 2 * c
              · have heq : a = ADDR_WBUF + BitVec.ofNat 64 (8 * (2 + 2 * c)) := by rw [← h2]
                rw [if_pos heq, quint_shl62]
                simp only [show j.val < 1 + 2 * (c + 1) by omega, ↓reduceDIte,
                  show (j.val - 1) / 2 = c by omega, show (j.val - 1) % 2 ≠ 0 by omega, ↓reduceIte, wotsSlotWords]
              · have hne2 : a ≠ ADDR_WBUF + BitVec.ofNat 64 (8 * (2 + 2 * c)) := by
                  intro h; have := congrArg BitVec.toNat h
                  simp only [a, BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_WBUF] at this; omega
                rw [if_neg hne2]
                by_cases h1 : j.val = 1 + 2 * c
                · have heq : a = ADDR_WBUF + BitVec.ofNat 64 (8 * (1 + 2 * c)) := by rw [← h1]
                  rw [if_pos heq]
                  simp only [show j.val < 1 + 2 * (c + 1) by omega, ↓reduceDIte,
                    show (j.val - 1) / 2 = c by omega, show (j.val - 1) % 2 = 0 by omega, ↓reduceIte, wotsSlotWords]
                · have hne1 : a ≠ ADDR_WBUF + BitVec.ofNat 64 (8 * (1 + 2 * c)) := by
                    intro h; have := congrArg BitVec.toNat h
                    simp only [a, BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_WBUF] at this; omega
                  rw [if_neg hne1, hmem14_wbuf a (by omega), hwbuf.2 j hj (by omega)]
                  by_cases hlt : j.val < 1 + 2 * c
                  · simp [hlt, show j.val < 1 + 2 * (c + 1) by omega, show (j.val - 1) / 2 ≠ c by omega]
                  · simp [hlt, show ¬ (j.val < 1 + 2 * (c + 1)) by omega]
          · simp only [ExecCost.add]; omega
          · simp only [ExecCost.add]; omega
          · simp [ExecCost.add, hblkRC]
          · simp [ExecCost.add, hcalRC])).conseq (by decide) (fun _ _ _ h _ => h))
    -- 4. Either finish (`r = 0`) or recurse (`r = r' + 1`)!
    cases r with
    | zero =>
      have hc19 : c = 19 := by omega
      have hfin := hChainAndPost.conseq (m₂ := 2044)
        (P₂ := fun t endC cCost =>
          t.pc = 0x109c#64 ∧
          t.getReg .x19 = wotsOverflowMask (fun j : Fin 20 => if j.val = c then endC else acc j) ∧
          WbufInv t lf 20 le_rfl (fun j : Fin 20 => if j.val = c then endC else acc j) ∧
          SkSeedInMem t skSeed ∧
          RegsPreserved kgWotsClob s t ∧
          MemEqOutside kgWorkRange s t ∧
          cCost.steps ≤ 2044 ∧
          cCost.cycles ≤ 2609 + 69 * ORACLE_QUERY_RISCV_CYCLES ∧
          cCost.blocks = 69 ∧ cCost.calls = 69) (by decide) (by
        rintro t endC cost ⟨s3, prfAns, c1, c2, hP1, _, hP2, _, rfl⟩ _
        obtain ⟨_, _, _, _, _, _, _, _, _, _, hreg13, hmem13, rfl⟩ := hP1
        obtain ⟨hpc5, _, h19_5, hwbuf5, hreg35, hmem35, hst2, hcyc2, hblk2, hcal2⟩ := hP2
        have hmem15 : MemEqOutside kgWorkRange s t := fun a ha => by
          rw [hmem35 a ha, hmem13 a (fun rng hrng => ha rng (by simp [kgWorkRange, hashBufRange] at hrng ⊢; left; exact hrng))]
        refine ⟨by simpa [hc19] using hpc5, ?_, by simpa [hc19] using hwbuf5,
          skSeedInMem_of_memEqOutside hsk hmem15 (by intro rng hrng; simp [kgWorkRange] at hrng; rcases hrng with rfl | rfl <;> decide),
          fun reg hreg => by
            rw [hreg35 reg hreg, hreg13 reg (fun hm => hreg (reg_mem_of_subset rfl hm))],
          hmem15,
          by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega,
          by simp [ExecCost.add, hblk2], by simp [ExecCost.add, hcal2]⟩
        · rw [h19_5]; subst hc19; rfl)
      have hfin2 := hfin.bind (m₂ := 0)
        (ideal₂ := fun endC => pure (fun j : Fin 20 => if j.val = c then endC else acc j))
        (P₂ := fun t endC _ u ends c0 => u = t ∧ ends = (fun j : Fin 20 => if j.val = c then endC else acc j) ∧ c0 = ExecCost.zero)
        (fun t endC _ _ _ => SimRun.of_steps_val _ (Steps.refl t))
      simpa [kgWotsEndsFrom, bind_assoc] using hfin2.conseq (m₂ := 2044) (by decide) (by
        rintro t ends cost ⟨u, endC, c1, c2, hP1, _, ⟨rfl, rfl, rfl⟩, _, rfl⟩ _
        simpa [ExecCost.add, ExecCost.zero] using hP1)
    | succ r' =>
      have hc_lt19 : c + 1 < 20 := by omega
      have hrec := hChainAndPost.bind (m₂ := 2044 * (r' + 1))
        (ideal₂ := fun endC => kgWotsEndsFrom skSeed lf (r' + 1) (c + 1) (fun j => if j.val = c then endC else acc j))
        (P₂ := fun s5 _ _ t ends cCost =>
          t.pc = 0x109c#64 ∧
          t.getReg .x19 = wotsOverflowMask ends ∧
          WbufInv t lf 20 le_rfl ends ∧
          SkSeedInMem t skSeed ∧
          RegsPreserved kgWotsClob s5 t ∧
          MemEqOutside kgWorkRange s5 t ∧
          cCost.steps ≤ 2044 * (r' + 1) ∧
          cCost.cycles ≤ (2609 + 69 * ORACLE_QUERY_RISCV_CYCLES) * (r' + 1) ∧
          cCost.blocks = 69 * (r' + 1) ∧ cCost.calls = 69 * (r' + 1))
        (fun s5 endC cost hP _ => by
          obtain ⟨s3, prfAns, c1, c2, hP1, _, hP2, _, rfl⟩ := hP
          obtain ⟨_, _, _, _, _, _, _, _, _, _, hreg13, hmem13, _⟩ := hP1
          obtain ⟨hpc5, h18_5, h19_5, hwbuf5, hreg35, hmem35, _, _, _, _⟩ := hP2
          have hmem15 : MemEqOutside kgWorkRange s s5 := fun a ha => by
            rw [hmem35 a ha, hmem13 a (fun rng hrng => ha rng (by simp [kgWorkRange, hashBufRange] at hrng ⊢; left; exact hrng))]
          have h8_5 : s5.getReg .x8 = BitVec.ofNat 64 lf <<< 12 := by
            rw [hreg35 .x8 (by decide), hreg13 .x8 (by decide), h8]
          have h20_5 : s5.getReg .x20 = 0x1000#64 := by
            rw [hreg35 .x20 (by decide), hreg13 .x20 (by decide), h20]
          have hsk5 : SkSeedInMem s5 skSeed := skSeedInMem_of_memEqOutside hsk hmem15
            (by intro rng hrng; simp [kgWorkRange] at hrng; rcases hrng with rfl | rfl <;> decide)
          exact ih (c + 1) (by omega) (by omega) (fun j => if j.val = c then endC else acc j) s5
            (by simpa [hc_lt19] using hpc5) h8_5 h18_5 h19_5 h20_5 hsk5 hwbuf5)
      simp only [kgWotsEndsFrom, bind_assoc]
      refine hrec.conseq (by omega) ?_
      rintro t ends cost ⟨s5, endC, c12, c3, ⟨s3, prfAns, c1, c2, hP1, _, hP2, _, rfl⟩, _, hP3, _, rfl⟩ _
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hreg13, hmem13, rfl⟩ := hP1
      obtain ⟨_, _, _, _, hreg35, hmem35, hst2, hcyc2, hblk2, hcal2⟩ := hP2
      obtain ⟨hpcT, h19T, hwbufT, hskT, hreg5T, hmem5T, hst3, hcyc3, hblk3, hcal3⟩ := hP3
      have hmem15 : MemEqOutside kgWorkRange s s5 := fun a ha => by
        rw [hmem35 a ha, hmem13 a (fun rng hrng => ha rng (by simp [kgWorkRange, hashBufRange] at hrng ⊢; left; exact hrng))]
      refine ⟨hpcT, h19T, hwbufT, hskT,
        fun reg hreg => by
          rw [hreg5T reg hreg, hreg35 reg hreg,
            hreg13 reg (fun hm => hreg (reg_mem_of_subset rfl hm))],
        hmem15.trans hmem5T,
        by simp [ExecCost.add]; omega,
        by simp [ExecCost.add]; nlinarith,
        by simp [ExecCost.add, hblk2, hblk3]; ring,
        by simp [ExecCost.add, hcal2, hcal3]; ring⟩

/-! ### Section 6: Single Layer-3 Leaf (`0x1008 → 0x10c0`) -/

private def kgLeafClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19,
   .x21, .x22, .x23, .x24, .x28, .x29, .x30, .x31]

private theorem kg_leaf_spec (skSeed : Node) (lf : Nat) (hlf : lf < 256) (s : MachineState)
    (hpc : s.pc = 0x1008#64) (h8 : s.getReg .x8 = BitVec.ofNat 64 lf <<< 12)
    (h20 : s.getReg .x20 = 0x1000#64)
    (hsk : SkSeedInMem s skSeed) (hz : WbufTailZero s) :
    SimRun keygenImage s (kgLeafIdeal skSeed lf) 41100
      (fun t leaf c =>
        t.pc = 0x10c0#64 ∧
        t.getReg .x10 = leaf.1 ∧
        t.getReg .x11 = leaf.2.1.zeroExtend 64 ∧
        t.getReg .x12 = quint64 leaf.2.2 ∧
        t.getReg .x23 = 0#64 ∧
        t.getReg .x24 = BitVec.ofNat 64 lf ∧
        SkSeedInMem t skSeed ∧
        WbufTailZero t ∧
        RegsPreserved kgLeafClob s t ∧
        MemEqOutside kgWorkRange s t ∧
        c.steps ≤ 41100 ∧
        c.cycles ≤ 53000 + 1386 * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = 1386 ∧ c.calls = 1381) := by
  -- 1. WotsInit (4 steps; `WBUF` words `1..40` and `47` are rewritten below, `41..46` stay zero)
  have hsubInit : CodeAt keygenImage 0x1008#64 kgBlkWotsInit := by
    simpa [kgBlkWotsInit] using CodeAt.sub codeAt_KG_start 2 4 (by decide)
  have hoblInit : kgSymWotsInit.res.obligs s := by
    (simp only [Result.obligs, kgSymWotsInit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h20,
      BitVec.reduceAdd]); decide
  have hstInit := symRun_reloc kgSymWotsInit kgIndepWotsInit hsubInit s hpc hoblInit
  set s3 := kgSymWotsInit.res.st.toState s (kgSymWotsInit.res.pc.eval s + (0x1008#64 - 0x1000#64)) with hs3
  have hs3pc : s3.pc = 0x1018#64 := by simp only [hs3, SymState.toState_pc, kgSymWotsInit.res, E.eval]; decide
  have hreg03 : RegsPreserved kgLeafClob s s3 := SymState.regsPreserved (by decide) s _
  have hmemInit : MemEqOutside [(0x1600, 0x1780)] s s3 := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (0x1600, 0x1780) (by simp)
    simp only [kgSymWotsInit.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv; intro heq; simp only [Addr.eval, E.eval, h20, BitVec.reduceAdd] at heq
    have := congrArg BitVec.toNat heq; simp at h0 this; omega
  have hmem03 : MemEqOutside kgWorkRange s s3 := fun a ha => by
    have ha1 := ha (0x1600, 0x1780) (by simp [kgWorkRange])
    exact hmemInit a (by simp [ha1])
  have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 lf <<< 12 := by rw [hreg03 .x8 (by decide), h8]
  have hs3_20 : s3.getReg .x20 = 0x1000#64 := by rw [hreg03 .x20 (by decide), h20]
  have hs3_18 : s3.getReg .x18 = 0#64 := by simp [hs3, kgSymWotsInit.res, RegFile.get, E.eval]
  have hs3_19 : s3.getReg .x19 = 0#64 := by simp [hs3, kgSymWotsInit.res, RegFile.get, E.eval]
  have hsk3 : SkSeedInMem s3 skSeed := skSeedInMem_of_memEqOutside hsk hmem03
    (by intro rng hrng; simp [kgWorkRange] at hrng; rcases hrng with rfl | rfl <;> decide)
  have hwbuf3 : WbufInv s3 lf 0 (by decide) (fun _ => zeroNodeC) := by
    constructor
    · simp only [hs3, SymState.toState_getMem, kgSymWotsInit.res, memEval, Addr.eval, E.eval, BinOp.eval,
        h8, h20, ADDR_WBUF, BitVec.reduceAdd, eq_self_iff_true, ↓reduceIte]
      exact w0WotsCompress_kg lf hlf
    · intro j hj hg
      have hne : ADDR_WBUF + BitVec.ofNat 64 (8 * j.val) ≠ 0x1600#64 := by
        intro h; have := congrArg BitVec.toNat h
        simp [BitVec.toNat_add, ADDR_WBUF] at this; have := j.isLt; omega
      have hget : s3.getMem (ADDR_WBUF + BitVec.ofNat 64 (8 * j.val)) = s.getMem (ADDR_WBUF + BitVec.ofNat 64 (8 * j.val)) := by
        simp only [hs3, SymState.toState_getMem, kgSymWotsInit.res, memEval, Addr.eval, E.eval, h20,
          BitVec.reduceAdd]
        exact if_neg hne
      rw [hget]
      have hj41 : 41 ≤ j.val ∧ j.val < 47 := by omega
      simpa [show ¬ (j.val < 1) by omega] using hz j.val hj41.1 hj41.2
  -- 2. Run 20 WOTS chains
  have hloop := kg_wots_loop skSeed lf hlf 20 0 rfl (by decide) (fun _ => zeroNodeC) s3 hs3pc hs3_8 hs3_18
    (by simpa using hs3_19) hs3_20 hsk3 hwbuf3
  -- 3. Bind WOTS_COMPRESS + CompMid + hout_nodem (returns to `kg_stack_loop`)
  have hfull := (SimRun.steps_then hstInit hloop).bind (m₂ := 25)
    (ideal₂ := fun ends => do let ans ← qQuery (reqWotsCompress 20 (by decide) 3 lf 0#64 ends); pure (loNodeM ans))
    (P₂ := fun s4 ends _ t leaf c2 =>
      t.pc = 0x10c0#64 ∧
      t.getReg .x10 = leaf.1 ∧ t.getReg .x11 = leaf.2.1.zeroExtend 64 ∧ t.getReg .x12 = quint64 leaf.2.2 ∧
      t.getReg .x23 = 0#64 ∧ t.getReg .x24 = BitVec.ofNat 64 lf ∧
      RegsPreserved kgLeafClob s4 t ∧ MemEqOutside kgWorkRange s4 t ∧ WbufTailZero t ∧
      c2 = ⟨24, 32 + 6 * ORACLE_QUERY_RISCV_CYCLES, 6, 1⟩) (fun s4 ends _ hP _ => by
      obtain ⟨c', ⟨hs4pc, hs4_19, hwbuf4, _, hreg34, _, _, _, _, _⟩, _, _⟩ := hP
      have hs4_20 : s4.getReg .x20 = 0x1000#64 := by rw [hreg34 .x20 (by decide), hs3_20]
      have hsubCP : CodeAt keygenImage 0x109c#64 kgBlkCompPre := by
        simpa [kgBlkCompPre] using CodeAt.sub codeAt_KG_start 39 5 (by decide)
      have hoblCP : kgSymCompPre.res.obligs s4 := by
        (simp only [Result.obligs, kgSymCompPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs4_20,
          BitVec.reduceAdd]); decide
      have hstCP := symRun_reloc kgSymCompPre kgIndepCompPre hsubCP s4 hs4pc hoblCP
      set s5 := kgSymCompPre.res.st.toState s4 (kgSymCompPre.res.pc.eval s4 + (0x109c#64 - 0x1000#64)) with hs5
      have hs5pc : s5.pc = 0x10b0#64 := by simp only [hs5, SymState.toState_pc, kgSymCompPre.res, E.eval]; decide
      have hregCP : RegsPreserved kgLeafClob s4 s5 := SymState.regsPreserved (by decide) s4 _
      have hmemCP : MemEqOutside [(0x1600, 0x1780)] s4 s5 := by
        apply SymState.memEqOutside s4 _
        intro kv hkv a ha
        have h0 := ha (0x1600, 0x1780) (by simp)
        simp only [kgSymCompPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; intro heq; simp only [Addr.eval, E.eval, hs4_20, BitVec.reduceAdd] at heq
        have := congrArg BitVec.toNat heq; simp at h0 this; omega
      have hmemCP47 : MemEqOutside [(6008, 6016)] s4 s5 := by
        apply SymState.memEqOutside s4 _
        intro kv hkv a ha
        have h0 := ha (6008, 6016) (by simp)
        simp only [kgSymCompPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; intro heq; simp only [Addr.eval, E.eval, hs4_20, BitVec.reduceAdd] at heq
        have := congrArg BitVec.toNat heq; simp at h0 this; omega
      have hz5 : WbufTailZero s5 := wbufTailZero_of_memEqOutside (wbufTailZero_of_wbufInv hwbuf4) hmemCP47
        (by intro rng hrng; simp at hrng; subst hrng; decide)
      have hs5_5 : s5.getReg .x5 = 0#64 := by simp [hs5, kgSymCompPre.res, RegFile.get, E.eval]
      have hs5_10 : s5.getReg .x10 = ADDR_WBUF := by
        simp [hs5, kgSymCompPre.res, RegFile.get, E.eval, BinOp.eval, hs4_20, ADDR_WBUF]
      have hs5_11 : s5.getReg .x11 = 384#64 := by simp [hs5, kgSymCompPre.res, RegFile.get, E.eval]
      have hs5_12 : s5.getReg .x12 = ADDR_HOUT := by
        simp [hs5, kgSymCompPre.res, RegFile.get, E.eval, BinOp.eval, hs4_20, ADDR_HOUT]
      have hvC : hashArgumentsValid s5 = true :=
        hashArgumentsValid_of s5 ADDR_WBUF ADDR_HOUT 6 hs5_10 hs5_11 hs5_12 (by decide) (by decide) (by decide) (by decide) (by decide)
      have hfC : fetch keygenImage s5 = some (.base .ECALL) := by
        rw [CodeAt.fetch_at codeAt_KG_start 44 0x00000073#32 rfl s5 hs5pc, decode_ecall]
      have hqC : hashInput s5 = reqWotsCompress 20 (by decide) 3 lf 0#64 ends := by
        apply hashInput_eq_qBlock6 s5 ADDR_WBUF 20 (by decide) (w0WotsCompress 3 lf 0#64) ends
          hs5_10 hs5_11 (by decide) (by decide)
        intro i
        simp only [hs5, SymState.toState_getMem, kgSymCompPre.res, memEval, Addr.eval, E.eval, hs4_19, hs4_20,
          BitVec.reduceAdd, ADDR_WBUF]
        by_cases hi47 : i.val = 47
        · have heq : 0x1600#64 + BitVec.ofNat 64 (8 * i.val) = 6008#64 := by rw [hi47]; decide
          rw [if_pos heq]; simp [hi47]
        · have hne : 0x1600#64 + BitVec.ofNat 64 (8 * i.val) ≠ 6008#64 := by
            intro h; have := congrArg BitVec.toNat h
            simp [BitVec.toNat_add] at this; have := i.isLt; omega
          rw [if_neg hne]
          by_cases hi0 : i.val = 0
          · simp [hi0, hwbuf4.1]
          · simp only [hi0, ↓reduceDIte, hi47, ↓reduceIte]
            exact hwbuf4.2 i (by omega) (by have := i.isLt; omega)
      have hhashC := SimRun.steps_then hstCP (SimRun.of_hash hfC hs5_5 hvC hqC)
      refine (hhashC.bind (m₂ := 18) (ideal₂ := fun ans => pure (loNodeM ans))
        (P₂ := fun _ ans _ t leaf c3 =>
          leaf = loNodeM ans ∧ t.pc = 0x10c0#64 ∧
          t.getReg .x10 = leaf.1 ∧ t.getReg .x11 = leaf.2.1.zeroExtend 64 ∧ t.getReg .x12 = quint64 leaf.2.2 ∧
          t.getReg .x23 = 0#64 ∧ t.getReg .x24 = BitVec.ofNat 64 lf ∧
          RegsPreserved kgLeafClob (writeHash s5 ans) t ∧
          (∀ a, t.getMem a = (writeHash s5 ans).getMem a) ∧
          c3 = ⟨18, 27, 0, 0⟩) (fun t ans _ hPc _ => by
          obtain ⟨c'', ⟨rfl, rfl⟩, _, rfl⟩ := hPc
          have hw := writeHash_getMem_words s5 ans; rw [hs5_12] at hw
          have hpc6 : (writeHash s5 ans).pc = 0x10b4#64 := by rw [writeHash_pc, hs5pc]; decide
          have hsubMid : CodeAt keygenImage 0x10b4#64 kgBlkCompMid := by
            simpa [kgBlkCompMid] using CodeAt.sub codeAt_KG_start 45 2 (by decide)
          have hoblMid : kgSymCompMid.res.obligs (writeHash s5 ans) := by
            simp [Result.obligs, kgSymCompMid.res, Oblig.all]
          have hstMid := symRun_reloc kgSymCompMid kgIndepCompMid hsubMid (writeHash s5 ans) hpc6 hoblMid
          set s6 := kgSymCompMid.res.st.toState (writeHash s5 ans)
            (kgSymCompMid.res.pc.eval (writeHash s5 ans) + (0x10b4#64 - 0x1000#64)) with hs6
          have hs6pc : s6.pc = 0x10bc#64 := by simp only [hs6, SymState.toState_pc, kgSymCompMid.res, E.eval]; decide
          have hregMid : RegsPreserved kgLeafClob (writeHash s5 ans) s6 := SymState.regsPreserved (by decide) _ _
          have hmemMid : ∀ a, s6.getMem a = (writeHash s5 ans).getMem a := SymState.memEq_of_nil kgMemNilCompMid _ _
          have hfJal : fetch keygenImage s6 = some (.base (.JAL .x1 (BitVec.ofNat 21 0x74))) := by
            rw [CodeAt.fetch_at codeAt_KG_start 47 0x074000ef#32 rfl _ hs6pc]; rfl
          have hstJal := Steps.of_jal_ra hfJal
          set s6a := (s6.setReg .x1 (s6.pc + 4#64)).setPC (s6.pc + signExtend21 (BitVec.ofNat 21 0x74)) with hs6a
          have hs6a_pc : s6a.pc = 0x1130#64 := by
            change s6.pc + signExtend21 (BitVec.ofNat 21 0x74) = 0x1130#64; rw [hs6pc]; rfl
          have hs6a_ra : s6a.getReg .x1 = 0x10c0#64 := by rw [hs6a, jal_getReg_x1, hs6pc]; rfl
          obtain ⟨s6b, hstHnm, hs6b_pc, hs6b_10, hs6b_11, hs6b_12, hregHnm, hmemHnm⟩ :=
            houtNodeM_spec houtMAt_KG s6a hs6a_pc ans
              (by rw [hs6a, jal_getMem, hmemMid]; exact hw.1) (by rw [hs6a, jal_getMem, hmemMid]; exact hw.2.1)
              (by rw [hs6a, jal_getMem, hmemMid]; exact hw.2.2.1) (by rw [hs6a, jal_getMem, hmemMid]; exact hw.2.2.2)
          rw [hs6a_ra] at hs6b_pc
          have hs5_8 : s5.getReg .x8 = BitVec.ofNat 64 lf <<< 12 := by
            rw [hregCP .x8 (by decide), hreg34 .x8 (by decide), hs3_8]
          have hs6_23 : s6.getReg .x23 = 0#64 := by simp [hs6, kgSymCompMid.res, RegFile.get, E.eval]
          have hs6_24 : s6.getReg .x24 = BitVec.ofNat 64 lf := by
            simp only [hs6, SymState.toState_getReg, kgSymCompMid.res, RegFile.get, E.eval, BinOp.eval,
              writeHash_getReg, hs5_8, show (12#64 : Word).toNat % 64 = 12 from rfl]
            exact kg_shl12_shr12 lf hlf
          refine (SimRun.of_steps_val (loNodeM ans) (Steps.of_eq (k' := 18) (c' := 27) ((hstMid.trans hstJal).trans hstHnm) (by decide) (by decide))).conseq le_rfl ?_
          rintro v res c3 ⟨rfl, rfl, rfl⟩ _
          refine ⟨rfl, hs6b_pc, hs6b_10, hs6b_11, hs6b_12,
            by rw [hregHnm .x23 (by decide), hs6a, jal_getReg_ne _ _ _ (by decide), hs6_23],
            by rw [hregHnm .x24 (by decide), hs6a, jal_getReg_ne _ _ _ (by decide), hs6_24],
            fun reg hreg => by
              have hne1 : reg ≠ .x1 := fun h => hreg (by subst h; decide)
              rw [hregHnm reg (fun hm => hreg (reg_mem_of_subset rfl hm)),
                hs6a, jal_getReg_ne _ _ _ hne1, hregMid reg hreg],
            fun a => by rw [hmemHnm a, hs6a, jal_getMem, hmemMid a], rfl⟩)).conseq (by decide) (by
          rintro t leaf c2 ⟨_, ans, c2a, c2b, ⟨c2a', ⟨rfl, rfl⟩, _, rfl⟩, _,
            ⟨rfl, hpcT, h10, h11, h12, h23, h24, hregT, hmemT, rfl⟩, _, rfl⟩ _
          refine ⟨hpcT, h10, h11, h12, h23, h24,
            fun r hr => by rw [hregT r hr, writeHash_getReg, hregCP r hr],
            fun a ha => by
              have h0 := ha (0x1000, 0x1060) (by simp [kgWorkRange])
              have h1 := ha (0x1600, 0x1780) (by simp [kgWorkRange])
              rw [hmemT a, writeHash_getMem_ne s5 ans a]
              · exact hmemCP a (by simp [h1])
              all_goals (rw [hs5_12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega),
            wbufTailZero_of_eq hz5 fun a ha1 _ => by
              rw [hmemT a, writeHash_getMem_ne s5 ans a]
              all_goals (rw [hs5_12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega),
            by simp [ExecCost.add, kgSymCompPre.res, reqWotsCompress, qBlock6, Query.blocks]; ring⟩))
  refine hfull.conseq (by simp [kgSymWotsInit.res]) ?_
  rintro t leaf c ⟨s4, ends, c1, c2, ⟨c1', ⟨_, _, _, hsk4, hreg34, hmem34, hst1, hcyc1, hblk1, hcal1⟩, _, rfl⟩, _,
    ⟨hpcT, h10, h11, h12, h23, h24, hreg4T, hmem4T, hzT, rfl⟩, _, rfl⟩ _
  have hmem0T : MemEqOutside kgWorkRange s t := hmem03.trans (hmem34.trans hmem4T)
  refine ⟨hpcT, h10, h11, h12, h23, h24,
    skSeedInMem_of_memEqOutside hsk hmem0T (by intro rng hrng; simp [kgWorkRange] at hrng; rcases hrng with rfl | rfl <;> decide),
    hzT,
    fun r hr => by rw [hreg4T r hr, hreg34 r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg03 r hr],
    hmem0T,
    by simp [ExecCost.add, kgSymWotsInit.res]; omega,
    by simp [ExecCost.add, kgSymWotsInit.res]; omega,
    by simp [ExecCost.add, hblk1], by simp [ExecCost.add, hcal1]⟩

/-! ### Section 7: Post-Order XMSS Merkle Stack Induction (`k = 0..8`) -/

private def kgSubSteps (k : Nat) : Nat := 2 ^ k * 41200 + (2 ^ k - 1) * 80
private def kgSubCycles (k : Nat) : Nat :=
  2 ^ k * (53200 + 1386 * ORACLE_QUERY_RISCV_CYCLES) + (2 ^ k - 1) * (90 + ORACLE_QUERY_RISCV_CYCLES)

private theorem kg_subtree_spec (skSeed : Node) :
    ∀ (k p : Nat) (_hk : k ≤ 8) (_hp : (p + 1) * 2 ^ k ≤ 256) (s : MachineState),
      s.pc = 0x1008#64 →
      s.getReg .x8 = BitVec.ofNat 64 (p * 2 ^ k) <<< 12 →
      s.getReg .x9 = 0x100000#64 →
      s.getReg .x20 = 0x1000#64 →
      SkSeedInMem s skSeed →
      WbufTailZero s →
      SimRun keygenImage s (kgSubtreeIdeal skSeed k p) (kgSubSteps k)
        (fun t node c =>
          t.pc = 0x10c0#64 ∧
          t.getReg .x8 = BitVec.ofNat 64 ((p + 1) * 2 ^ k - 1) <<< 12 ∧
          t.getReg .x9 = 0x100000#64 ∧
          t.getReg .x20 = 0x1000#64 ∧
          t.getReg .x10 = node.1 ∧
          t.getReg .x11 = node.2.1.zeroExtend 64 ∧
          t.getReg .x12 = quint64 node.2.2 ∧
          t.getReg .x23 = BitVec.ofNat 64 k ∧
          t.getReg .x24 = BitVec.ofNat 64 p ∧
          SkSeedInMem t skSeed ∧
          WbufTailZero t ∧
          MStackPreservedFrom k s t ∧
          c.steps ≤ kgSubSteps k ∧
          c.cycles ≤ kgSubCycles k ∧
          c.blocks = 2 ^ k * 1386 + (2 ^ k - 1) ∧
          c.calls = 2 ^ k * 1381 + (2 ^ k - 1)) := by
  intro k
  induction k with
  | zero =>
    intro p _ hp s hpc h8 h9 h20 hsk hz
    have hplt : p < 256 := by simpa using hp
    have hleaf := kg_leaf_spec skSeed p hplt s hpc (by simpa only [pow_zero, Nat.mul_one] using h8) h20 hsk hz
    refine hleaf.conseq (by simp [kgSubSteps]) ?_
    rintro t node c ⟨htpc, h10, h11, h12, h23, h24, hskT, hzT, hregT, hmemT, hst, hcyc, hblk, hcal⟩ _
    refine ⟨htpc,
      by rw [hregT .x8 (by decide), h8]; simp only [pow_zero, Nat.mul_one, Nat.add_sub_cancel],
      by rw [hregT .x9 (by decide), h9],
      by rw [hregT .x20 (by decide), h20],
      h10, h11, h12, h23, h24, hskT, hzT,
      mStackPreservedFrom_of_memEqOutside hmemT (by intro rng hrng; simp [kgWorkRange] at hrng; rcases hrng with rfl | rfl <;> decide),
      by simp [kgSubSteps]; omega, by simp [kgSubCycles]; omega,
      by simp [hblk], by simp [hcal]⟩
  | succ k ih =>
    intro p hk hp s hpc h8 h9 h20 hsk hz
    have hklt8 : k < 8 := by omega
    have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hpL : (2 * p + 1) * 2 ^ k ≤ 256 := by
      have h1 : (2 * p + 1) * 2 ^ k ≤ (p + 1) * 2 ^ (k + 1) := by rw [hpow2]; nlinarith
      omega
    have hpR : (2 * p + 2) * 2 ^ k ≤ 256 := by
      have h1 : (2 * p + 2) * 2 ^ k = (p + 1) * 2 ^ (k + 1) := by rw [hpow2]; ring
      omega
    have hplt256 : 2 * p + 1 < 256 := by
      have h1 : (2 * p + 1) * 1 ≤ (2 * p + 1) * 2 ^ k := Nat.mul_le_mul_left _ hpow1
      have h2 : (2 * p + 2) * 1 ≤ (2 * p + 2) * 2 ^ k := Nat.mul_le_mul_left _ hpow1
      omega
    have hLstart : p * 2 ^ (k + 1) = (2 * p) * 2 ^ k := by ring
    have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
    -- 1. Run left subtree `kgSubtreeIdeal skSeed k (2 * p)`
    have hLeft := ih (2 * p) (by omega) hpL s hpc (by rw [← hLstart]; exact h8) h9 h20 hsk hz
    -- 2. Push left root to MSTACK[k], advance leaf counter `s0 += 0x1000 < 0x100000`, jump to `0x1008`
    have hLeftPush := hLeft.then_steps_var (M := 12)
      (Q := fun s2 l c1 =>
        s2.pc = 0x1008#64 ∧
        s2.getReg .x8 = BitVec.ofNat 64 ((2 * p + 1) * 2 ^ k) <<< 12 ∧
        s2.getReg .x9 = 0x100000#64 ∧
        s2.getReg .x20 = 0x1000#64 ∧
        SkSeedInMem s2 skSeed ∧
        WbufTailZero s2 ∧
        MStackSlot s2 k l ∧
        MStackPreservedFrom (k + 1) s s2 ∧
        c1.steps ≤ kgSubSteps k + 12 ∧
        c1.cycles ≤ kgSubCycles k + 12 ∧
        c1.blocks = 2 ^ k * 1386 + (2 ^ k - 1) ∧
        c1.calls = 2 ^ k * 1381 + (2 ^ k - 1)) (fun s1 l c1 hP1 _ => by
        obtain ⟨hs1pc, hs1_8, hs1_9, hs1_20, hs1_10, hs1_11, hs1_12, hs1_23, hs1_24, hsk1, hz1, hmsp1,
          hst1, hcyc1, hblk1, hcal1⟩ := hP1
        have hsubSC : CodeAt keygenImage 0x10c0#64 kgBlkStackCheck := by
          simpa [kgBlkStackCheck] using CodeAt.sub codeAt_KG_start 48 4 (by decide)
        have hstSC := symRun_reloc kgSymStackCheck kgIndepStackCheck hsubSC s1 hs1pc
          (by simp [Result.obligs, kgSymStackCheck.res, Oblig.all])
        set s1a := kgSymStackCheck.res.st.toState s1 (kgSymStackCheck.res.pc.eval s1 + (0x10c0#64 - 0x1000#64)) with hs1a
        have heven : (BitVec.ofNat 64 (2 * p) &&& 1#64) = 0#64 := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : 2 * p < 2 ^ 64)]; simp [Nat.and_one_is_mod]
        have hs1a_pc : s1a.pc = 0x10d0#64 := by
          simp only [hs1a, SymState.toState_pc, kgSymStackCheck.res, E.eval, BinOp.eval, CmpOp.eval, hs1_24, heven]
          decide
        have hregSC : RegsPreserved [.x5, .x6] s1 s1a := SymState.regsPreserved (by decide) s1 _
        have hmemSC : ∀ a, s1a.getMem a = s1.getMem a := SymState.memEq_of_nil kgMemNilStackCheck s1 _
        have hsubSP : CodeAt keygenImage 0x10d0#64 kgBlkStackPush := by
          simpa [kgBlkStackPush] using CodeAt.sub codeAt_KG_start 52 3 (by decide)
        have hs1a_6 : s1a.getReg .x6 = 0x1000#64 + (BitVec.ofNat 64 k <<< 5) := by
          simp only [hs1a, SymState.toState_getReg, kgSymStackCheck.res, RegFile.get, E.eval, BinOp.eval,
            hs1_20, hs1_23, hsh5]
        have hA0 : s1a.getReg .x6 + 1920#64 = KG_MSTACK + BitVec.ofNat 64 (32 * k) := by
          rw [hs1a_6]; exact kg_mstack_addr k 0 (by omega) (by decide)
        have hA8 : s1a.getReg .x6 + 1928#64 = KG_MSTACK + BitVec.ofNat 64 (32 * k + 8) := by
          rw [hs1a_6]; exact kg_mstack_addr k 8 (by omega) (by decide)
        have hA16 : s1a.getReg .x6 + 1936#64 = KG_MSTACK + BitVec.ofNat 64 (32 * k + 16) := by
          rw [hs1a_6]; exact kg_mstack_addr k 16 (by omega) (by decide)
        have hoblSP : kgSymStackPush.res.obligs s1a := by
          simp only [Result.obligs, kgSymStackPush.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            hA0, hA8, hA16, and_true, true_and]
          refine ⟨?_, ?_, ?_⟩ <;> apply accessValid_of_nat <;>
            (simp [BitVec.toNat_add, KG_MSTACK, MEMORY_BYTES]; omega)
        have hstSP := symRun_reloc kgSymStackPush kgIndepStackPush hsubSP s1a hs1a_pc hoblSP
        set s1b := kgSymStackPush.res.st.toState s1a (kgSymStackPush.res.pc.eval s1a + (0x10d0#64 - 0x1000#64)) with hs1b
        have hs1b_pc : s1b.pc = 0x10dc#64 := by simp only [hs1b, SymState.toState_pc, kgSymStackPush.res, E.eval]; decide
        have hregSP : RegsPreserved [.x5, .x6] s1a s1b := SymState.regsPreserved (by decide) s1a _
        have hsubLN : CodeAt keygenImage 0x10dc#64 kgBlkLeafNext := by
          simpa [kgBlkLeafNext] using CodeAt.sub codeAt_KG_start 55 2 (by decide)
        have hstLN := symRun_reloc kgSymLeafNext kgIndepLeafNext hsubLN s1b hs1b_pc
          (by simp [Result.obligs, kgSymLeafNext.res, Oblig.all])
        set s2 := kgSymLeafNext.res.st.toState s1b (kgSymLeafNext.res.pc.eval s1b + (0x10dc#64 - 0x1000#64)) with hs2
        have hs1b_8 : s1b.getReg .x8 = BitVec.ofNat 64 ((2 * p + 1) * 2 ^ k - 1) <<< 12 := by
          rw [hregSP .x8 (by decide), hregSC .x8 (by decide), hs1_8]
        have hs1b_9 : s1b.getReg .x9 = 0x100000#64 := by
          rw [hregSP .x9 (by decide), hregSC .x9 (by decide), hs1_9]
        have hs1b_20 : s1b.getReg .x20 = 0x1000#64 := by
          rw [hregSP .x20 (by decide), hregSC .x20 (by decide), hs1_20]
        have hposk : 1 ≤ (2 * p + 1) * 2 ^ k := by nlinarith
        have hlt256 : (2 * p + 1) * 2 ^ k < 256 := by nlinarith
        have hadd1 : BitVec.ofNat 64 ((2 * p + 1) * 2 ^ k - 1) <<< 12 + 0x1000#64 =
            BitVec.ofNat 64 ((2 * p + 1) * 2 ^ k) <<< 12 := by
          rw [kg_shl12_add _ (by omega)]; congr 2; omega
        have hult : (BitVec.ofNat 64 ((2 * p + 1) * 2 ^ k) <<< 12).ult 0x100000#64 = true :=
          kg_shl12_ult_true _ hlt256
        have hmemLN : ∀ a, s2.getMem a = s1b.getMem a := SymState.memEq_of_nil kgMemNilLeafNext s1b _
        have hmemSP_out : ∀ a : Word, (a.toNat < KG_MSTACK.toNat + 32 * k ∨ KG_MSTACK.toNat + 32 * (k + 1) ≤ a.toNat) →
            s1b.getMem a = s1a.getMem a := fun a ha => by
          have hm : MemEqOutside [(KG_MSTACK.toNat + 32 * k, KG_MSTACK.toNat + 32 * (k + 1))] s1a s1b := by
            rw [hs1b]
            apply SymState.memEqOutside s1a _
            intro kv hkv b hb
            have h0 := hb (KG_MSTACK.toNat + 32 * k, KG_MSTACK.toNat + 32 * (k + 1)) (by simp)
            simp only [KG_MSTACK, BitVec.toNat_ofNat] at h0
            simp only [kgSymStackPush.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
            rcases hkv with rfl | rfl | rfl <;>
              (intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hA0, hA8, hA16] at heq
               have := congrArg BitVec.toNat heq; simp [KG_MSTACK, BitVec.toNat_add] at this; omega)
          exact hm a (fun rng hrng => by simp at hrng; subst hrng; exact ha)
        have hne0_16 : KG_MSTACK + BitVec.ofNat 64 (32 * k) ≠ KG_MSTACK + BitVec.ofNat 64 (32 * k + 16) := by
          intro h; have := congrArg BitVec.toNat h; simp [KG_MSTACK, BitVec.toNat_add] at this; omega
        have hne0_8 : KG_MSTACK + BitVec.ofNat 64 (32 * k) ≠ KG_MSTACK + BitVec.ofNat 64 (32 * k + 8) := by
          intro h; have := congrArg BitVec.toNat h; simp [KG_MSTACK, BitVec.toNat_add] at this; omega
        have hne8_16 : KG_MSTACK + BitVec.ofNat 64 (32 * k + 8) ≠ KG_MSTACK + BitVec.ofNat 64 (32 * k + 16) := by
          intro h; have := congrArg BitVec.toNat h; simp [KG_MSTACK, BitVec.toNat_add] at this; omega
        refine ⟨9, 9, s2, by decide,
          Steps.of_eq ((hstSC.trans hstSP).trans hstLN) (by decide) (by decide),
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [hs2, SymState.toState_pc, kgSymLeafNext.res, E.eval, BinOp.eval, CmpOp.eval,
            hs1b_8, hs1b_9, hs1b_20, hadd1, hult, ↓reduceIte]; decide
        · simp only [hs2, SymState.toState_getReg, kgSymLeafNext.res, RegFile.get, E.eval, BinOp.eval,
            hs1b_8, hs1b_20, hadd1]
        · simp [hs2, kgSymLeafNext.res, RegFile.get, E.eval, hs1b_9]
        · simp [hs2, kgSymLeafNext.res, RegFile.get, E.eval, hs1b_20]
        · refine ⟨?_, ?_⟩
          · rw [hmemLN, hmemSP_out 0#64 (Or.inl (by simp [KG_MSTACK])), hmemSC]; exact hsk1.1
          · rw [hmemLN, hmemSP_out 8#64 (Or.inl (by simp [KG_MSTACK]; omega)), hmemSC]; exact hsk1.2
        · exact wbufTailZero_of_eq hz1 fun a _ ha2 => by
            have hms : KG_MSTACK.toNat = 0x1780 := rfl
            rw [hmemLN, hmemSP_out a (Or.inl (by omega)), hmemSC]
        · refine ⟨?_, ?_, ?_⟩
          · rw [hmemLN]; simp only [hs1b, SymState.toState_getMem, kgSymStackPush.res, memEval, Addr.eval, E.eval,
              BinOp.eval, hA0, hA8, hA16,
              if_neg hne0_16, if_neg hne0_8, ↓reduceIte, hregSC .x10 (by decide), hs1_10]
          · rw [hmemLN]; simp only [hs1b, SymState.toState_getMem, kgSymStackPush.res, memEval, Addr.eval, E.eval,
              BinOp.eval, hA0, hA8, hA16,
              if_neg hne8_16, ↓reduceIte, hregSC .x11 (by decide), hs1_11]
          · rw [hmemLN]; simp only [hs1b, SymState.toState_getMem, kgSymStackPush.res, memEval, Addr.eval, E.eval,
              BinOp.eval, hA0, hA8, hA16,
              ↓reduceIte, hregSC .x12 (by decide), hs1_12]
        · intro a ha; rw [hmemLN, hmemSP_out a (Or.inr ha), hmemSC, hmsp1 a (by omega)]
        · simp [ExecCost.add]; omega
        · simp [ExecCost.add]; omega
        · simp [ExecCost.add, hblk1]
        · simp [ExecCost.add, hcal1])
    -- 3. Bind right subtree `kgSubtreeIdeal skSeed k (2 * p + 1)`
    have hBoth := hLeftPush.bind (m₂ := kgSubSteps k)
      (ideal₂ := fun l => do let r ← kgSubtreeIdeal skSeed k (2 * p + 1); pure (l, r))
      (P₂ := fun s2 l _ s3 lr c2 =>
        lr.1 = l ∧
        s3.pc = 0x10c0#64 ∧
        s3.getReg .x8 = BitVec.ofNat 64 ((p + 1) * 2 ^ (k + 1) - 1) <<< 12 ∧
        s3.getReg .x9 = 0x100000#64 ∧
        s3.getReg .x20 = 0x1000#64 ∧
        s3.getReg .x10 = lr.2.1 ∧
        s3.getReg .x11 = lr.2.2.1.zeroExtend 64 ∧
        s3.getReg .x12 = quint64 lr.2.2.2 ∧
        s3.getReg .x23 = BitVec.ofNat 64 k ∧
        s3.getReg .x24 = BitVec.ofNat 64 (2 * p + 1) ∧
        SkSeedInMem s3 skSeed ∧
        WbufTailZero s3 ∧
        MStackSlot s3 k l ∧
        MStackPreservedFrom (k + 1) s2 s3 ∧
        c2.steps ≤ kgSubSteps k ∧
        c2.cycles ≤ kgSubCycles k ∧
        c2.blocks = 2 ^ k * 1386 + (2 ^ k - 1) ∧
        c2.calls = 2 ^ k * 1381 + (2 ^ k - 1)) (fun s2 l _ hP2 _ => by
        obtain ⟨hs2pc, hs2_8, hs2_9, hs2_20, hsk2, hz2, hslot2, _, _, _, _, _⟩ := hP2
        have hRight := ih (2 * p + 1) (by omega) hpR s2 hs2pc hs2_8 hs2_9 hs2_20 hsk2 hz2
        refine (hRight.bind (m₂ := 0) (ideal₂ := fun r => pure (l, r))
          (P₂ := fun t r _ u lr c0 => u = t ∧ lr = (l, r) ∧ c0 = ExecCost.zero)
          (fun t r _ _ _ => SimRun.of_steps_val (l, r) (Steps.refl t))).conseq (by omega) ?_
        rintro s3 lr c2 ⟨t, r, ca, cb, hPa, _, ⟨rfl, rfl, rfl⟩, _, rfl⟩ _
        obtain ⟨htpc, ht8, ht9, ht20, ht10, ht11, ht12, ht23, ht24, hsk3, hz3, hmsp3, hst3, hcyc3, hblk3, hcal3⟩ := hPa
        refine ⟨rfl, htpc, by rw [ht8]; congr 2; ring_nf, ht9, ht20, ht10, ht11, ht12, ht23, ht24, hsk3, hz3,
          mStackSlot_of_preserved le_rfl (by omega) hslot2 hmsp3,
          fun a ha => hmsp3 a (by omega),
          by simp [ExecCost.add, ExecCost.zero]; omega,
          by simp [ExecCost.add, ExecCost.zero]; omega,
          by simp [ExecCost.add, ExecCost.zero, hblk3],
          by simp [ExecCost.add, ExecCost.zero, hcal3]⟩)
    -- 4. Bind merge (`kg_stack_loop` odd -> `kg_stack_merge` -> `hash_merge_m` -> `hout_nodem` -> `j kg_stack_loop`)
    have hMerged := hBoth.bind (m₂ := 60)
      (ideal₂ := fun lr => do let ans ← qQuery (reqXmssNode 3 (k + 1) p 0#64 lr.1 lr.2); pure (loNodeM ans))
      (P₂ := fun s3 lr _ s6 node c3 =>
        s6.pc = 0x10c0#64 ∧
        s6.getReg .x8 = BitVec.ofNat 64 ((p + 1) * 2 ^ (k + 1) - 1) <<< 12 ∧
        s6.getReg .x9 = 0x100000#64 ∧
        s6.getReg .x20 = 0x1000#64 ∧
        s6.getReg .x10 = node.1 ∧
        s6.getReg .x11 = node.2.1.zeroExtend 64 ∧
        s6.getReg .x12 = quint64 node.2.2 ∧
        s6.getReg .x23 = BitVec.ofNat 64 (k + 1) ∧
        s6.getReg .x24 = BitVec.ofNat 64 p ∧
        SkSeedInMem s6 skSeed ∧
        WbufTailZero s6 ∧
        MStackPreservedFrom (k + 1) s3 s6 ∧
        c3.steps ≤ 60 ∧
        c3.cycles ≤ 70 + ORACLE_QUERY_RISCV_CYCLES ∧
        c3.blocks = 1 ∧ c3.calls = 1) (fun s3 lr _ hP _ => by
        obtain ⟨s2, l, c1, c2, hP1, _, hP2, _, _⟩ := hP
        obtain ⟨rfl, hs3pc, hs3_8, hs3_9, hs3_20, hs3_10, hs3_11, hs3_12, hs3_23, hs3_24, hsk3, hz3, hslot3,
          _, _, _, _, _⟩ := hP2
        have hsubSC : CodeAt keygenImage 0x10c0#64 kgBlkStackCheck := by
          simpa [kgBlkStackCheck] using CodeAt.sub codeAt_KG_start 48 4 (by decide)
        have hstSC := symRun_reloc kgSymStackCheck kgIndepStackCheck hsubSC s3 hs3pc
          (by simp [Result.obligs, kgSymStackCheck.res, Oblig.all])
        set s3a := kgSymStackCheck.res.st.toState s3 (kgSymStackCheck.res.pc.eval s3 + (0x10c0#64 - 0x1000#64)) with hs3a
        have hodd : (BitVec.ofNat 64 (2 * p + 1) &&& 1#64) = 1#64 := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : 2 * p + 1 < 2 ^ 64)]; simp [Nat.and_one_is_mod]
        have hs3a_pc : s3a.pc = 0x1100#64 := by
          simp only [hs3a, SymState.toState_pc, kgSymStackCheck.res, E.eval, BinOp.eval, CmpOp.eval, hs3_24, hodd]
          decide
        have hregSC : RegsPreserved [.x5, .x6] s3 s3a := SymState.regsPreserved (by decide) s3 _
        have hmemSC : ∀ a, s3a.getMem a = s3.getMem a := SymState.memEq_of_nil kgMemNilStackCheck s3 _
        have hsubMP : CodeAt keygenImage 0x1100#64 kgBlkMergePre := by
          simpa [kgBlkMergePre] using CodeAt.sub codeAt_KG_start 64 9 (by decide)
        have hs3a_20 : s3a.getReg .x20 = 0x1000#64 := by rw [hregSC .x20 (by decide), hs3_20]
        have hs3a_23 : s3a.getReg .x23 = BitVec.ofNat 64 k := by rw [hregSC .x23 (by decide), hs3_23]
        have hs3a_24 : s3a.getReg .x24 = BitVec.ofNat 64 (2 * p + 1) := by rw [hregSC .x24 (by decide), hs3_24]
        have hs3a_6 : s3a.getReg .x6 = 0x1000#64 + (BitVec.ofNat 64 k <<< 5) := by
          simp only [hs3a, SymState.toState_getReg, kgSymStackCheck.res, RegFile.get, E.eval, BinOp.eval,
            hs3_20, hs3_23, hsh5]
        have hA0 : s3a.getReg .x6 + 1920#64 = KG_MSTACK + BitVec.ofNat 64 (32 * k) := by
          rw [hs3a_6]; exact kg_mstack_addr k 0 (by omega) (by decide)
        have hA8 : s3a.getReg .x6 + 1928#64 = KG_MSTACK + BitVec.ofNat 64 (32 * k + 8) := by
          rw [hs3a_6]; exact kg_mstack_addr k 8 (by omega) (by decide)
        have hA16 : s3a.getReg .x6 + 1936#64 = KG_MSTACK + BitVec.ofNat 64 (32 * k + 16) := by
          rw [hs3a_6]; exact kg_mstack_addr k 16 (by omega) (by decide)
        have hoblMP : kgSymMergePre.res.obligs s3a := by
          simp only [Result.obligs, kgSymMergePre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            hA0, hA8, hA16, and_true, true_and]
          refine ⟨?_, ?_, ?_⟩ <;> apply accessValid_of_nat <;>
            (simp [BitVec.toNat_add, KG_MSTACK, MEMORY_BYTES]; omega)
        have hstMP := symRun_reloc kgSymMergePre kgIndepMergePre hsubMP s3a hs3a_pc hoblMP
        set s3b := kgSymMergePre.res.st.toState s3a (kgSymMergePre.res.pc.eval s3a + (0x1100#64 - 0x1000#64)) with hs3b
        have hs3b_pc : s3b.pc = 0x1124#64 := by simp only [hs3b, SymState.toState_pc, kgSymMergePre.res, E.eval]; decide
        have hregMP : RegsPreserved [.x5, .x13, .x14, .x15, .x16, .x23, .x24] s3a s3b :=
          SymState.regsPreserved (by decide) s3a _
        have hmemMP : ∀ a, s3b.getMem a = s3a.getMem a := SymState.memEq_of_nil kgMemNilMergePre s3a _
        have hfJal1 : fetch keygenImage s3b = some (.base (.JAL .x1 (BitVec.ofNat 21 0x70))) := by
          rw [CodeAt.fetch_at codeAt_KG_start 73 0x070000ef#32 rfl s3b hs3b_pc]; rfl
        have hstJal1 := Steps.of_jal_ra hfJal1
        set s4 := (s3b.setReg .x1 (s3b.pc + 4#64)).setPC (s3b.pc + signExtend21 (BitVec.ofNat 21 0x70)) with hs4e
        have hs4_pc : s4.pc = 0x1194#64 := by
          change s3b.pc + signExtend21 (BitVec.ofNat 21 0x70) = 0x1194#64; rw [hs3b_pc]; rfl
        have hs4_ra : s4.getReg .x1 = 0x1128#64 := by rw [hs4e, jal_getReg_x1, hs3b_pc]; rfl
        have hshr1 : BitVec.ofNat 64 (2 * p + 1) >>> 1 = BitVec.ofNat 64 p := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : 2 * p + 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : p < 2 ^ 64)]; omega
        have hplt : p < 256 := by omega
        have hhm := hashMergeMK_spec codeAt_KG_hash_merge_m s4 hs4_pc (w0XmssNode 3 (k + 1) p) lr.1 lr.2
          (by rw [hs4e, jal_getReg_ne _ _ _ (by decide), hregMP .x20 (by decide), hs3a_20])
          (by rw [hs4e, jal_getReg_ne _ _ _ (by decide), hregMP .x10 (by decide), hregSC .x10 (by decide), hs3_10])
          (by rw [hs4e, jal_getReg_ne _ _ _ (by decide), hregMP .x11 (by decide), hregSC .x11 (by decide), hs3_11])
          (by rw [hs4e, jal_getReg_ne _ _ _ (by decide), hregMP .x12 (by decide), hregSC .x12 (by decide), hs3_12])
          (by rw [hs4e, jal_getReg_ne _ _ _ (by decide)]
              simp only [hs3b, SymState.toState_getReg, kgSymMergePre.res, RegFile.get, E.eval, BinOp.eval,
                hA0, hmemSC]; exact hslot3.1)
          (by rw [hs4e, jal_getReg_ne _ _ _ (by decide)]
              simp only [hs3b, SymState.toState_getReg, kgSymMergePre.res, RegFile.get, E.eval, BinOp.eval,
                hA8, hmemSC]; exact hslot3.2.1)
          (by rw [hs4e, jal_getReg_ne _ _ _ (by decide)]
              simp only [hs3b, SymState.toState_getReg, kgSymMergePre.res, RegFile.get, E.eval, BinOp.eval,
                hA16, hmemSC]; exact hslot3.2.2)
          (by rw [hs4e, jal_getReg_ne _ _ _ (by decide)]
              simp only [hs3b, SymState.toState_getReg, kgSymMergePre.res, RegFile.get, E.eval, BinOp.eval,
                hs3a_23, hs3a_24, show (1#64 : Word).toNat % 64 = 1 from rfl,
                show (12#64 : Word).toNat % 64 = 12 from rfl, show (16#64 : Word).toNat % 64 = 16 from rfl,
                hshr1, bv_ofNat_add k 1]
              exact w0XmssNode_kg (k + 1) p (by omega) hplt)
        have hstep1 := SimRun.steps_then ((hstSC.trans hstMP).trans hstJal1) hhm
        refine (hstep1.bind (m₂ := 17) (ideal₂ := fun ans => pure (loNodeM ans))
          (P₂ := fun _ ans _ s6 node c3b =>
            node = loNodeM ans ∧
            s6.pc = 0x10c0#64 ∧
            s6.getReg .x8 = BitVec.ofNat 64 ((p + 1) * 2 ^ (k + 1) - 1) <<< 12 ∧
            s6.getReg .x9 = 0x100000#64 ∧
            s6.getReg .x20 = 0x1000#64 ∧
            s6.getReg .x10 = node.1 ∧ s6.getReg .x11 = node.2.1.zeroExtend 64 ∧ s6.getReg .x12 = quint64 node.2.2 ∧
            s6.getReg .x23 = BitVec.ofNat 64 (k + 1) ∧ s6.getReg .x24 = BitVec.ofNat 64 p ∧
            SkSeedInMem s6 skSeed ∧ WbufTailZero s6 ∧ MStackPreservedFrom (k + 1) s3 s6 ∧
            c3b = ⟨17, 26, 0, 0⟩) (fun s5 ans _ hPm _ => by
            obtain ⟨c', ⟨hs5pc, hm0, hm8, hm16, hm24, hregHM, hmemHM, _⟩, _, _⟩ := hPm
            rw [hs4_ra] at hs5pc; change s5.pc = 0x1128#64 at hs5pc
            have hfJal2 : fetch keygenImage s5 = some (.base (.JAL .x1 (BitVec.ofNat 21 0x8))) := by
              rw [CodeAt.fetch_at codeAt_KG_start 74 0x008000ef#32 rfl s5 hs5pc]; rfl
            have hstJal2 := Steps.of_jal_ra hfJal2
            set s5a := (s5.setReg .x1 (s5.pc + 4#64)).setPC (s5.pc + signExtend21 (BitVec.ofNat 21 0x8)) with hs5a
            have hs5a_pc : s5a.pc = 0x1130#64 := by
              change s5.pc + signExtend21 (BitVec.ofNat 21 0x8) = 0x1130#64; rw [hs5pc]; rfl
            have hs5a_ra : s5a.getReg .x1 = 0x112c#64 := by rw [hs5a, jal_getReg_x1, hs5pc]; rfl
            obtain ⟨s5b, hstHnm, hs5b_pc, hs5b_10, hs5b_11, hs5b_12, hregHnm, hmemHnm⟩ :=
              houtNodeM_spec houtMAt_KG s5a hs5a_pc ans
                (by rw [hs5a, jal_getMem]; exact hm0) (by rw [hs5a, jal_getMem]; exact hm8)
                (by rw [hs5a, jal_getMem]; exact hm16) (by rw [hs5a, jal_getMem]; exact hm24)
            rw [hs5a_ra] at hs5b_pc; change s5b.pc = 0x112c#64 at hs5b_pc
            have hsubPost : CodeAt keygenImage 0x112c#64 kgBlkMergePost := by
              simpa [kgBlkMergePost] using CodeAt.sub codeAt_KG_start 75 1 (by decide)
            have hstPost := symRun_reloc kgSymMergePost kgIndepMergePost hsubPost s5b hs5b_pc
              (by simp [Result.obligs, kgSymMergePost.res, Oblig.all])
            set s6 := kgSymMergePost.res.st.toState s5b (kgSymMergePost.res.pc.eval s5b + (0x112c#64 - 0x1000#64)) with hs6
            have hmemPost : ∀ a, s6.getMem a = s5b.getMem a := SymState.memEq_of_nil kgMemNilMergePost s5b _
            have hregPost : RegsPreserved [.x5] s5b s6 := SymState.regsPreserved (by decide) s5b _
            have hs5b_r : ∀ r : Reg, r ∉ [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x23,
                .x24, .x28] → s5b.getReg r = s3.getReg r := fun r hr => by
              rw [hregHnm r (fun hm => hr (reg_mem_of_subset rfl hm)), hs5a,
                jal_getReg_ne _ _ _ (fun h => hr (by subst h; decide)),
                hregHM r (fun hm => hr (reg_mem_of_subset rfl hm)), hs4e,
                jal_getReg_ne _ _ _ (fun h => hr (by subst h; decide)),
                hregMP r (fun hm => hr (reg_mem_of_subset rfl hm)),
                hregSC r (fun hm => hr (reg_mem_of_subset rfl hm))]
            have hs5b_23 : s5b.getReg .x23 = BitVec.ofNat 64 (k + 1) := by
              rw [hregHnm .x23 (by decide), hs5a, jal_getReg_ne _ _ _ (by decide),
                hregHM .x23 (by decide), hs4e, jal_getReg_ne _ _ _ (by decide)]
              simp [hs3b, kgSymMergePre.res, RegFile.get, E.eval, BinOp.eval, hs3a_23, bv_ofNat_add k 1]
            have hs5b_24 : s5b.getReg .x24 = BitVec.ofNat 64 p := by
              rw [hregHnm .x24 (by decide), hs5a, jal_getReg_ne _ _ _ (by decide),
                hregHM .x24 (by decide), hs4e, jal_getReg_ne _ _ _ (by decide)]
              simp [hs3b, kgSymMergePre.res, RegFile.get, E.eval, BinOp.eval, hs3a_24,
                show (1#64 : Word).toNat % 64 = 1 from rfl, hshr1]
            have hmem36 : MemEqOutside hashBufRange s3 s6 := fun a ha => by
              rw [hmemPost a, hmemHnm a, hs5a, jal_getMem, hmemHM a ha, hs4e, jal_getMem, hmemMP a, hmemSC a]
            refine (SimRun.of_steps_val (loNodeM ans) (Steps.of_eq (k' := 17) (c' := 26) ((hstJal2.trans hstHnm).trans hstPost) (by decide) (by decide))).conseq le_rfl ?_
            rintro v res c3b ⟨rfl, rfl, rfl⟩ _
            refine ⟨rfl, ?_,
              by rw [hregPost .x8 (by decide), hs5b_r .x8 (by decide), hs3_8],
              by rw [hregPost .x9 (by decide), hs5b_r .x9 (by decide), hs3_9],
              by rw [hregPost .x20 (by decide), hs5b_r .x20 (by decide), hs3_20],
              by rw [hregPost .x10 (by decide), hs5b_10],
              by rw [hregPost .x11 (by decide), hs5b_11],
              by rw [hregPost .x12 (by decide), hs5b_12],
              by rw [hregPost .x23 (by decide), hs5b_23],
              by rw [hregPost .x24 (by decide), hs5b_24],
              skSeedInMem_of_memEqOutside hsk3 hmem36 (by intro rng hrng; simp [hashBufRange] at hrng; subst hrng; decide),
              wbufTailZero_of_memEqOutside hz3 hmem36 (by intro rng hrng; simp [hashBufRange] at hrng; subst hrng; decide),
              mStackPreservedFrom_of_memEqOutside hmem36 (by intro rng hrng; simp [hashBufRange] at hrng; subst hrng; decide), rfl⟩
            simp only [hs6, SymState.toState_pc, kgSymMergePost.res, E.eval]; decide)).conseq (by decide) (by
          rintro s6 node c3 ⟨s5, ans, c3a, c3b, ⟨c3a', ⟨_, _, _, _, _, _, _, rfl⟩, _, rfl⟩, _,
            ⟨rfl, hpc6, h8_6, h9_6, h20_6, h10, h11, h12, h23, h24, hsk6, hz6, hmsp6, rfl⟩, _, rfl⟩ _
          refine ⟨hpc6, h8_6, h9_6, h20_6, h10, h11, h12, h23, h24, hsk6, hz6, hmsp6,
            by simp [ExecCost.add, kgSymStackCheck.res, kgSymMergePre.res],
            by simp [ExecCost.add, kgSymStackCheck.res, kgSymMergePre.res]; omega,
            by simp [ExecCost.add], by simp [ExecCost.add]⟩))
    -- 5. Combine everything and match `kgSubtreeIdeal skSeed (k + 1) p`!
    simp only [kgSubtreeIdeal, bind_assoc]
    simp only [bind_assoc, pure_bind] at hMerged
    have hge1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    refine hMerged.conseq (m₂ := kgSubSteps (k + 1)) (by simp only [kgSubSteps, hpow2]; omega) ?_
    rintro t node cost ⟨s3, lr, c12, c3, ⟨s2, l, c1, c2, hP1, _, hP2, _, rfl⟩, _, hP3, _, rfl⟩ _
    obtain ⟨_, _, _, _, _, _, _, hmsp02, hst1, hcyc1, hblk1, hcal1⟩ := hP1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hmsp23, hst2, hcyc2, hblk2, hcal2⟩ := hP2
    obtain ⟨hpcT, h8T, h9T, h20T, h10, h11, h12, h23, h24, hskT, hzT, hmsp3T, hst3, hcyc3, hblk3, hcal3⟩ := hP3
    have hmsp0T : MStackPreservedFrom (k + 1) s t := fun a ha => by
      rw [hmsp3T a ha, hmsp23 a ha, hmsp02 a ha]
    refine ⟨hpcT, h8T, h9T, h20T, h10, h11, h12, h23, h24, hskT, hzT, hmsp0T,
      by simp only [ExecCost.add, kgSubSteps, hpow2] at hst1 hst2 hst3 ⊢; omega,
      by simp only [ExecCost.add, kgSubCycles, hpow2, ORACLE_QUERY_RISCV_CYCLES] at hcyc1 hcyc2 hcyc3 ⊢; omega,
      by simp only [ExecCost.add, hblk1, hblk2, hblk3, hpow2]; omega,
      by simp only [ExecCost.add, hcal1, hcal2, hcal3, hpow2]; omega⟩

/-! ### Section 8: Top-Level `keygen` Refinement & Exported Theorems -/

private theorem pc_writeBytesAsWords (s : MachineState) (base : Word) (bs : List (BitVec 8)) :
    (s.writeBytesAsWords base bs).pc = s.pc := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
  | h bs ih =>
    cases bs with
    | nil => unfold MachineState.writeBytesAsWords; rfl
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      have hlen : ((b :: bs').drop 8).length < (b :: bs').length := by simp
      rw [ih _ hlen]; rfl

/-- `writeBytesAsWords` only stores words: every register keeps its value. -/
private theorem getReg_writeBytesAsWords (s : MachineState) (base : Word) (bs : List (BitVec 8)) (r : Reg) :
    (s.writeBytesAsWords base bs).getReg r = s.getReg r := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
  | h bs ih =>
    cases bs with
    | nil => unfold MachineState.writeBytesAsWords; rfl
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      have hlen : ((b :: bs').drop 8).length < (b :: bs').length := by simp
      rw [ih _ hlen]; rfl

theorem keygen_execSim (sk : SecretKey) :
    ExecSim
      (fun exec pk _blks calls =>
        exec.exit = .success ∧
        readOutput submission.sizes submission.layout .keygen exec.state = pk ∧
        exec.compressions = KEYGEN_COMPS ∧
        exec.cycles < CYCLE_LIMIT ∧
        calls = KEYGEN_CALLS)
      (Riscv.execute keygenImage CYCLE_LIMIT (initialState submission .keygen sk))
      (keygenIdeal sk) := by
  set s0 := initialState submission .keygen sk with hs0
  have hfold : s0 = ((Riscv.initialMachine.writeBytesAsWords
      (BitVec.ofNat 64 (Riscv.dataBase keygenImage)) keygenImage.data).writeBytesAsWords 0#64 (bytes sk)).setReg .x2
      (BitVec.ofNat 64 (Riscv.dataBase keygenImage)) := rfl
  have hs0pc : s0.pc = 0x1000#64 := by
    rw [hfold]; change (((Riscv.initialMachine.writeBytesAsWords _ _).writeBytesAsWords _ _)).pc = 0x1000#64
    rw [pc_writeBytesAsWords, pc_writeBytesAsWords]; rfl
  -- `s0 = x8` starts at `0`: `initialMachine` has all registers zero and `initialState` only loads
  -- memory and sets `sp = x2`, so the leaf counter needs no `li s0, 0`
  have hs0_8 : s0.getReg .x8 = 0#64 := by
    rw [hfold, MachineState.getReg_setReg_ne _ .x2 .x8 _ (by decide), getReg_writeBytesAsWords,
      getReg_writeBytesAsWords]; rfl
  have hsk0 : SkSeedInMem s0 (skSeedOf sk) := by
    have hbytes : ∀ i < 32, s0.getByte (0#64 + BitVec.ofNat 64 i) = sk.extractLsb' (8 * i) 8 := fun i hi => by
      rw [hfold]
      exact getByte_writeBytesAsWords_bytes _ 0#64 sk (by decide) (by decide) i hi
    refine ⟨?_, ?_⟩
    · simpa [skSeedOf] using getMem_of_getByte s0 0#64 sk (by decide) (by decide) hbytes 0 (by decide)
    · simpa [skSeedOf] using getMem_of_getByte s0 0#64 sk (by decide) (by decide) hbytes 1 (by decide)
  -- 1. Init (`0x1000 → 0x1008`): `s1 = 0x100000`, `s4 = 0x1000`
  have hsubInit : CodeAt keygenImage 0x1000#64 kgBlkInit := by
    simpa [kgBlkInit] using CodeAt.sub codeAt_KG_start 0 2 (by decide)
  have hstInit := symRun_reloc kgSymInit kgIndepInit hsubInit s0 hs0pc
    (by simp [Result.obligs, kgSymInit.res, Oblig.all])
  set s1 := kgSymInit.res.st.toState s0 (kgSymInit.res.pc.eval s0 + (0x1000#64 - 0x1000#64)) with hs1
  have hs1pc : s1.pc = 0x1008#64 := by simp only [hs1, SymState.toState_pc, kgSymInit.res, E.eval]; decide
  have hregInit : RegsPreserved [.x9, .x20] s0 s1 := SymState.regsPreserved (by decide) s0 _
  have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 (0 * 2 ^ 8) <<< 12 := by
    rw [hregInit .x8 (by decide), hs0_8]; decide
  have hs1_9 : s1.getReg .x9 = 0x100000#64 := by simp [hs1, kgSymInit.res, RegFile.get, E.eval]
  have hs1_20 : s1.getReg .x20 = 0x1000#64 := by simp [hs1, kgSymInit.res, RegFile.get, E.eval]
  have hmemInit : ∀ a, s1.getMem a = s0.getMem a := SymState.memEq_of_nil kgMemNilInit s0 _
  have hsk1 : SkSeedInMem s1 (skSeedOf sk) := ⟨by rw [hmemInit]; exact hsk0.1, by rw [hmemInit]; exact hsk0.2⟩
  -- `WBUF` words `41..46` start zero: `initialMachine` memory is zero, the keygen image has no
  -- data and the secret key occupies only `0x00..0x20`
  have hz0 : WbufTailZero s0 := fun j hj1 hj2 => by
    have ha := wbuf_word_toNat j (by omega)
    calc s0.getMem (ADDR_WBUF + BitVec.ofNat 64 (8 * j))
        = ((Riscv.initialMachine.writeBytesAsWords (BitVec.ofNat 64 (Riscv.dataBase keygenImage))
            keygenImage.data).writeBytesAsWords 0#64 (bytes sk)).getMem (ADDR_WBUF + BitVec.ofNat 64 (8 * j)) := by
          rw [hfold, MachineState.getMem_setReg]
      _ = (Riscv.initialMachine.writeBytesAsWords (BitVec.ofNat 64 (Riscv.dataBase keygenImage))
            keygenImage.data).getMem (ADDR_WBUF + BitVec.ofNat 64 (8 * j)) :=
          getMem_writeBytesAsWords_ne _ 0#64 (bytes sk) (ADDR_WBUF + BitVec.ofNat 64 (8 * j)) fun k hk heq => by
            have := congrArg BitVec.toNat heq
            simp [bytes] at hk
            rw [ha, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
            omega
      _ = Riscv.initialMachine.getMem (ADDR_WBUF + BitVec.ofNat 64 (8 * j)) :=
          getMem_writeBytesAsWords_ne _ _ [] _ fun k hk => absurd hk (by simp)
      _ = 0#64 := rfl
  have hz1 : WbufTailZero s1 := wbufTailZero_of_eq hz0 fun a _ _ => hmemInit a
  -- 2. Full 256-leaf tree (`k = 8, p = 0`)
  have hTree := kg_subtree_spec (skSeedOf sk) 8 0 le_rfl (by decide) s1 hs1pc hs1_8 hs1_9 hs1_20 hsk1 hz1
  -- 3. Bind the final `kg_stack_loop` pass (`s8 = 0` even: the level-8 root is pushed to
  -- `MSTACK[8] = 0x1880..0x1898` and never read back), `kg_leaf_next` fallthrough
  -- (`0xff000 + 0x1000 < 0x100000` false) + epilogue (`store PK`, `halt 0`)
  have hRun := (SimRun.steps_then hstInit hTree).bind (m₂ := 15)
    (ideal₂ := fun root => pure (packNode16 (packNodeM root)))
    (P₂ := fun _ root _ t pk c2 =>
      pk = packNode16 (packNodeM root) ∧
      t.pc = 0x10fc#64 ∧
      t.getReg .x5 = 1#64 ∧
      t.getReg .x10 = 0#64 ∧
      readOutput submission.sizes submission.layout .keygen t = pk ∧
      c2 = ⟨15, 15, 0, 0⟩) (fun s2 root _ hP _ => by
      obtain ⟨c', ⟨hs2pc, hs2_8, hs2_9, hs2_20, hs2_10, hs2_11, hs2_12, hs2_23, hs2_24, _, _, _, _, _, _, _⟩, _, _⟩ := hP
      have hsubSC : CodeAt keygenImage 0x10c0#64 kgBlkStackCheck := by
        simpa [kgBlkStackCheck] using CodeAt.sub codeAt_KG_start 48 4 (by decide)
      have hstSC := symRun_reloc kgSymStackCheck kgIndepStackCheck hsubSC s2 hs2pc
        (by simp [Result.obligs, kgSymStackCheck.res, Oblig.all])
      set s2a := kgSymStackCheck.res.st.toState s2 (kgSymStackCheck.res.pc.eval s2 + (0x10c0#64 - 0x1000#64)) with hs2a
      have hs2a_pc : s2a.pc = 0x10d0#64 := by
        simp only [hs2a, SymState.toState_pc, kgSymStackCheck.res, E.eval, BinOp.eval, CmpOp.eval, hs2_24]
        decide
      have hregSC : RegsPreserved [.x5, .x6] s2 s2a := SymState.regsPreserved (by decide) s2 _
      have hs2a_6 : s2a.getReg .x6 = 0x1100#64 := by
        simp only [hs2a, SymState.toState_getReg, kgSymStackCheck.res, RegFile.get, E.eval, BinOp.eval,
          hs2_20, hs2_23]
        decide
      have hsubSP : CodeAt keygenImage 0x10d0#64 kgBlkStackPush := by
        simpa [kgBlkStackPush] using CodeAt.sub codeAt_KG_start 52 3 (by decide)
      have hstSP := symRun_reloc kgSymStackPush kgIndepStackPush hsubSP s2a hs2a_pc
        (by (simp only [Result.obligs, kgSymStackPush.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs2a_6,
          BitVec.reduceAdd]); decide)
      set s2b := kgSymStackPush.res.st.toState s2a (kgSymStackPush.res.pc.eval s2a + (0x10d0#64 - 0x1000#64)) with hs2b
      have hs2b_pc : s2b.pc = 0x10dc#64 := by simp only [hs2b, SymState.toState_pc, kgSymStackPush.res, E.eval]; decide
      have hregSP : RegsPreserved [.x5, .x6] s2a s2b := SymState.regsPreserved (by decide) s2a _
      have hs2b_r : ∀ r : Reg, r ∉ [.x5, .x6] → s2b.getReg r = s2.getReg r := fun r hr => by
        rw [hregSP r hr, hregSC r hr]
      have hsubLN : CodeAt keygenImage 0x10dc#64 kgBlkLeafNext := by
        simpa [kgBlkLeafNext] using CodeAt.sub codeAt_KG_start 55 2 (by decide)
      have hstLN := symRun_reloc kgSymLeafNext kgIndepLeafNext hsubLN s2b hs2b_pc
        (by simp [Result.obligs, kgSymLeafNext.res, Oblig.all])
      set s2c := kgSymLeafNext.res.st.toState s2b (kgSymLeafNext.res.pc.eval s2b + (0x10dc#64 - 0x1000#64)) with hs2c
      have hs2c_pc : s2c.pc = 0x10e4#64 := by
        simp only [hs2c, SymState.toState_pc, kgSymLeafNext.res, E.eval, BinOp.eval, CmpOp.eval,
          hs2b_r .x8 (by decide), hs2b_r .x9 (by decide), hs2b_r .x20 (by decide), hs2_8, hs2_9, hs2_20]
        decide
      have hregLN : RegsPreserved [.x8] s2b s2c := SymState.regsPreserved (by decide) s2b _
      have hsubEp : CodeAt keygenImage 0x10e4#64 kgBlkEp := by
        simpa [kgBlkEp] using CodeAt.sub codeAt_KG_start 57 6 (by decide)
      have hstEp := symRun_reloc kgSymEp kgIndepEp hsubEp s2c hs2c_pc
        (by simp [Result.obligs, kgSymEp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval])
      set t := kgSymEp.res.st.toState s2c (kgSymEp.res.pc.eval s2c + (0x10e4#64 - 0x1000#64)) with ht
      have ht_pc : t.pc = 0x10fc#64 := by simp only [ht, SymState.toState_pc, kgSymEp.res, E.eval]; decide
      have ht_5 : t.getReg .x5 = 1#64 := by simp [ht, kgSymEp.res, RegFile.get, E.eval]
      have ht_10 : t.getReg .x10 = 0#64 := by simp [ht, kgSymEp.res, RegFile.get, E.eval]
      have hs2c_10 : s2c.getReg .x10 = root.1 := by
        rw [hregLN .x10 (by decide), hs2b_r .x10 (by decide), hs2_10]
      have hs2c_11 : s2c.getReg .x11 = root.2.1.zeroExtend 64 := by
        rw [hregLN .x11 (by decide), hs2b_r .x11 (by decide), hs2_11]
      have hs2c_12 : s2c.getReg .x12 = quint64 root.2.2 := by
        rw [hregLN .x12 (by decide), hs2b_r .x12 (by decide), hs2_12]
      have ht_pk0 : t.getMem 0x20#64 = (packNodeM root).1 := by
        simp [ht, SymState.toState_getMem, kgSymEp.res, memEval, Addr.eval, E.eval, hs2c_10, packNodeM]
      have ht_pk8 : t.getMem 0x28#64 = (packNodeM root).2 := by
        simp only [ht, SymState.toState_getMem, kgSymEp.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hs2c_11, hs2c_12, packNodeM, quint64,
          show (61#64 : Word).toNat % 64 = 61 from rfl, ↓reduceIte]
      have hread : readOutput submission.sizes submission.layout .keygen t = packNode16 (packNodeM root) := by
        change readBuffer t (0x20#64).toNat (8 * 2) = packNode16 (packNodeM root)
        rw [readBuffer_eq_packWords t 0x20#64 2 (by decide) (by decide)]
        have hw := Requests.unpackWord_packWords (fun j : Fin 2 => t.getMem (0x20#64 + BitVec.ofNat 64 (8 * j.val)))
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [packNode16, BitVec.getLsbD_append]
        by_cases h64 : i < 64
        · have h0 := congrArg (fun w : Word => w.getLsbD i) (hw ⟨0, by decide⟩)
          simp only [Requests.unpackWord, BitVec.getLsbD_extractLsb', h64, decide_true, Bool.true_and,
            Nat.mul_zero, Nat.zero_add, show (0x20#64 : Word) + BitVec.ofNat 64 0 = 0x20#64 from rfl, ht_pk0] at h0
          simpa [h64] using h0
        · have hlt64 : i - 64 < 64 := by omega
          have h1 := congrArg (fun w : Word => w.getLsbD (i - 64)) (hw ⟨1, by decide⟩)
          simp only [Requests.unpackWord, BitVec.getLsbD_extractLsb', hlt64, decide_true, Bool.true_and,
            show 64 * 1 + (i - 64) = i by omega, show (0x20#64 : Word) + BitVec.ofNat 64 8 = 0x28#64 from rfl, ht_pk8] at h1
          simpa [h64] using h1
      refine (SimRun.of_steps_val (packNode16 (packNodeM root))
        (Steps.of_eq (k' := 15) (c' := 15) (((hstSC.trans hstSP).trans hstLN).trans hstEp) (by decide) (by decide))).conseq le_rfl ?_
      rintro v pk c2 ⟨rfl, rfl, rfl⟩ _
      exact ⟨rfl, ht_pc, ht_5, ht_10, hread, rfl⟩)
  -- 4. Halt at `0x10fc` (`ecall` with `t0 = 1, a0 = 0`)
  exact hRun.halt (by simp only [kgSymInit.res, kgSubSteps, CYCLE_LIMIT]; omega) (by
    rintro t pk c ⟨s2, root, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, _, _, _, _, _, _, hst1, hcyc1, hblk1, hcal1⟩, _, rfl⟩, _,
      ⟨rfl, htpc, ht5, ht10, hread, rfl⟩, _, rfl⟩ _
    have hf : fetch keygenImage t = some (.base .ECALL) := by
      rw [CodeAt.fetch_at codeAt_KG_start 63 0x00000073#32 rfl t htpc, decode_ecall]
    have hcycLt : c1'.cycles + kgSymInit.res.cycles + 15 + 1 < CYCLE_LIMIT := by
      simp only [kgSymInit.res, kgSubCycles, ORACLE_QUERY_RISCV_CYCLES, CYCLE_LIMIT] at hcyc1 ⊢; omega
    refine ⟨hf, ht5, ?_, hread, ?_, ?_, ?_⟩
    · simp [ht10]
    · simp [ExecCost.add, hblk1, KEYGEN_COMPS]
    · simp [ExecCost.add]; omega
    · simp [ExecCost.add, hcal1, KEYGEN_CALLS])

private theorem eval_run_output (sub : Submission) (prog : Program) (inp : Input sub.sizes prog) (h : Hash) :
    (evalWithAnswerFn h (sub.run prog inp)).output =
      let e := evalWithAnswerFn h (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp))
      if e.exit = .success then some (readOutput sub.sizes sub.layout prog e.state) else none := by
  unfold Submission.run; simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem eval_run_compressions (sub : Submission) (prog : Program) (inp : Input sub.sizes prog) (h : Hash) :
    (evalWithAnswerFn h (sub.run prog inp)).compressions =
      (evalWithAnswerFn h (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp))).compressions := by
  unfold Submission.run; simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem hashCalls_run (sub : Submission) (prog : Program) (inp : Input sub.sizes prog) (h : Hash) :
    Spec.hashCalls h (sub.run prog inp) =
      Spec.hashCalls h (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp)) := by
  unfold Submission.run; rw [hashCalls_bind]; simp only [hashCalls_pure, Nat.add_zero]

private theorem allQueriesBounded_run (sub : Submission) (prog : Program) (inp : Input sub.sizes prog)
    (hb : AllQueriesBounded (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp))) :
    AllQueriesBounded (sub.run prog inp) := by
  unfold Submission.run; exact allQueriesBounded_bind hb fun _ => trivial

theorem keygen_output (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (submission.run .keygen sk)).output = some (keygenF h sk) := by
  have h1 := eval_run_output submission .keygen sk h
  have himg : submission.image .keygen = keygenImage := rfl
  rw [himg] at h1
  obtain ⟨hexit, hread, _, _, _⟩ := (keygen_execSim sk).eval h
  rw [h1]; dsimp only; rw [hexit, if_pos rfl, hread]; exact congrArg some (evalWithAnswerFn_keygenIdeal h sk)

theorem keygen_compressions (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (submission.run .keygen sk)).compressions = KEYGEN_COMPS := by
  have h1 := eval_run_compressions submission .keygen sk h
  have himg : submission.image .keygen = keygenImage := rfl
  rw [himg] at h1
  exact h1.trans ((keygen_execSim sk).eval h).2.2.1

theorem keygen_calls (h : Hash) (sk : SecretKey) :
    Spec.hashCalls h (submission.run .keygen sk) = KEYGEN_CALLS := by
  have h1 := hashCalls_run submission .keygen sk h
  have himg : submission.image .keygen = keygenImage := rfl
  rw [himg] at h1
  exact h1.trans (((keygen_execSim sk).hashCalls_eq h).trans ((keygen_execSim sk).eval h).2.2.2.2)

theorem keygen_bounded (sk : SecretKey) : AllQueriesBounded (submission.run .keygen sk) := by
  apply allQueriesBounded_run submission .keygen sk
  have himg : submission.image .keygen = keygenImage := rfl
  rw [himg]
  exact (keygen_execSim sk).allQueriesBounded (keygenIdeal_bounded sk)

theorem keygen_termination (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (Riscv.execute (submission.image .keygen) CYCLE_LIMIT
      (initialState submission .keygen sk))).exit = .success := by
  have himg : submission.image .keygen = keygenImage := rfl
  rw [himg]
  exact ((keygen_execSim sk).eval h).1

end ShrincsGolfCandidate.F5_2871.Machine.KeygenProof
