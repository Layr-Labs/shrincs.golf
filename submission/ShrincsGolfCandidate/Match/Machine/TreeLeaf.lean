import ShrincsGolfCandidate.Match.Machine.TreeLeafOpen
import ShrincsGolfCandidate.Match.Machine.IfaceSign

/-! # Sign leaf tips (`CODE_SG_ht_leaf_tips`): fast (`htLeafTipsM`) and save-all (`htLeafSaveAllM`) -/

namespace ShrincsGolfCandidate.S2769.Machine.SgLeaf

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.S2769.Scheme.Fold (wireFoldLeafN foldChainM foldChainAllM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.FieldRun
open ShrincsGolfCandidate.S2769.Machine.HtS ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Non-dependent wrapper for 64-byte H0-LN leaf hash blocks -/

def leafBlkW (l tree lf w : Nat) (ys : List Node) : Word :=
  unpackWord (wireFoldLeafN l tree lf 0 ys).2 w

theorem wireFoldLeafN_word (l tree lf nc : Nat) (ys : List Node) (hlen : ys.length = 3) (j : Nat) (hj : j < 8) :
    unpackWord (wireFoldLeafN l tree lf nc ys).2 j =
      if j = 0 then packHdr0 0 KIND_WOTS_LEAF l lf 0 nc (hiMaskOf ys)
      else if j = 1 then BitVec.ofNat 64 tree
      else if (j - 2) % 2 = 0 then nodeLo0 (ys.getD ((j - 2) / 2) 0)
      else nodeLo1 (ys.getD ((j - 2) / 2) 0) := by
  have hys3 : [ys.getD 0 0, ys.getD 1 0, ys.getD 2 0] = ys := by
    rcases ys with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp_all
  unfold wireFoldLeafN; rw [hys3]; unfold wireCircuit
  rw [query_word 1 le_rfl _ hj]
  rcases j with _ | _ | k
  · rfl
  · rfl
  · simp only [show ¬(k + 2 = 0) by omega, show ¬(k + 2 = 1) by omega, ↓reduceIte, show k + 2 - 2 = k by omega]
    unfold nodesPayloadWord
    have hk : k / 2 < ys.length := by omega
    rw [List.getElem?_eq_getElem hk, List.getD_eq_getElem _ _ hk]

/-! ### Symbolic blocks of `CODE_SG_ht_leaf_tips` (87 insns) -/

private abbrev LT (k : Nat) : Word := SG_PC_ht_leaf_tips + BitVec.ofNat 64 (4 * k)
private abbrev ltC (i n : Nat) : List (BitVec 32) := (CODE_SG_ht_leaf_tips.drop i).take n
shrincs_block ltP1 := symRun { noAlias := true } (ltC 2 11) (LT 2) 30
shrincs_block ltP2 := symRun {} (ltC 16 4) (LT 16) 30
shrincs_block ltA := symRun {} (ltC 20 6) (LT 20) 30
shrincs_block ltBr := symRun {} (ltC 27 1) (LT 27) 30
shrincs_block ltFast := symRun {} (ltC 28 6) (LT 28) 30
shrincs_block ltJ := symRun {} (ltC 35 1) (LT 35) 30
shrincs_block ltSav0 := symRun { noAlias := true } (ltC 36 8) (LT 36) 30
shrincs_block ltStA := symRun {} (ltC 44 6) (LT 44) 30
shrincs_block ltStB := symRun { noAlias := true } (ltC 51 6) (LT 51) 30
shrincs_block ltDone := symRun { noAlias := true } (ltC 57 8) (LT 57) 30
shrincs_block ltFB0 := symRun {} (ltC 65 1) (LT 65) 30
shrincs_block ltCp0 := symRun {} (ltC 67 4) (LT 67) 30
shrincs_block ltCp1 := symRun { noAlias := true } (ltC 71 14) (LT 71) 30
shrincs_block ltE := symRun {} (ltC 85 2) (LT 85) 30

private theorem lt_steps (k n : Nat) {cfg} {r : Result} (h : symRun cfg (ltC k n) (LT k) 30 = some r)
    (hin : k + n ≤ CODE_SG_ht_leaf_tips.length) (s : MachineState) (hpc : s.pc = LT k) (ho : r.obligs s) :
    Steps signImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (CodeAt.sub codeAt_SG_ht_leaf_tips k n hin) s hpc ho

private def ltClob : List Reg :=
  callerClob ++ [.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]

private def saveEnd (saveBuf l : Nat) : Nat :=
  if saveBuf = 0 then 0 else saveBuf + 32 * htL l * htW l

private def ltRunM (l tree lf c : Nat) (es : List Node) (st n : Nat) (x : Node) : OracleComp HashSpec Node :=
  if c < foldA l then htChainM l tree lf c st n x else foldChainM l tree lf c es st n x

private def ltRunAllM (l tree lf c : Nat) (es : List Node) (st n : Nat) (x : Node) : OracleComp HashSpec (Node × List Node) :=
  if c < foldA l then htChainAllM l tree lf c st n x else foldChainAllM l tree lf c es st n x

private def ltRt (l c r a b : Nat) : Prop :=
  (c < foldA l ∧ r = 32 ∧ a = 21 ∧ b = 23) ∨
  (c = foldA l ∧ r = 221 ∧ a = 26 ∧ b = 28) ∨
  (foldA l < c ∧ r = 45 ∧ a = 26 ∧ b = 28)

private theorem lt_runFold {s : MachineState} {l tree lf c st n r a b : Nat} {x : Node} {es : List Node} {ret : Word}
    (hl : l < 4) (hc : c < htL l) (hsn : st + n < htW l) (hpc : s.pc = SG_PC_run_fold) (hgp : s.getReg .x3 = 0x1000#64)
    (hret : s.getReg .x1 &&& ~~~1#64 = ret) (harg : ChainArgs s l tree lf c st n x) (hR : ltRt l c r a b)
    (hhi : foldA l ≤ c → es.length = foldA l ∧ (if c = foldA l then EndsIn s l es else PairBlk s l tree es)) :
    SimRun signImage s (ltRunM l tree lf c es st n x) (r + a * n) (fun u y k =>
      u.pc = ret ∧ NodeRegs u .x10 .x11 .x12 y ∧ RegsPreserved callerClob s u ∧
      MemEqOutside [(0x1000, 0x1060), (0x3600, 0x38d0)] s u ∧ (foldA l ≤ c → PairBlk u l tree es) ∧ Cost k (r + b * n) n) := by
  have hbd := TreeT.htL_bd hl
  by_cases hlt : c < foldA l
  · simp only [ltRunM, if_pos hlt]
    obtain ⟨-, rfl, rfl, rfl⟩ | ⟨z, -⟩ | ⟨z, -⟩ := hR
    · refine (runFoldLow_SG s l tree lf c st n x hpc hgp hl hlt (by omega) harg).conseq (by omega) ?_
      rintro u y k ⟨hnd, ⟨hu1, hu2, hu3⟩, hkc⟩ _
      exact ⟨hu1.trans hret, hnd, fun r hr => hu2 r (by revert hr; cases r <;> decide),
        fun a ha => hu3 a (by rngat ha; rng; exact ha.1), fun h => absurd h (by omega), HtS.cost_mono hkc (by omega) le_rfl⟩
    all_goals omega
  · simp only [ltRunM, if_neg hlt]
    obtain ⟨helen, hFP⟩ := hhi (by omega)
    have hC : r = 1 + foldC l c ∧ a = 26 ∧ b = 28 := by
      unfold foldC
      rcases hR with ⟨z, -⟩ | ⟨z, rfl, rfl, rfl⟩ | ⟨z, rfl, rfl, rfl⟩
      · omega
      · rw [if_pos z]; exact ⟨rfl, rfl, rfl⟩
      · rw [if_neg (by omega)]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨rfl, rfl, rfl⟩ := hC
    refine (runFoldHigh_SG s l tree lf c st n x es hpc hgp hl (by omega) hc (by omega) helen harg hFP).conseq (by omega) ?_
    rintro u y k ⟨hnd, hpb, ⟨hu1, hu2, hu3⟩, hkc⟩ _
    exact ⟨hu1.trans hret, hnd, fun r hr => hu2 r (by revert hr; cases r <;> decide), hu3, fun _ => hpb, HtS.cost_mono hkc (by omega) le_rfl⟩

private theorem ltRunAll_succ (l tree lf c : Nat) (es : List Node) (st n : Nat) (x : Node) :
    ltRunAllM l tree lf c es st (n + 1) x =
      ltRunM l tree lf c es st 1 x >>= fun y => (fun p => (p.1, x :: p.2)) <$> ltRunAllM l tree lf c es (st + 1) n y := by
  by_cases hlt : c < foldA l
  · simp only [ltRunAllM, ltRunM, if_pos hlt, htChainAllM, htChainM, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  · simp only [ltRunAllM, ltRunM, if_neg hlt, foldChainAllM, foldChainM, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]

private structure LtInv (F l tree lf saveBuf dst : Nat) (cb : Word) (s : MachineState)
    (c : Nat) (xs : List Node) (saved : List (List Node)) (t : MachineState) : Prop where
  pc : t.pc = if c < htL l then LT 20 else LT 65
  r2 : t.getReg .x2 = BitVec.ofNat 64 F
  r3 : t.getReg .x3 = 0x1000#64
  r8 : t.getReg .x8 = BitVec.ofNat 64 l
  r9 : t.getReg .x9 = BitVec.ofNat 64 tree
  r18 : t.getReg .x18 = BitVec.ofNat 64 lf
  r19 : t.getReg .x19 = BitVec.ofNat 64 saveBuf
  r20 : t.getReg .x20 = BitVec.ofNat 64 (htL l)
  r21 : t.getReg .x21 = BitVec.ofNat 64 (htW l - 1)
  r22 : t.getReg .x22 = cb
  r23 : t.getReg .x23 = (BitVec.ofNat 64 l <<< 12) ||| (BitVec.ofNat 64 lf <<< 16)
  r24 : t.getReg .x24 = BitVec.ofNat 64 (hiMaskOf xs)
  r27 : t.getReg .x27 = BitVec.ofNat 64 c
  keep : RegsPreserved ltClob s t
  sav : sgSaved0 F s t
  dstSlot : t.getMem (BitVec.ofNat 64 (F + 112)) = BitVec.ofNat 64 dst
  mem : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (F - 32, F + 120), (saveBuf, saveEnd saveBuf l)] s t
  len : xs.length = c
  ends : ∀ j < c, t.getMem (BitVec.ofNat 64 (0x1610 + 16 * j)) = nodeLo0 (xs.getD j 0) ∧
                  t.getMem (BitVec.ofNat 64 (0x1618 + 16 * j)) = nodeLo1 (xs.getD j 0)
  z19 : c ≤ foldA l → t.getMem (BitVec.ofNat 64 (0x1610 + 16 * foldA l)) = 0#64 ∧
                      t.getMem (BitVec.ofNat 64 (0x1618 + 16 * foldA l)) = 0#64
  pairs : foldA l < c → PairBlk t l tree (xs.take (foldA l))
  savLen : saveBuf ≠ 0 → saved.length = c
  savMem : saveBuf ≠ 0 → ∀ j < c, ∀ st < htW l, NodeAt t (BitVec.ofNat 64 (saveBuf + 32 * (htW l * j + st))) ((saved.getD j []).getD st 0)

/-! ### Common prefix: `LT 20..26` (`poly_at`) + `LT 27` (`bne x19`) -/

private theorem lt_pre_poly {F l tree lf saveBuf dst : Nat} {cb : Word} {cs : List Nat} {s : MachineState}
    (hl : l < 4) (hlf : lf < htN l) (hF8 : F % 8 = 0) (hFlo : 0x200020 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES)
    (hsb : saveBuf = 0 ∨ (saveBuf % 32 = 0 ∧ 0x70000 ≤ saveBuf ∧ saveBuf + 32 * htL l * htW l ≤ 0x90000))
    (hcb : CBuf cb) (hcs : CoefAt s cb cs)
    {c : Nat} {xs : List Node} {saved : List (List Node)} {t : MachineState}
    (hc : c < htL l) (I : LtInv F l tree lf saveBuf dst cb s c xs saved t) :
    ∃ t4 kp cyp, kp ≤ 540 ∧ cyp ≤ 760 ∧ Steps signImage t (6 + 1 + kp + 1) (9 + 1 + cyp + 1) t4 ∧
      t4.pc = (if saveBuf = 0 then LT 28 else LT 36) ∧
      NodeRegs t4 .x10 .x11 .x12 (startOf cs lf c) ∧
      RegsPreserved callerClob t t4 ∧ MemEqOutside [(F - 32, F)] t t4 := by
  have hbd := TreeT.htL_bd hl
  have hN := TreeT.htN_bd hl
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hcb_lo : 0x4100 ≤ cb.toNat ∧ cb.toNat + 296 ≤ 0x4830 := by rcases hcb with rfl | rfl | rfl <;> decide
  have sA := lt_steps 20 6 ltA (by decide) t (by rw [I.pc, if_pos hc]) trivial
  set t1 := ltA.res.toState t
  have rA : RegsPreserved [.x5, .x10, .x11] t t1 := SymState.regsPreserved rfl t _
  have mA : ∀ x, t1.getMem x = t.getMem x := SymState.memEq_of_nil rfl t _
  have hcallP : CallAt signImage (LT 26) SG_PC_poly_at := ⟨0xbe4fe0ef#32, _, CodeAt.sub codeAt_SG_ht_leaf_tips 26 1 (by decide +kernel), rfl, by decide⟩
  obtain ⟨t2, sCP, pCP, raP, rCP, mCP⟩ := call_step hcallP t1 (by dsimp only [t1]; ev [ltA.res])
  have r02 : RegsPreserved [.x1, .x5, .x10, .x11] t t2 := rA.trans rCP (by decide) (by decide)
  have m02 : ∀ x, t2.getMem x = t.getMem x := fun x => (mCP x).trans (mA x)
  have hx10_2 : t2.getReg .x10 = BitVec.ofNat 64 ((lf % 4) * 22 + c + 1) := by
    rw [rCP .x10 (by decide)]; dsimp only [t1]; ev [ltA.res, I.r18, I.r27]
    have h1 : (BitVec.ofNat 64 lf &&& 3#64) = BitVec.ofNat 64 (lf % 4) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega), show (3#64 : Word).toNat = 2 ^ 2 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod, bv_ofNat_toNat_of_lt (by omega)]
    have h2 : BitVec.ofNat 64 (lf % 4) * 22#64 = BitVec.ofNat 64 ((lf % 4) * 22) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, bv_ofNat_toNat_of_lt (by omega), show (22#64 : Word).toNat = 22 from rfl,
          Nat.mod_eq_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    rw [h1, h2, bv_ofNat_add, show 1#64 = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have hcs2 : CoefAt t2 cb cs := TreeT.coef_keep (fun x hx => (m02 x).trans (I.mem x hx)) hcs hcb (by
    intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · omega
    · rcases hsb with rfl | ⟨_, hlo, hhi⟩
      · simp only [saveEnd, ↓reduceIte]; omega
      · have hnz : saveBuf ≠ 0 := by omega
        simp only [saveEnd, if_neg hnz]; omega)
  have ht2sp : (t2.getReg .x2).toNat = F := by rw [r02 .x2 (by decide), I.r2, bv_ofNat_toNat_of_lt (by omega)]
  have hsp2 : StackOK t2 32 := ⟨by rw [ht2sp]; exact hF8, by rw [ht2sp]; omega, by rw [ht2sp]; omega⟩
  obtain ⟨t3, kp, cyp, hkp, hcyp, sPoly, ndStart, ⟨p3, rPoly, mPoly⟩⟩ :=
    polyAt_spec fieldSG t2 pCP ((lf % 4) * 22 + c + 1) cb cs (by omega) hcb hcs2 hsp2 hx10_2 ((rCP .x11 (by decide)).trans (by dsimp only [t1]; ev [ltA.res, I.r22]))
  have hstart : BitVec.ofNat 129 (polyAt ((lf % 4) * 22 + c + 1) cs) = startOf cs lf c := by
    unfold startOf; rw [show L_MAX = 22 from rfl, Nat.mul_comm]
  rw [hstart] at ndStart
  have r03 : RegsPreserved callerClob t t3 := r02.trans rPoly (by decide) (fun _ h => h)
  have m03 : MemEqOutside [(F - 32, F)] t t3 := fun x hx => by
    rw [mPoly x (by simp only [stk, ht2sp]; exact hx), m02]
  have sBr := lt_steps 27 1 ltBr (by decide) t3 (by rw [p3, raP]; decide) trivial
  set t4 := ltBr.res.toState t3
  have rBr : ∀ r, t4.getReg r = t3.getReg r := fun r => SymState.regsPreserved (clob := []) rfl t3 _ r (by simp)
  have mBr : ∀ x, t4.getMem x = t3.getMem x := SymState.memEq_of_nil rfl t3 _
  have r19_3 : t3.getReg .x19 = BitVec.ofNat 64 saveBuf := (r03 .x19 (by decide)).trans I.r19
  have p4 : t4.pc = if saveBuf = 0 then LT 28 else LT 36 := by
    dsimp only [t4]; ev [ltBr.res, r19_3]
    have hsb_lt : saveBuf < 2 ^ 64 := by rcases hsb with rfl | ⟨_, _, _⟩ <;> omega
    by_cases hz : saveBuf = 0
    · subst hz; rw [if_pos rfl, if_neg (by decide)]
    · have hne : BitVec.ofNat 64 saveBuf ≠ 0#64 := fun e => hz (by
        have := congrArg BitVec.toNat e; rw [bv_ofNat_toNat_of_lt hsb_lt] at this; exact this)
      rw [if_neg hz, if_pos (by simp [hne])]
  refine ⟨t4, kp, cyp, hkp, hcyp, (((sA.trans sCP).trans sPoly).trans sBr).of_eq
      (by simp only [ltA.res, ltBr.res]) (by simp only [ltA.res, ltBr.res]), p4,
    ⟨(rBr .x10).trans ndStart.1, (rBr .x11).trans ndStart.2.1, (rBr .x12).trans ndStart.2.2⟩,
    fun r hr => (rBr r).trans (r03 r hr), fun x hx => (mBr x).trans (m03 x hx)⟩

/-! ### Common `ch_done` tail `LT 57..64` -/

private theorem lt_done_step {F l tree lf saveBuf dst : Nat} {cb : Word} {s : MachineState}
    (hl : l < 4) (hFlo : 0x200020 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES)
    (hsb : saveBuf = 0 ∨ (saveBuf % 32 = 0 ∧ 0x70000 ≤ saveBuf ∧ saveBuf + 32 * htL l * htW l ≤ 0x90000))
    {c : Nat} {xs : List Node} {saved : List (List Node)} {t t9 : MachineState} {fin : Node} {row : List Node}
    (hc : c < htL l) (I : LtInv F l tree lf saveBuf dst cb s c xs saved t)
    (p9 : t9.pc = LT 57) (ndFin : NodeRegs t9 .x10 .x11 .x12 fin)
    (r09 : RegsPreserved (callerClob ++ [.x25, .x26]) t t9)
    (m09 : MemEqOutside [(0x1000, 0x1060), (0x3600, 0x38d0), (F - 32, F), (saveBuf, saveEnd saveBuf l)] t t9)
    (hpb9 : foldA l ≤ c → PairBlk t9 l tree (xs.take (foldA l)))
    (hsav9 : saveBuf ≠ 0 → ∀ st < htW l, NodeAt t9 (BitVec.ofNat 64 (saveBuf + 32 * (htW l * c + st))) (row.getD st 0))
    (hsavOld : saveBuf ≠ 0 → ∀ j < c, ∀ st < htW l, NodeAt t9 (BitVec.ofNat 64 (saveBuf + 32 * (htW l * j + st))) ((saved.getD j []).getD st 0)) :
    ∃ t10, Steps signImage t9 8 8 t10 ∧
      LtInv F l tree lf saveBuf dst cb s (c + 1) (xs ++ [fin]) (saved ++ [row]) t10 := by
  have hbd := TreeT.htL_bd hl
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have r3_9 : t9.getReg .x3 = 0x1000#64 := (r09 .x3 (by decide)).trans I.r3
  have r20_9 : t9.getReg .x20 = BitVec.ofNat 64 (htL l) := (r09 .x20 (by decide)).trans I.r20
  have r24_9 : t9.getReg .x24 = BitVec.ofNat 64 (hiMaskOf xs) := (r09 .x24 (by decide)).trans I.r24
  have r27_9 : t9.getReg .x27 = BitVec.ofNat 64 c := (r09 .x27 (by decide)).trans I.r27
  have e4c : BitVec.ofNat 64 c <<< 4 = BitVec.ofNat 64 (16 * c) := by rw [bv_shl_ofNat_eq c 4 (by decide) (by omega)]; congr 1; omega
  have sD := lt_steps 57 8 ltDone (by decide) t9 p9 (by
    ev [ltDone.res, r3_9, r27_9, sh4, e4c, show 4096 + 16 * c + 1552 = 0x1610 + 16 * c by omega, show 4096 + 16 * c + 1560 = 0x1618 + 16 * c by omega]
    exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩)
  set t10 := ltDone.res.toState t9
  have rD : RegsPreserved [.x5, .x6, .x24, .x27] t9 t10 := SymState.regsPreserved rfl t9 _
  have mD : MemEqOutside [(0x1610 + 16 * c, 0x1610 + 16 * c + 16)] t9 t10 := memOne (by omega) fun a ha => by
    dsimp only [t10]; ev [ltDone.res, r3_9, r27_9, sh4, e4c, show 4096 + 16 * c + 1552 = 0x1610 + 16 * c by omega, show 4096 + 16 * c + 1560 = 0x1618 + 16 * c by omega]
    rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega))]
  have rAll : RegsPreserved ltClob t t10 := r09.trans rD (by decide) (by decide)
  have M10 : MemEqOutside [(0x1000, 0x1060), (0x1610 + 16 * c, 0x1610 + 16 * c + 16), (0x3600, 0x38d0), (F - 32, F), (saveBuf, saveEnd saveBuf l)] t t10 := fun a ha => by
    rngat ha
    rw [mD a (by rng; exact ha.2.1), m09 a (by rng; exact ⟨ha.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2⟩)]
  have p10 : t10.pc = if c + 1 < htL l then LT 20 else LT 65 := by
    dsimp only [t10]; ev [ltDone.res, r27_9, r20_9]
    rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    by_cases hlt : c + 1 < htL l <;> simp [hlt] <;> decide
  have r24_10 : t10.getReg .x24 = BitVec.ofNat 64 (hiMaskOf (xs ++ [fin])) := by
    dsimp only [t10]; ev [ltDone.res, r24_9, r27_9, ndFin.2.2]
    rw [show (BitVec.ofNat 64 c).toNat % 64 = c by rw [bv_ofNat_toNat_of_lt (by omega)]; omega, show c = xs.length from I.len.symm]
    exact hiMaskOf_or_append xs fin (by have := I.len; omega)
  have r27_10 : t10.getReg .x27 = BitVec.ofNat 64 (c + 1) := by dsimp only [t10]; ev [ltDone.res, r27_9]
  have hfin10 : t10.getMem (BitVec.ofNat 64 (0x1610 + 16 * c)) = nodeLo0 fin ∧ t10.getMem (BitVec.ofNat 64 (0x1618 + 16 * c)) = nodeLo1 fin := by
    constructor
    · have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.bin .add (.reg .x3) (.bin .sll (.reg .x27) (.c 4#64))), 1552#64⟩) (ws := ltDone.res.st.mem) rfl t9 (by simp)
      dsimp only [t10]; rw [Result.toState, SymState.toState_getMem]
      simp only [Addr.eval, E.eval, BinOp.eval, r3_9, r27_9, sh4, e4c, show (0x1000#64 : Word) = BitVec.ofNat 64 0x1000 from rfl,
        show (1552#64 : Word) = BitVec.ofNat 64 1552 from rfl, bv_ofNat_add, show 0x1000 + 16 * c + 1552 = 0x1610 + 16 * c by omega] at h
      exact h.trans ndFin.1
    · have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.bin .add (.reg .x3) (.bin .sll (.reg .x27) (.c 4#64))), 1560#64⟩) (ws := ltDone.res.st.mem) rfl t9 (by simp)
      dsimp only [t10]; rw [Result.toState, SymState.toState_getMem]
      simp only [Addr.eval, E.eval, BinOp.eval, r3_9, r27_9, sh4, e4c, show (0x1000#64 : Word) = BitVec.ofNat 64 0x1000 from rfl,
        show (1560#64 : Word) = BitVec.ofNat 64 1560 from rfl, bv_ofNat_add, show 0x1000 + 16 * c + 1560 = 0x1618 + 16 * c by omega] at h
      exact h.trans ndFin.2.1
  have hse_bd : (saveBuf = 0 ∧ saveEnd saveBuf l = 0) ∨ (0x70000 ≤ saveBuf ∧ saveEnd saveBuf l ≤ 0x90000) := by
    rcases hsb with rfl | ⟨_, hlo, hhi⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · have hnz : saveBuf ≠ 0 := by omega
      exact Or.inr ⟨hlo, by simp only [saveEnd, if_neg hnz]; omega⟩
  refine ⟨t10, sD, ⟨p10,
    (rD .x2 (by decide)).trans ((r09 .x2 (by decide)).trans I.r2), (rD .x3 (by decide)).trans r3_9,
    (rD .x8 (by decide)).trans ((r09 .x8 (by decide)).trans I.r8), (rD .x9 (by decide)).trans ((r09 .x9 (by decide)).trans I.r9),
    (rD .x18 (by decide)).trans ((r09 .x18 (by decide)).trans I.r18), (rD .x19 (by decide)).trans ((r09 .x19 (by decide)).trans I.r19),
    (rD .x20 (by decide)).trans r20_9, (rD .x21 (by decide)).trans ((r09 .x21 (by decide)).trans I.r21),
    (rD .x22 (by decide)).trans ((r09 .x22 (by decide)).trans I.r22), (rD .x23 (by decide)).trans ((r09 .x23 (by decide)).trans I.r23),
    r24_10, r27_10, I.keep.trans rAll (fun _ h => h) (fun _ h => h),
    sgSaved0_keep I.sav M10 (by omega) (by intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> rcases hse_bd with ⟨_, _⟩ | ⟨_, _⟩ <;> omega),
    (fr M10 (by omega) (by rng; rcases hse_bd with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)).trans I.dstSlot,
    fun a ha => by rngat ha; exact (M10 a (by rng; exact ⟨ha.1, by omega, ha.2.2.1, by omega, ha.2.2.2.2⟩)).trans (I.mem a (by rng; exact ha)),
    by simp [I.len], fun j hj => ?_, fun hle => ?_, fun hgt => ?_, fun hnz => by simp [I.savLen hnz], fun hnz j hj st hst => ?_⟩⟩
  · rw [getD_snoc _ _ _ _ (by simp [I.len]; omega), I.len]
    split_ifs with hlt
    · obtain ⟨e0, e8⟩ := I.ends j hlt
      exact ⟨(fr M10 (by omega) (by rng; rcases hse_bd with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)).trans e0,
             (fr M10 (by omega) (by rng; rcases hse_bd with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)).trans e8⟩
    · obtain rfl : j = c := by omega
      exact hfin10
  · obtain ⟨z0, z8⟩ := I.z19 (by omega)
    exact ⟨(fr M10 (by omega) (by rng; rcases hse_bd with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)).trans z0,
           (fr M10 (by omega) (by rng; rcases hse_bd with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)).trans z8⟩
  · rw [List.take_append_of_le_length (by rw [I.len]; omega)]
    exact pairKeep hl (hpb9 (by omega)) mD (by intro rng hr; simp only [List.mem_singleton] at hr; subst hr; omega)
  · rw [getD_snoc _ _ _ _ (by rw [I.savLen hnz]; omega), I.savLen hnz]
    have hsb' : 0x70000 ≤ saveBuf ∧ saveBuf + 32 * htL l * htW l ≤ 0x90000 := by
      rcases hsb with rfl | ⟨_, hlo, hhi⟩
      · exact absurd rfl hnz
      · exact ⟨hlo, hhi⟩
    have haddr_hi : saveBuf + 32 * (htW l * j + st) + 24 ≤ MEMORY_BYTES := by
      have : htW l * j + st + 1 ≤ htL l * htW l := by
        calc htW l * j + st + 1 ≤ htW l * j + htW l := by omega
          _ = htW l * (j + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ ≤ htW l * htL l := Nat.mul_le_mul_left _ (by omega)
          _ = htL l * htW l := Nat.mul_comm _ _
      have h32 : 32 * htL l * htW l = 32 * (htL l * htW l) := Nat.mul_assoc ..
      omega
    split_ifs with hlt
    · exact node_frame mD (hsavOld hnz j hlt st hst) (by omega) (by rng; omega)
    · obtain rfl : j = c := by omega
      exact node_frame mD (hsav9 hnz st hst) (by omega) (by rng; omega)

/-! ### Fast-path chain step (`saveBuf = 0`) -/

private theorem lt_fast_step {F l tree lf dst : Nat} {cb : Word} {cs : List Nat} {s : MachineState}
    (hl : l < 4) (hlf : lf < htN l) (hF8 : F % 8 = 0) (hFlo : 0x200020 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES)
    (hcb : CBuf cb) (hcs : CoefAt s cb cs)
    {c r a b : Nat} {xs : List Node} {saved : List (List Node)} {t : MachineState}
    (hc : c < htL l) (I : LtInv F l tree lf 0 dst cb s c xs saved t)
    (es : List Node) (hes : foldA l ≤ c → es = xs.take (foldA l)) (hR : ltRt l c r a b) :
    SimRun signImage t (ltRunM l tree lf c es 0 (htW l - 1) (startOf cs lf c)) (580 + r + a * (htW l - 1)) (fun u fin k =>
      LtInv F l tree lf 0 dst cb s (c + 1) (xs ++ [fin]) (saved ++ [[]]) u ∧ Cost k (800 + r + b * (htW l - 1)) (htW l - 1)) := by
  have hbd := TreeT.htL_bd hl
  have hN := TreeT.htN_bd hl
  obtain ⟨t4, kp, cyp, hkp, hcyp, sPre, p4, nd4, r04, m04⟩ := lt_pre_poly hl hlf hF8 hFlo hFhi (Or.inl rfl) hcb hcs hc I
  rw [if_pos rfl] at p4
  have r9_4 : t4.getReg .x9 = BitVec.ofNat 64 tree := (r04 .x9 (by decide)).trans I.r9
  have r21_4 : t4.getReg .x21 = BitVec.ofNat 64 (htW l - 1) := (r04 .x21 (by decide)).trans I.r21
  have r23_4 : t4.getReg .x23 = (BitVec.ofNat 64 l <<< 12) ||| (BitVec.ofNat 64 lf <<< 16) := (r04 .x23 (by decide)).trans I.r23
  have r27_4 : t4.getReg .x27 = BitVec.ofNat 64 c := (r04 .x27 (by decide)).trans I.r27
  have sF := lt_steps 28 6 ltFast (by decide) t4 p4 trivial
  set t5 := ltFast.res.toState t4
  have rF : RegsPreserved [.x13, .x14, .x15, .x16, .x17] t4 t5 := SymState.regsPreserved rfl t4 _
  have mF : ∀ x, t5.getMem x = t4.getMem x := SymState.memEq_of_nil rfl t4 _
  have hcall : CallAt signImage (LT 34) SG_PC_run_fold := ⟨0x961ff0ef#32, _, CodeAt.sub codeAt_SG_ht_leaf_tips 34 1 (by decide +kernel), rfl, by decide⟩
  obtain ⟨t6, sCF, pCF, raF, rCF, mCF⟩ := call_step hcall t5 (by dsimp only [t5]; ev [ltFast.res])
  have r46 : RegsPreserved [.x1, .x13, .x14, .x15, .x16, .x17] t4 t6 := rF.trans rCF (by decide) (by decide)
  have m46 : ∀ x, t6.getMem x = t4.getMem x := fun x => (mCF x).trans (mF x)
  have harg : ChainArgs t6 l tree lf c 0 (htW l - 1) (startOf cs lf c) := by
    refine ⟨⟨(r46 .x10 (by decide)).trans nd4.1, (r46 .x11 (by decide)).trans nd4.2.1, (r46 .x12 (by decide)).trans nd4.2.2⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [rCF .x13 (by decide)]; dsimp only [t5]; ev [ltFast.res, r27_4, r23_4]; exact packHdr0_chain l lf c hl (by omega) (by omega)
    · rw [rCF .x14 (by decide)]; dsimp only [t5]; ev [ltFast.res, r9_4]
    · rw [rCF .x15 (by decide)]; dsimp only [t5]; ev [ltFast.res]
    · rw [rCF .x16 (by decide)]; dsimp only [t5]; ev [ltFast.res, r21_4]
    · rw [rCF .x17 (by decide)]; dsimp only [t5]; ev [ltFast.res]
  have hFP : foldA l ≤ c → es.length = foldA l ∧ (if c = foldA l then EndsIn t6 l es else PairBlk t6 l tree es) := fun hge => by
    have hes' := hes hge
    refine ⟨by rw [hes', List.length_take, I.len]; omega, ?_⟩
    split_ifs with heq
    · refine ⟨fun i hi => ?_, ((r46 .x24 (by decide)).trans ((r04 .x24 (by decide)).trans I.r24)).trans (by rw [hes', List.take_of_length_le (by rw [I.len]; omega)])⟩
      have hm6 : ∀ o < 16, t6.getMem (BitVec.ofNat 64 (0x1610 + 16 * i + o)) = t.getMem (BitVec.ofNat 64 (0x1610 + 16 * i + o)) := fun o ho =>
        (m46 _).trans (fr m04 (by omega) (by rng; omega))
      by_cases hiA : i < foldA l
      · have e1 := I.ends i (by omega)
        have e2 : es.getD i 0 = xs.getD i 0 := by rw [hes', List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hiA]
        rw [e2]
        have h0 := hm6 0 (by omega); rw [Nat.add_zero] at h0
        have h8 := hm6 8 (by omega); rw [show 0x1610 + 16 * i + 8 = 0x1618 + 16 * i by omega] at h8
        exact ⟨h0.trans e1.1, h8.trans e1.2⟩
      · obtain rfl : i = foldA l := by omega
        rw [show es.getD (foldA l) 0 = 0 from by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hes', List.length_take, I.len]; omega)]; rfl]
        obtain ⟨z0, z8⟩ := I.z19 (by omega)
        have h0 := hm6 0 (by omega); rw [Nat.add_zero] at h0
        have h8 := hm6 8 (by omega); rw [show 0x1610 + 16 * foldA l + 8 = 0x1618 + 16 * foldA l by omega] at h8
        exact ⟨h0.trans z0, h8.trans z8⟩
    · have hP := I.pairs (by omega); rw [← hes'] at hP
      exact pairKeep hl hP (fun x hx => (m46 x).trans (m04 x hx)) (by intro rng hr; simp only [List.mem_singleton] at hr; subst hr; omega)
  have run := lt_runFold hl hc (by omega) pCF ((r46 .x3 (by decide)).trans ((r04 .x3 (by decide)).trans I.r3)) (by rw [raF]) harg hR hFP
  refine TreeT.steps_run (m := (r + a * (htW l - 1)) + 9) ((sPre.trans sF).trans sCF) ?_ (by simp only [ltFast.res]; omega)
  refine (run.then_steps_var (M := 9) ?_).conseq le_rfl (fun _ _ _ h _ => h)
  rintro t7 fin k1 ⟨p7, nd7, rRF, mRF, pb7, hc1⟩ _
  have sJ := lt_steps 35 1 ltJ (by decide) t7 p7 trivial
  set t8 := ltJ.res.toState t7
  have rJ : ∀ r, t8.getReg r = t7.getReg r := fun r => SymState.regsPreserved (clob := []) rfl t7 _ r (by simp)
  have mJ : ∀ x, t8.getMem x = t7.getMem x := SymState.memEq_of_nil rfl t7 _
  have r08 : RegsPreserved (callerClob ++ [.x25, .x26]) t t8 := fun r hr =>
    (rJ r).trans ((rRF r (by revert hr; cases r <;> decide)).trans ((r46 r (by revert hr; cases r <;> decide)).trans (r04 r (by revert hr; cases r <;> decide))))
  have m08 : MemEqOutside [(0x1000, 0x1060), (0x3600, 0x38d0), (F - 32, F), (0, saveEnd 0 l)] t t8 := fun a ha => by
    rngat ha; rw [mJ, mRF a (by rng; exact ⟨ha.1, ha.2.1⟩), m46, m04 a (by rng; exact ha.2.2.1)]
  obtain ⟨t10, sD, I10⟩ := lt_done_step hl hFlo hFhi (Or.inl rfl) hc I (by dsimp only [t8]; ev [ltJ.res])
    ⟨(rJ .x10).trans nd7.1, (rJ .x11).trans nd7.2.1, (rJ .x12).trans nd7.2.2⟩ r08 m08
    (fun hge => by rw [← hes hge]; exact pairKeep hl (pb7 hge) (rs := []) (fun a _ => mJ a) (by simp))
    (fun h => absurd rfl h) (fun h => absurd rfl h)
  refine ⟨9, 9, t10, le_rfl, (sJ.trans sD).of_eq (by simp only [ltJ.res]) (by simp only [ltJ.res]), I10,
    HtS.cost_mono (HtS.cost_add (TreeT.cost_steps _ _) (HtS.cost_add hc1 (TreeT.cost_steps 9 9))) (by simp only [ltFast.res]; omega) (by omega)⟩

/-! ### Save-path inner loop (`LT 44..56`) & chain step (`saveBuf ≠ 0`) -/

private theorem lt_st_loop {l tree lf saveBuf c r a b : Nat} {es : List Node}
    (hl : l < 4) (hlf : lf < htN l) (hc : c < htL l) (hsb8 : saveBuf % 32 = 0) (hsbLo : 0x70000 ≤ saveBuf)
    (hsbHi : saveBuf + 32 * htL l * htW l ≤ 0x90000) (hR : ltRt l c r a b) :
    ∀ n st (x : Node) (t : MachineState), 0 < n → st + n = htW l - 1 →
      t.pc = LT 44 → t.getReg .x3 = 0x1000#64 → t.getReg .x9 = BitVec.ofNat 64 tree →
      t.getReg .x21 = BitVec.ofNat 64 (htW l - 1) →
      t.getReg .x23 = (BitVec.ofNat 64 l <<< 12) ||| (BitVec.ofNat 64 lf <<< 16) →
      t.getReg .x25 = BitVec.ofNat 64 (saveBuf + 32 * (htW l * c + st)) →
      t.getReg .x26 = BitVec.ofNat 64 st → t.getReg .x27 = BitVec.ofNat 64 c →
      NodeRegs t .x10 .x11 .x12 x →
      NodeAt t (BitVec.ofNat 64 (saveBuf + 32 * (htW l * c + st))) x →
      (foldA l ≤ c → es.length = foldA l ∧ (if c = foldA l then EndsIn t l es else PairBlk t l tree es)) →
      SimRun signImage t (ltRunAllM l tree lf c es st n x) (n * (13 + r + a)) (fun u p k =>
        u.pc = LT 57 ∧ NodeRegs u .x10 .x11 .x12 p.1 ∧ p.2.length = n + 1 ∧
        RegsPreserved (callerClob ++ [.x25, .x26]) t u ∧
        MemEqOutside [(0x1000, 0x1060), (0x3600, 0x38d0), (saveBuf + 32 * (htW l * c + st + 1), saveBuf + 32 * (htW l * c + st + n + 1))] t u ∧
        (∀ j ≤ n, NodeAt u (BitVec.ofNat 64 (saveBuf + 32 * (htW l * c + st + j))) (p.2.getD j 0)) ∧
        (foldA l ≤ c → PairBlk u l tree es) ∧ Cost k (n * (13 + r + b)) n)
  | 0, _, _, _, hn, _, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | n + 1, st, x, t, _, hsn, hpc, r3, r9, r21, r23, r25, r26, r27, ndX, ndMemX, hFP => by
    have hbd := TreeT.htL_bd hl
    have hN := TreeT.htN_bd hl
    have hM : MEMORY_BYTES = 2 ^ 24 := rfl
    have hmul_bd : 32 * (htW l * c + st + 1) + 24 ≤ 32 * htL l * htW l := by
      have : htW l * c + st + 1 < htL l * htW l := by
        calc htW l * c + st + 1 ≤ htW l * c + (htW l - 1) := by omega
          _ < htW l * (c + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
          _ ≤ htW l * htL l := Nat.mul_le_mul_left _ (by omega)
          _ = htL l * htW l := Nat.mul_comm _ _
      rw [Nat.mul_assoc]; omega
    -- 44..49 + call run_fold (steps=1)
    have sA := lt_steps 44 6 ltStA (by decide) t hpc trivial
    set t1 := ltStA.res.toState t
    have rA : RegsPreserved [.x13, .x14, .x15, .x16, .x17] t t1 := SymState.regsPreserved rfl t _
    have mA : ∀ a, t1.getMem a = t.getMem a := SymState.memEq_of_nil rfl t _
    have hcall : CallAt signImage (LT 50) SG_PC_run_fold := ⟨0x921ff0ef#32, _, CodeAt.sub codeAt_SG_ht_leaf_tips 50 1 (by decide +kernel), rfl, by decide⟩
    obtain ⟨t2, sCF, pCF, raF, rCF, mCF⟩ := call_step hcall t1 (by dsimp only [t1]; ev [ltStA.res])
    have r02 : RegsPreserved [.x1, .x13, .x14, .x15, .x16, .x17] t t2 := rA.trans rCF (by decide) (by decide)
    have m02 : ∀ a, t2.getMem a = t.getMem a := fun a => (mCF a).trans (mA a)
    have harg : ChainArgs t2 l tree lf c st 1 x := by
      refine ⟨⟨(r02 .x10 (by decide)).trans ndX.1, (r02 .x11 (by decide)).trans ndX.2.1, (r02 .x12 (by decide)).trans ndX.2.2⟩, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rCF .x13 (by decide)]; dsimp only [t1]; ev [ltStA.res, r27, r23]; exact packHdr0_chain l lf c hl (by omega) (by omega)
      · rw [rCF .x14 (by decide)]; dsimp only [t1]; ev [ltStA.res, r9]
      · rw [rCF .x15 (by decide)]; dsimp only [t1]; ev [ltStA.res, r26]
      · rw [rCF .x16 (by decide)]; dsimp only [t1]; ev [ltStA.res]
      · rw [rCF .x17 (by decide)]; dsimp only [t1]; ev [ltStA.res]
    have hFP2 : foldA l ≤ c → es.length = foldA l ∧ (if c = foldA l then EndsIn t2 l es else PairBlk t2 l tree es) := fun hge => by
      obtain ⟨helen, hfp⟩ := hFP hge; refine ⟨helen, ?_⟩
      split_ifs with heq
      · rw [if_pos heq] at hfp; exact ⟨fun i hi => by obtain ⟨e0, e8⟩ := hfp.1 i hi; exact ⟨(m02 _).trans e0, (m02 _).trans e8⟩, (r02 .x24 (by decide)).trans hfp.2⟩
      · rw [if_neg heq] at hfp; exact pairKeep hl hfp (rs := []) (fun a _ => m02 a) (by simp)
    have run1 := lt_runFold hl hc (by omega) pCF ((r02 .x3 (by decide)).trans r3) (by rw [raF]) harg hR hFP2
    rw [ltRunAll_succ]
    refine TreeT.steps_run (m := (r + a * 1) + (6 + n * (13 + r + a))) (sA.trans sCF) ?_ (by simp only [ltStA.res]; ring_nf; omega)
    refine SimRun.bind_flat run1 ?_
    rintro t3 y k1 ⟨p3, ndY, rRF, mRF, pb3, hc1⟩ _
    -- 51..56: x25 += 32, store y at 0/8/16(x25), x26 += 1, bltu x26, x21
    have r25_3 : t3.getReg .x25 = BitVec.ofNat 64 (saveBuf + 32 * (htW l * c + st)) := (rRF .x25 (by decide)).trans ((r02 .x25 (by decide)).trans r25)
    have r26_3 : t3.getReg .x26 = BitVec.ofNat 64 st := (rRF .x26 (by decide)).trans ((r02 .x26 (by decide)).trans r26)
    have r21_3 : t3.getReg .x21 = BitVec.ofNat 64 (htW l - 1) := (rRF .x21 (by decide)).trans ((r02 .x21 (by decide)).trans r21)
    set ptr1 := saveBuf + 32 * (htW l * c + st + 1)
    have hptr1 : saveBuf + 32 * (htW l * c + st) + 32 = ptr1 := by omega
    have sB := lt_steps 51 6 ltStB (by decide) t3 p3 (by
      ev [ltStB.res, r25_3, hptr1]
      exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩)
    set t4 := ltStB.res.toState t3
    have rB : RegsPreserved [.x25, .x26] t3 t4 := SymState.regsPreserved rfl t3 _
    have mB : MemEqOutside [(ptr1, ptr1 + 24)] t3 t4 := memOne (by omega) fun a ha => by
      dsimp only [t4]; ev [ltStB.res, r25_3, hptr1]
      rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega))]
    have ndMemY : NodeAt t4 (BitVec.ofNat 64 ptr1) y := by
      have h0 : t4.getMem (BitVec.ofNat 64 ptr1) = nodeLo0 y := by
        have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x25), 32#64⟩) (ws := ltStB.res.st.mem) rfl t3 (by simp)
        dsimp only [t4]; rw [Result.toState, SymState.toState_getMem]
        simp only [Addr.eval, E.eval, r25_3, show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, bv_ofNat_add, hptr1] at h
        exact h.trans ndY.1
      have h8 : t4.getMem (BitVec.ofNat 64 ptr1 + 8#64) = nodeLo1 y := by
        have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x25), 40#64⟩) (ws := ltStB.res.st.mem) rfl t3 (by simp)
        dsimp only [t4]; rw [Result.toState, SymState.toState_getMem]
        simp only [Addr.eval, E.eval, r25_3, show (40#64 : Word) = BitVec.ofNat 64 40 from rfl, bv_ofNat_add,
          show saveBuf + 32 * (htW l * c + st) + 40 = ptr1 + 8 by omega] at h
        rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
        exact h.trans ndY.2.1
      have h16 : t4.getMem (BitVec.ofNat 64 ptr1 + 16#64) = BitVec.ofNat 64 (nodeHiBit y) := by
        have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x25), 48#64⟩) (ws := ltStB.res.st.mem) rfl t3 (by simp)
        dsimp only [t4]; rw [Result.toState, SymState.toState_getMem]
        simp only [Addr.eval, E.eval, r25_3, show (48#64 : Word) = BitVec.ofNat 64 48 from rfl, bv_ofNat_add,
          show saveBuf + 32 * (htW l * c + st) + 48 = ptr1 + 16 by omega] at h
        rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]
        exact h.trans ndY.2.2
      exact ⟨h0, h8, h16⟩
    have ndMemX4 : NodeAt t4 (BitVec.ofNat 64 (saveBuf + 32 * (htW l * c + st))) x :=
      node_frame mB (node_frame mRF (node_frame (rs := []) (fun a _ => m02 a) ndMemX (by omega) (by simp)) (by omega) (by rng; omega)) (by omega) (by rng; omega)
    have r04 : RegsPreserved (callerClob ++ [.x25, .x26]) t t4 :=
      ((r02.trans rRF (c := callerClob ++ [.x25, .x26]) (by decide) (by decide)).trans rB (fun _ h => h) (by decide))
    have m04 : MemEqOutside [(0x1000, 0x1060), (0x3600, 0x38d0), (ptr1, ptr1 + 24)] t t4 := fun a ha => by
      rngat ha; rw [mB a (by rng; exact ha.2.2), mRF a (by rng; exact ⟨ha.1, ha.2.1⟩), m02]
    have r25_4 : t4.getReg .x25 = BitVec.ofNat 64 ptr1 := by dsimp only [t4]; ev [ltStB.res, r25_3, hptr1]
    have r26_4 : t4.getReg .x26 = BitVec.ofNat 64 (st + 1) := by dsimp only [t4]; ev [ltStB.res, r26_3]
    have p4 : t4.pc = if st + 1 < htW l - 1 then LT 44 else LT 57 := by
      dsimp only [t4]; ev [ltStB.res, r26_3, r21_3]
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      by_cases hlt : st + 1 < htW l - 1 <;> simp [hlt] <;> decide
    cases n with
    | zero =>
      rw [if_neg (by omega)] at p4
      have hbase : ltRunAllM l tree lf c es (st + 1) 0 y = pure (y, [y]) := by
        unfold ltRunAllM; split_ifs <;> rfl
      rw [hbase, map_pure]
      refine (SimRun.of_steps_val (y, [x, y]) sB).conseq (by simp only [ltStB.res]; omega) ?_
      rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
      refine ⟨p4, ⟨(rB .x10 (by decide)).trans ndY.1, (rB .x11 (by decide)).trans ndY.2.1, (rB .x12 (by decide)).trans ndY.2.2⟩, rfl, r04,
        fun a ha => m04 a (by rngat ha; rng; exact ⟨ha.1, ha.2.1, by omega⟩), fun j hj => ?_,
        fun hge => pairKeep hl (pb3 hge) mB (by intro rng hr; simp only [List.mem_singleton] at hr; subst hr; omega),
        HtS.cost_mono (HtS.cost_add (TreeT.cost_steps _ _) (HtS.cost_add hc1 (TreeT.cost_steps _ _))) (by simp only [ltStA.res, ltStB.res]; omega) (by omega)⟩
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · simpa using ndMemX4
      · exact ndMemY
    | succ m =>
      rw [if_pos (by omega)] at p4
      have hFP4 : foldA l ≤ c → es.length = foldA l ∧ (if c = foldA l then EndsIn t4 l es else PairBlk t4 l tree es) := fun hge => by
        obtain ⟨helen, hfp⟩ := hFP hge; refine ⟨helen, ?_⟩
        split_ifs with heq
        · rw [if_pos heq] at hfp
          refine ⟨fun i hi => ?_, (r04 .x24 (by decide)).trans hfp.2⟩
          obtain ⟨e0, e8⟩ := hfp.1 i hi
          exact ⟨(fr m04 (by omega) (by rng; omega)).trans e0, (fr m04 (by omega) (by rng; omega)).trans e8⟩
        · exact pairKeep hl (pb3 hge) mB (by intro rng hr; simp only [List.mem_singleton] at hr; subst hr; omega)
      have ih := lt_st_loop hl hlf hc hsb8 hsbLo hsbHi hR (m + 1) (st + 1) y t4 (by omega) (by omega) p4
        ((r04 .x3 (by decide)).trans r3) ((r04 .x9 (by decide)).trans r9) ((r04 .x21 (by decide)).trans r21)
        ((r04 .x23 (by decide)).trans r23) (by simpa [ptr1, Nat.add_assoc] using r25_4) r26_4
        ((r04 .x27 (by decide)).trans r27)
        ⟨(rB .x10 (by decide)).trans ndY.1, (rB .x11 (by decide)).trans ndY.2.1, (rB .x12 (by decide)).trans ndY.2.2⟩
        (by simpa [ptr1, Nat.add_assoc] using ndMemY) hFP4
      refine TreeT.steps_run (m := (m + 1) * (13 + r + a)) sB ?_ (by simp only [ltStB.res]; omega)
      refine (ih.map (fun p => (p.1, x :: p.2))).conseq le_rfl ?_
      rintro u _ k2 ⟨p, ⟨pu, ndP, hplen, r4u, m4u, hndP, pbU, hc2⟩, rfl⟩ _
      refine ⟨pu, ndP, by simp [hplen], r04.trans r4u (fun _ h => h) (fun _ h => h), fun a ha => ?_, fun j hj => ?_, pbU,
        HtS.cost_mono (HtS.cost_add (TreeT.cost_steps _ _) (HtS.cost_add hc1 (HtS.cost_add (TreeT.cost_steps _ _) hc2)))
          (by simp only [ltStA.res, ltStB.res]; ring_nf; omega) (by omega)⟩
      · rngat ha
        rw [m4u a (by rng; exact ⟨ha.1, ha.2.1, by omega⟩), m04 a (by rng; exact ⟨ha.1, ha.2.1, by omega⟩)]
      · cases j with
        | zero =>
          simpa using node_frame m4u ndMemX4 (by omega) (by rng; omega)
        | succ j' =>
          have h := hndP j' (by omega)
          simpa [show htW l * c + st + (j' + 1) = htW l * c + (st + 1) + j' by omega] using h

set_option maxHeartbeats 600000 in
private theorem lt_save_step {F l tree lf saveBuf dst : Nat} {cb : Word} {cs : List Nat} {s : MachineState}
    (hl : l < 4) (hlf : lf < htN l) (hF8 : F % 8 = 0) (hFlo : 0x200020 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES)
    (hsb8 : saveBuf % 32 = 0) (hsbLo : 0x70000 ≤ saveBuf) (hsbHi : saveBuf + 32 * htL l * htW l ≤ 0x90000)
    (hcb : CBuf cb) (hcs : CoefAt s cb cs)
    {c r a b : Nat} {xs : List Node} {saved : List (List Node)} {t : MachineState}
    (hc : c < htL l) (I : LtInv F l tree lf saveBuf dst cb s c xs saved t)
    (es : List Node) (hes : foldA l ≤ c → es = xs.take (foldA l)) (hR : ltRt l c r a b) :
    SimRun signImage t (ltRunAllM l tree lf c es 0 (htW l - 1) (startOf cs lf c)) (590 + (htW l - 1) * (13 + r + a)) (fun u p k =>
      LtInv F l tree lf saveBuf dst cb s (c + 1) (xs ++ [p.1]) (saved ++ [p.2]) u ∧ Cost k (820 + (htW l - 1) * (13 + r + b)) (htW l - 1)) := by
  have hbd := TreeT.htL_bd hl
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hnz : saveBuf ≠ 0 := by omega
  obtain ⟨t4, kp, cyp, hkp, hcyp, sPre, p4, nd4, r04, m04⟩ := lt_pre_poly hl hlf hF8 hFlo hFhi (Or.inr ⟨hsb8, hsbLo, hsbHi⟩) hcb hcs hc I
  rw [if_neg hnz] at p4
  have r19_4 : t4.getReg .x19 = BitVec.ofNat 64 saveBuf := (r04 .x19 (by decide)).trans I.r19
  have r21_4 : t4.getReg .x21 = BitVec.ofNat 64 (htW l - 1) := (r04 .x21 (by decide)).trans I.r21
  have r27_4 : t4.getReg .x27 = BitVec.ofNat 64 c := (r04 .x27 (by decide)).trans I.r27
  set ptr0 := saveBuf + 32 * (htW l * c)
  have hptr0_bd : ptr0 + 24 ≤ saveBuf + 32 * htL l * htW l := by
    have : htW l * c + 1 ≤ htL l * htW l := by
      calc htW l * c + 1 ≤ htW l * c + htW l := by omega
        _ = htW l * (c + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ htW l * htL l := Nat.mul_le_mul_left _ (by omega)
        _ = htL l * htW l := Nat.mul_comm _ _
    rw [Nat.mul_assoc]; omega
  have hw1 : BitVec.ofNat 64 (htW l - 1) + 1#64 = BitVec.ofNat 64 (htW l) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]; congr 1; omega
  have hwc : BitVec.ofNat 64 (htW l) * BitVec.ofNat 64 c = BitVec.ofNat 64 (htW l * c) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
        Nat.mod_eq_of_lt (by nlinarith), bv_ofNat_toNat_of_lt (by nlinarith)]
  have hwc32 : BitVec.ofNat 64 (htW l * c) <<< 5 = BitVec.ofNat 64 (32 * (htW l * c)) := by
    rw [bv_shl_ofNat_eq (htW l * c) 5 (by decide) (by nlinarith)]; congr 1; omega
  have sS0 := lt_steps 36 8 ltSav0 (by decide) t4 p4 (by
    ev [ltSav0.res, r19_4, r21_4, r27_4, hw1, hwc, sh5, hwc32]
    exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩)
  set t5 := ltSav0.res.toState t4
  have rS0 : RegsPreserved [.x5, .x25, .x26] t4 t5 := SymState.regsPreserved rfl t4 _
  have mS0 : MemEqOutside [(ptr0, ptr0 + 24)] t4 t5 := memOne (by omega) fun a ha => by
    dsimp only [t5]; ev [ltSav0.res, r19_4, r21_4, r27_4, hw1, hwc, sh5, hwc32]
    rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega))]
  have r05 : RegsPreserved (callerClob ++ [.x25, .x26]) t t5 := r04.trans rS0 (by decide) (by decide)
  have m05 : MemEqOutside [(F - 32, F), (ptr0, ptr0 + 24)] t t5 := fun a ha => by
    rngat ha; rw [mS0 a (by rng; exact ha.2), m04 a (by rng; exact ha.1)]
  have ndMem0 : NodeAt t5 (BitVec.ofNat 64 ptr0) (startOf cs lf c) := by
    have h0 : t5.getMem (BitVec.ofNat 64 ptr0) = nodeLo0 (startOf cs lf c) := by
      have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.bin .add (.reg .x19) (.bin .sll (.bin .mul (.bin .add (.reg .x21) (.c 1#64)) (.reg .x27)) (.c 5#64))), 0#64⟩) (ws := ltSav0.res.st.mem) rfl t4 (by simp)
      dsimp only [t5]; rw [Result.toState, SymState.toState_getMem]
      simp only [Addr.eval, E.eval, BinOp.eval, r19_4, r21_4, r27_4, hw1, hwc, sh5, hwc32, bv_ofNat_add, BitVec.add_zero] at h
      exact h.trans nd4.1
    have h8 : t5.getMem (BitVec.ofNat 64 ptr0 + 8#64) = nodeLo1 (startOf cs lf c) := by
      have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.bin .add (.reg .x19) (.bin .sll (.bin .mul (.bin .add (.reg .x21) (.c 1#64)) (.reg .x27)) (.c 5#64))), 8#64⟩) (ws := ltSav0.res.st.mem) rfl t4 (by simp)
      dsimp only [t5]; rw [Result.toState, SymState.toState_getMem]
      simp only [Addr.eval, E.eval, BinOp.eval, r19_4, r21_4, r27_4, hw1, hwc, sh5, hwc32, bv_ofNat_add] at h
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
      exact h.trans nd4.2.1
    have h16 : t5.getMem (BitVec.ofNat 64 ptr0 + 16#64) = BitVec.ofNat 64 (nodeHiBit (startOf cs lf c)) := by
      have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.bin .add (.reg .x19) (.bin .sll (.bin .mul (.bin .add (.reg .x21) (.c 1#64)) (.reg .x27)) (.c 5#64))), 16#64⟩) (ws := ltSav0.res.st.mem) rfl t4 (by simp)
      dsimp only [t5]; rw [Result.toState, SymState.toState_getMem]
      simp only [Addr.eval, E.eval, BinOp.eval, r19_4, r21_4, r27_4, hw1, hwc, sh5, hwc32, bv_ofNat_add] at h
      rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]
      exact h.trans nd4.2.2
    exact ⟨h0, h8, h16⟩
  have hFP5 : foldA l ≤ c → es.length = foldA l ∧ (if c = foldA l then EndsIn t5 l es else PairBlk t5 l tree es) := fun hge => by
    have hes' := hes hge
    refine ⟨by rw [hes', List.length_take, I.len]; omega, ?_⟩
    split_ifs with heq
    · refine ⟨fun i hi => ?_, ((r05 .x24 (by decide)).trans I.r24).trans (by rw [hes', List.take_of_length_le (by rw [I.len]; omega)])⟩
      have hm5 : ∀ o < 16, t5.getMem (BitVec.ofNat 64 (0x1610 + 16 * i + o)) = t.getMem (BitVec.ofNat 64 (0x1610 + 16 * i + o)) := fun o ho =>
        fr m05 (by omega) (by rng; omega)
      by_cases hiA : i < foldA l
      · have e1 := I.ends i (by omega)
        have e2 : es.getD i 0 = xs.getD i 0 := by rw [hes', List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hiA]
        rw [e2]
        have h0 := hm5 0 (by omega); rw [Nat.add_zero] at h0
        have h8 := hm5 8 (by omega); rw [show 0x1610 + 16 * i + 8 = 0x1618 + 16 * i by omega] at h8
        exact ⟨h0.trans e1.1, h8.trans e1.2⟩
      · obtain rfl : i = foldA l := by omega
        rw [show es.getD (foldA l) 0 = 0 from by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hes', List.length_take, I.len]; omega)]; rfl]
        obtain ⟨z0, z8⟩ := I.z19 (by omega)
        have h0 := hm5 0 (by omega); rw [Nat.add_zero] at h0
        have h8 := hm5 8 (by omega); rw [show 0x1610 + 16 * foldA l + 8 = 0x1618 + 16 * foldA l by omega] at h8
        exact ⟨h0.trans z0, h8.trans z8⟩
    · have hP := I.pairs (by omega); rw [← hes'] at hP
      exact pairKeep hl hP m05 (by intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega)
  have runSt := lt_st_loop hl hlf hc hsb8 hsbLo hsbHi hR (htW l - 1) 0 (startOf cs lf c) t5 (by omega) (by omega)
    (by dsimp only [t5]; ev [ltSav0.res])
    ((r05 .x3 (by decide)).trans I.r3) ((r05 .x9 (by decide)).trans I.r9) ((r05 .x21 (by decide)).trans I.r21)
    ((r05 .x23 (by decide)).trans I.r23)
    (by dsimp only [t5]; ev [ltSav0.res, r19_4, r21_4, r27_4, hw1, hwc, sh5, hwc32]; rw [Nat.add_zero])
    (by dsimp only [t5]; ev [ltSav0.res]) ((r05 .x27 (by decide)).trans I.r27)
    ⟨(rS0 .x10 (by decide)).trans nd4.1, (rS0 .x11 (by decide)).trans nd4.2.1, (rS0 .x12 (by decide)).trans nd4.2.2⟩
    (by simpa [ptr0] using ndMem0) hFP5
  refine TreeT.steps_run (m := (htW l - 1) * (13 + r + a) + 8) (sPre.trans sS0) ?_ (by simp only [ltSav0.res]; omega)
  refine (runSt.then_steps_var (M := 8) ?_).conseq le_rfl (fun _ _ _ h _ => h)
  rintro t9 p k1 ⟨p9, nd9, -, r59, m59, hnd9, pb9, hc1⟩ _
  have hse : saveEnd saveBuf l = saveBuf + 32 * htL l * htW l := if_neg hnz
  have hstHi : saveBuf + 32 * (htW l * c + 0 + (htW l - 1) + 1) ≤ saveBuf + 32 * htL l * htW l := by
    have : htW l * c + htW l ≤ htL l * htW l := by
      calc htW l * c + htW l = htW l * (c + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ htW l * htL l := Nat.mul_le_mul_left _ (by omega)
        _ = htL l * htW l := Nat.mul_comm _ _
    rw [Nat.mul_assoc]; omega
  have m09 : MemEqOutside [(0x1000, 0x1060), (0x3600, 0x38d0), (F - 32, F), (saveBuf, saveEnd saveBuf l)] t t9 := fun a ha => by
    rngat ha; rw [hse] at ha
    rw [m59 a (by rng; exact ⟨ha.1, ha.2.1, by omega⟩), m05 a (by rng; exact ⟨ha.2.2.1, by omega⟩)]
  have hsavOld : ∀ j < c, ∀ st < htW l, NodeAt t9 (BitVec.ofNat 64 (saveBuf + 32 * (htW l * j + st))) ((saved.getD j []).getD st 0) := fun j hj st hst => by
    have hlt_ptr : saveBuf + 32 * (htW l * j + st) + 24 ≤ ptr0 := by
      have : htW l * j + st + 1 ≤ htW l * c := by
        calc htW l * j + st + 1 ≤ htW l * j + htW l := by omega
          _ = htW l * (j + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ ≤ htW l * c := Nat.mul_le_mul_left _ (by omega)
      omega
    exact node_frame m59 (node_frame m05 (I.savMem hnz j hj st hst) (by omega) (by rng; omega)) (by omega) (by rng; omega)
  obtain ⟨t10, sD, I10⟩ := lt_done_step hl hFlo hFhi (Or.inr ⟨hsb8, hsbLo, hsbHi⟩) hc I p9 nd9 (r05.trans r59 (fun _ h => h) (fun _ h => h)) m09
    (fun hge => by rw [← hes hge]; exact pb9 hge)
    (fun _ st hst => by simpa using hnd9 st (by omega)) (fun _ => hsavOld)
  refine ⟨8, 8, t10, le_rfl, sD, I10,
    HtS.cost_mono (HtS.cost_add (TreeT.cost_steps _ _) (HtS.cost_add hc1 (TreeT.cost_steps 8 8))) (by simp only [ltSav0.res]; omega) (by omega)⟩

/-! ### Common prologue (`LT 0..19`) and epilogue (`LT 65..86`) -/

private theorem lt_prologue (s : MachineState) (hpc : s.pc = SG_PC_ht_leaf_tips)
    (F l tree lf saveBuf dst : Nat) (cb : Word) (hl : l < 4)
    (hF8 : F % 8 = 0) (hFlo : 0x200020 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 128)) (hgp : s.getReg .x3 = 0x1000#64)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 lf) (ha3 : s.getReg .x13 = BitVec.ofNat 64 saveBuf)
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 (htL l)) (ha5 : s.getReg .x15 = BitVec.ofNat 64 (htW l - 1))
    (ha6 : s.getReg .x16 = cb) (ha7 : s.getReg .x17 = BitVec.ofNat 64 dst) :
    ∃ t3, Steps signImage s 175 175 t3 ∧ LtInv F l tree lf saveBuf dst cb s 0 [] [] t3 := by
  have hbd := TreeT.htL_bd hl
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨t0, s0, p0, u2, r0, sv0, m0⟩ := SgSave.pro_spec (CodeAt.sub codeAt_SG_ht_leaf_tips 0 2 (by decide +kernel)) 0 (by decide)
    0xf80#12 0x1fffc4#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide) s (hpc.trans (by decide)) F
    (SgSave.sp_sub 128 _ hsp (by decide) (by decide) (by omega)) (by omega) (by omega)
  have m0' : MemEqOutside [(F, F + 104)] s t0 := SgSave.save_out (by omega) m0 104 (by decide)
  have r0' : RegsPreserved ltClob s t0 := fun r hr => r0 r (by revert hr; cases r <;> decide) (by revert hr; cases r <;> decide)
  have s1 := lt_steps 2 11 ltP1 (by decide) t0 (p0.trans (by decide)) (by ev [ltP1.res, u2]; exact accN0 (by omega) (by omega))
  set t1 := ltP1.res.toState t0
  have r1 : RegsPreserved [.x5, .x6, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x24] t0 t1 := SymState.regsPreserved rfl t0 _
  have m1 : MemEqOutside [(F + 112, F + 120)] t0 t1 := memOne (by omega) fun a ha => by
    dsimp only [t1]; ev [ltP1.res, u2]; rw [if_neg (ha _ (by omega) (by omega))]
  have hdst1 : t1.getMem (BitVec.ofNat 64 (F + 112)) = BitVec.ofNat 64 dst := by
    have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x2), 112#64⟩) (ws := ltP1.res.st.mem) rfl t0 (by simp)
    dsimp only [t1]; rw [Result.toState, SymState.toState_getMem]
    simp only [Addr.eval, E.eval, u2, show (112#64 : Word) = BitVec.ofNat 64 112 from rfl, bv_ofNat_add] at h
    exact h.trans ((r0 .x17 (by decide) (by decide)).trans ha7)
  have t0_gp : t0.getReg .x3 = 0x1000#64 := (r0 .x3 (by decide) (by decide)).trans hgp
  obtain ⟨t2, s2, p2, r2, z2, m2⟩ := zeroLoop_spec (CodeAt.sub codeAt_SG_ht_leaf_tips 13 3 (by decide +kernel))
    0x1600 0x1780 (by decide) (by decide) (by decide) (by decide) 47 0x1600 (by decide) le_rfl (by decide) t1
    (by dsimp only [t1]; ev [ltP1.res]) (by dsimp only [t1]; ev [ltP1.res, t0_gp]) (by dsimp only [t1]; ev [ltP1.res, t0_gp])
  have s3 := lt_steps 16 4 ltP2 (by decide) t2 (p2.trans (by decide)) trivial
  set t3 := ltP2.res.toState t2
  have r3 : RegsPreserved [.x5, .x23, .x27] t2 t3 := SymState.regsPreserved rfl t2 _
  have m3 : ∀ x, t3.getMem x = t2.getMem x := SymState.memEq_of_nil rfl t2 _
  have k13 : ∀ r, r ∉ ([.x5, .x23, .x27] : List Reg) → t3.getReg r = t1.getReg r := fun r hr =>
    (r3 r hr).trans (r2 r (by revert hr; cases r <;> decide))
  have m03 : MemEqOutside [(0x1600, 0x1780), (F, F + 120)] s t3 := fun a ha => by
    rngat ha; rw [m3, m2 a (by rng; exact ha.1), m1 a (by rng; omega), m0' a (by rng; omega)]
  refine ⟨t3, (((s0.trans s1).trans s2).trans s3).of_eq (by simp only [ltP1.res, ltP2.res]) (by simp only [ltP1.res, ltP2.res]), ?_⟩
  refine ⟨by rw [if_pos (by omega)]; dsimp only [t3]; ev [ltP2.res],
    (k13 .x2 (by decide)).trans ((r1 .x2 (by decide)).trans u2),
    (k13 .x3 (by decide)).trans ((r1 .x3 (by decide)).trans t0_gp),
    (k13 .x8 (by decide)).trans (by dsimp only [t1]; ev [ltP1.res, r0 .x10 (by decide) (by decide), ha0]),
    (k13 .x9 (by decide)).trans (by dsimp only [t1]; ev [ltP1.res, r0 .x11 (by decide) (by decide), ha1]),
    (k13 .x18 (by decide)).trans (by dsimp only [t1]; ev [ltP1.res, r0 .x12 (by decide) (by decide), ha2]),
    (k13 .x19 (by decide)).trans (by dsimp only [t1]; ev [ltP1.res, r0 .x13 (by decide) (by decide), ha3]),
    (k13 .x20 (by decide)).trans (by dsimp only [t1]; ev [ltP1.res, r0 .x14 (by decide) (by decide), ha4]),
    (k13 .x21 (by decide)).trans (by dsimp only [t1]; ev [ltP1.res, r0 .x15 (by decide) (by decide), ha5]),
    (k13 .x22 (by decide)).trans (by dsimp only [t1]; ev [ltP1.res, r0 .x16 (by decide) (by decide), ha6]),
    ?_, (k13 .x24 (by decide)).trans (by dsimp only [t1]; ev [ltP1.res]; rfl),
    by dsimp only [t3]; ev [ltP2.res],
    ((r0'.trans r1 (fun _ h => h) (by decide)).trans r2 (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide),
    fun i hi => (fr (rs := [(0x1600, 0x1780), (F + 112, F + 120)]) (fun a ha => by rngat ha; rw [m3, m2 a (by rng; exact ha.1), m1 a (by rng; exact ha.2)]) (by omega) (by rng; omega)).trans (sv0 i (Nat.zero_le _) hi),
    (fr (rs := [(0x1600, 0x1780)]) (fun a ha => (m3 a).trans (m2 a ha)) (by omega) (by rng; omega)).trans hdst1,
    fun a ha => by rngat ha; exact m03 a (by rng; exact ⟨ha.2.1, by omega⟩),
    rfl, fun _ h => absurd h (by omega),
    fun _ => ⟨(m3 _).trans (z2 _ (by omega) (by omega) (by omega)), (m3 _).trans (z2 _ (by omega) (by omega) (by omega))⟩,
    fun h => absurd h (by omega), fun _ => rfl, fun _ _ h => absurd h (by omega)⟩
  dsimp only [t3]; ev [ltP2.res]
  rw [r2 .x8 (by decide), r2 .x18 (by decide)]
  dsimp only [t1]; ev [ltP1.res, r0 .x10 (by decide) (by decide), r0 .x12 (by decide) (by decide), ha0, ha2]; rfl

set_option maxHeartbeats 600000 in
private theorem lt_epilogue {F l tree lf saveBuf dst : Nat} {cb : Word} {s u : MachineState} {ws ys : List Node} {saved : List (List Node)}
    (hl : l < 4) (hlf : lf < htN l) (hF8 : F % 8 = 0) (hFlo : 0x200020 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES)
    (hdst8 : dst % 8 = 0) (hdstLo : 0x5000 ≤ dst) (hdstHi : dst + 64 ≤ MS_STATE)
    (hsbDisj : saveBuf ≠ 0 → (dst + 64 ≤ saveBuf ∨ saveBuf + 32 * htL l * htW l ≤ dst) ∧ saveBuf + 32 * htL l * htW l ≤ 0x90000)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 128))
    (hwl : ws.length = foldA l) (hyl : ys.length = 3)
    (I : LtInv F l tree lf saveBuf dst cb s (htL l) (ws ++ ys) saved u) :
    ∃ w, Steps signImage u 43 43 w ∧
      Ret s w callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (dst, dst + 64), (saveBuf, saveEnd saveBuf l), (F - 32, F + 128)] ∧
      (∀ j < 8, w.getMem (BitVec.ofNat 64 (dst + 8 * j)) = leafBlkW l tree lf j ys) ∧
      (saveBuf ≠ 0 → SavedAt w (BitVec.ofNat 64 saveBuf) l saved) := by
  have hbd := TreeT.htL_bd hl
  have hN := TreeT.htN_bd hl
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hMS : MS_STATE = 0x110000 := rfl
  -- 65: x10 := htL l, 66: call fold_buf
  have sF0 := lt_steps 65 1 ltFB0 (by decide) u (by rw [I.pc, if_neg (by omega)]) trivial
  set v0 := ltFB0.res.toState u
  have rF0 : RegsPreserved [.x10] u v0 := SymState.regsPreserved rfl u _
  have mF0 : ∀ a, v0.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  have hcallB : CallAt signImage (LT 66) SG_PC_fold_buf := ⟨0xcd5fd0ef#32, _, CodeAt.sub codeAt_SG_ht_leaf_tips 66 1 (by decide +kernel), rfl, by decide⟩
  obtain ⟨v1, sCB, pCB, raB, rCB, mCB⟩ := call_step hcallB v0 (by dsimp only [v0]; ev [ltFB0.res])
  obtain ⟨v2, sFB, x10_2, x24_2, pFB, rFB, mFB⟩ := foldBuf_SG v1 (htL l) pCB
    ((rCB .x3 (by decide)).trans ((rF0 .x3 (by decide)).trans I.r3)) (by omega) (by omega)
    ((rCB .x10 (by decide)).trans (by dsimp only [v0]; ev [ltFB0.res, I.r20]))
  have r02 : RegsPreserved [.x1, .x5, .x6, .x10, .x24] u v2 :=
    (rF0.trans rCB (c := [.x1, .x5, .x6, .x10, .x24]) (by decide) (by decide)).trans rFB (fun _ h => h) (by decide)
  have m02 : ∀ a, v2.getMem a = u.getMem a := fun a => (mFB a).trans ((mCB a).trans (mF0 a))
  have hhm : hiMaskOf ys < 2 ^ 24 := lt_of_lt_of_le (hiMaskOf_lt_pow _) (by rw [hyl]; decide)
  have hx24_2 : v2.getReg .x24 = BitVec.ofNat 64 (hiMaskOf ys) := by
    rw [x24_2, rCB .x24 (by decide), rF0 .x24 (by decide), I.r24, TreeT.hiMaskOf_append, hwl, show htL l - 3 = foldA l by omega]
    have hlt := hiMaskOf_lt_pow ws; rw [hwl] at hlt
    have hall := hiMaskOf_lt_pow (ws ++ ys); rw [List.length_append, hwl, hyl] at hall
    rw [TreeT.hiMaskOf_append, hwl] at hall
    have h24 : 2 ^ (foldA l + 3) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hall.trans_le h24),
        Nat.mod_eq_of_lt (hhm.trans (by decide)), Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos (foldA l)),
        Nat.div_eq_of_lt hlt, Nat.zero_add]
  -- 67..70: compute x6 = hdr0, load x5 = dst64
  have r2_2 : v2.getReg .x2 = BitVec.ofNat 64 F := (r02 .x2 (by decide)).trans I.r2
  have r9_2 : v2.getReg .x9 = BitVec.ofNat 64 tree := (r02 .x9 (by decide)).trans I.r9
  have r23_2 : v2.getReg .x23 = (BitVec.ofNat 64 l <<< 12) ||| (BitVec.ofNat 64 lf <<< 16) := (r02 .x23 (by decide)).trans I.r23
  have sC0 := lt_steps 67 4 ltCp0 (by decide) v2 (by rw [pFB, raB]; decide) (by ev [ltCp0.res, r2_2]; exact accN0 (by omega) (by omega))
  set v3 := ltCp0.res.toState v2
  have rC0 : RegsPreserved [.x5, .x6, .x7] v2 v3 := SymState.regsPreserved rfl v2 _
  have mC0 : ∀ a, v3.getMem a = v2.getMem a := SymState.memEq_of_nil rfl v2 _
  have x5_3 : v3.getReg .x5 = BitVec.ofNat 64 dst := by dsimp only [v3]; ev [ltCp0.res, r2_2, m02, I.dstSlot]
  have x6_3 : v3.getReg .x6 = packHdr0 0 KIND_WOTS_LEAF l lf 0 0 (hiMaskOf ys) := by
    dsimp only [v3]; ev [ltCp0.res, r23_2, hx24_2]; exact packHdr0_leaf l lf (hiMaskOf ys) hl (by omega) hhm
  have x9_3 : v3.getReg .x9 = BitVec.ofNat 64 tree := (rC0 .x9 (by decide)).trans r9_2
  have x10_3 : v3.getReg .x10 = BitVec.ofNat 64 (0x15d0 + 16 * htL l) := (rC0 .x10 (by decide)).trans x10_2
  -- 71..84: store 8 words to dst
  set src := 0x15d0 + 16 * htL l
  have hvb0 : accessValid (BitVec.ofNat 64 dst) 8 = true := accN0 (by omega) (by omega)
  have hvb : ∀ o, o % 8 = 0 → o < 64 → accessValid (BitVec.ofNat 64 (dst + o)) 8 = true := fun o ho hlt => accN0 (by omega) (by omega)
  have hvs : ∀ o, o % 8 = 0 → o < 64 → accessValid (BitVec.ofNat 64 (src + o)) 8 = true := fun o ho hlt => accN0 (by omega) (by omega)
  have hne : ∀ o1 o2, o1 < 64 → o2 < 64 → BitVec.ofNat 64 (src + o1) ≠ BitVec.ofNat 64 (dst + o2) := fun o1 o2 h1 h2 e => by
    have := congrArg BitVec.toNat e
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
  have hne0 : ∀ o1, o1 < 64 → BitVec.ofNat 64 (src + o1) ≠ BitVec.ofNat 64 dst := fun o1 h1 e => by
    have := congrArg BitVec.toNat e
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
  have sC1 := lt_steps 71 14 ltCp1 (by decide) v3 (by dsimp only [v3]; ev [ltCp0.res]) (by
    ev [ltCp1.res, x5_3, x10_3]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | exact hvb0
      | exact hvb _ (by omega) (by omega)
      | exact hvs _ (by omega) (by omega)
      | exact hne _ _ (by omega) (by omega)
      | exact (hne _ _ (by omega) (by omega)).symm
      | exact hne0 _ (by omega)
      | exact (hne0 _ (by omega)).symm)
  set v4 := ltCp1.res.toState v3
  have rC1 : RegsPreserved [.x7] v3 v4 := SymState.regsPreserved rfl v3 _
  have mC1 : MemEqOutside [(dst, dst + 64)] v3 v4 := memOne (by omega) fun a ha => by
    dsimp only [v4]; ev [ltCp1.res, x5_3, x10_3]
    repeat (rw [if_neg (ha _ (by omega) (by omega))])
  -- Read back the 8 words at dst
  have hblk : ∀ j < 8, v4.getMem (BitVec.ofNat 64 (dst + 8 * j)) = leafBlkW l tree lf j ys := fun j hj => by
    unfold leafBlkW; rw [wireFoldLeafN_word l tree lf 0 ys hyl j hj]
    have hsrc : ∀ k < 3, v3.getMem (BitVec.ofNat 64 (src + 16 + 16 * k)) = nodeLo0 (ys.getD k 0) ∧
                         v3.getMem (BitVec.ofNat 64 (src + 24 + 16 * k)) = nodeLo1 (ys.getD k 0) := fun k hk => by
      have e := I.ends (foldA l + k) (by omega)
      have hget : (ws ++ ys).getD (foldA l + k) 0 = ys.getD k 0 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hwl, Nat.add_sub_cancel_left]
      rw [hget] at e
      exact ⟨(mC0 _).trans ((m02 _).trans (by simpa only [show src + 16 + 16 * k = 0x1610 + 16 * (foldA l + k) by omega] using e.1)),
             (mC0 _).trans ((m02 _).trans (by simpa only [show src + 24 + 16 * k = 0x1618 + 16 * (foldA l + k) by omega] using e.2))⟩
    have hrd : ∀ o : Nat, o ∈ ([0, 8, 16, 24, 32, 40, 48, 56] : List Nat) →
        v4.getMem (BitVec.ofNat 64 (dst + o)) =
          if o = 0 then v3.getReg .x6 else if o = 8 then v3.getReg .x9 else v3.getMem (BitVec.ofNat 64 (src + o)) := by
      intro o ho
      rcases (show o = 0 ∨ o = 8 ∨ o = 16 ∨ o = 24 ∨ o = 32 ∨ o = 40 ∨ o = 48 ∨ o = 56 by simpa using ho) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x5), 0#64⟩) (ws := ltCp1.res.st.mem) rfl v3 (by simp)
        dsimp only [v4]; rw [Result.toState, SymState.toState_getMem]
        simp only [Addr.eval, E.eval, x5_3, BitVec.add_zero] at h; simpa using h
      · have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x5), 8#64⟩) (ws := ltCp1.res.st.mem) rfl v3 (by simp)
        dsimp only [v4]; rw [Result.toState, SymState.toState_getMem]
        simp only [Addr.eval, E.eval, x5_3, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add] at h; simpa using h
      · have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x5), 16#64⟩) (ws := ltCp1.res.st.mem) rfl v3 (by simp)
        dsimp only [v4]; rw [Result.toState, SymState.toState_getMem]
        simp only [Addr.eval, E.eval, BinOp.eval, x5_3, x10_3, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add] at h; simpa [src] using h
      · have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x5), 24#64⟩) (ws := ltCp1.res.st.mem) rfl v3 (by simp)
        dsimp only [v4]; rw [Result.toState, SymState.toState_getMem]
        simp only [Addr.eval, E.eval, BinOp.eval, x5_3, x10_3, show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, bv_ofNat_add] at h; simpa [src] using h
      · have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x5), 32#64⟩) (ws := ltCp1.res.st.mem) rfl v3 (by simp)
        dsimp only [v4]; rw [Result.toState, SymState.toState_getMem]
        simp only [Addr.eval, E.eval, BinOp.eval, x5_3, x10_3, show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, bv_ofNat_add] at h; simpa [src] using h
      · have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x5), 40#64⟩) (ws := ltCp1.res.st.mem) rfl v3 (by simp)
        dsimp only [v4]; rw [Result.toState, SymState.toState_getMem]
        simp only [Addr.eval, E.eval, BinOp.eval, x5_3, x10_3, show (40#64 : Word) = BitVec.ofNat 64 40 from rfl, bv_ofNat_add] at h; simpa [src] using h
      · have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x5), 48#64⟩) (ws := ltCp1.res.st.mem) rfl v3 (by simp)
        dsimp only [v4]; rw [Result.toState, SymState.toState_getMem]
        simp only [Addr.eval, E.eval, BinOp.eval, x5_3, x10_3, show (48#64 : Word) = BitVec.ofNat 64 48 from rfl, bv_ofNat_add] at h; simpa [src] using h
      · have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x5), 56#64⟩) (ws := ltCp1.res.st.mem) rfl v3 (by simp)
        dsimp only [v4]; rw [Result.toState, SymState.toState_getMem]
        simp only [Addr.eval, E.eval, BinOp.eval, x5_3, x10_3, show (56#64 : Word) = BitVec.ofNat 64 56 from rfl, bv_ofNat_add] at h; simpa [src] using h
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [x6_3] using hrd 0 (by decide)
    · simpa [x9_3] using hrd 8 (by decide)
    · simpa using (hrd 16 (by decide)).trans (hsrc 0 (by decide)).1
    · simpa using (hrd 24 (by decide)).trans (hsrc 0 (by decide)).2
    · simpa using (hrd 32 (by decide)).trans (hsrc 1 (by decide)).1
    · simpa using (hrd 40 (by decide)).trans (hsrc 1 (by decide)).2
    · simpa using (hrd 48 (by decide)).trans (hsrc 2 (by decide)).1
    · simpa using (hrd 56 (by decide)).trans (hsrc 2 (by decide)).2
  -- 85..86 -> restore+0
  have sE := lt_steps 85 2 ltE (by decide) v4 (by dsimp only [v4]; ev [ltCp1.res]) trivial
  set v5 := ltE.res.toState v4
  have rE : RegsPreserved [.x5] v4 v5 := SymState.regsPreserved rfl v4 _
  have mE : ∀ a, v5.getMem a = v4.getMem a := SymState.memEq_of_nil rfl v4 _
  have rAll : RegsPreserved ltClob s v5 :=
    (((I.keep.trans r02 (fun _ h => h) (by decide)).trans rC0 (fun _ h => h) (by decide)).trans rC1 (fun _ h => h) (by decide)).trans rE (fun _ h => h) (by decide)
  have mU5 : MemEqOutside [(dst, dst + 64)] u v5 := fun a ha => (mE a).trans ((mC1 a ha).trans ((mC0 a).trans (m02 a)))
  have r2_4 : v4.getReg .x2 = BitVec.ofNat 64 F := (rC1 .x2 (by decide)).trans ((rC0 .x2 (by decide)).trans r2_2)
  have v5_5 : v5.getReg .x5 = BitVec.ofNat 64 (F + 128) := by dsimp only [v5]; ev [ltE.res, r2_4]
  obtain ⟨w, sR, pR, rR, mR, -⟩ := sgRestore0_spec (s := s) (t := v5) (F := F) (N := 128)
    (by dsimp only [v5]; ev [ltE.res]) hF8 hFhi (by decide) ((rE .x2 (by decide)).trans r2_4) v5_5 hsp
    (sgSaved0_keep I.sav mU5 (by omega) (by intro rng hr; simp only [List.mem_singleton] at hr; subst hr; omega)) rAll
  refine ⟨w, ((((((sF0.trans sCB).trans sFB).trans sC0).trans sC1).trans sE).trans sR).of_eq
      (by simp only [ltFB0.res, ltCp0.res, ltCp1.res, ltE.res]) (by simp only [ltFB0.res, ltCp0.res, ltCp1.res, ltE.res]),
    ⟨pR, rR, fun a ha => by
      rngat ha
      rw [mR, mU5 a (by rng; exact ha.2.2.2.1), I.mem a (by rng; exact ⟨ha.1, ha.2.1, ha.2.2.1, by omega, ha.2.2.2.2.1⟩)]⟩,
    fun j hj => (mR _).trans ((mE _).trans (hblk j hj)),
    fun hnz c hc st hst => ?_⟩
  obtain ⟨hdstSb, hsbHi⟩ := hsbDisj hnz
  have hlt : 32 * (htW l * c + st) + 24 ≤ 32 * htL l * htW l := by
    have : htW l * c + st + 1 ≤ htL l * htW l := by
      calc htW l * c + st + 1 ≤ htW l * c + htW l := by omega
        _ = htW l * (c + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ htW l * htL l := Nat.mul_le_mul_left _ (by omega)
        _ = htL l * htW l := Nat.mul_comm _ _
    rw [Nat.mul_assoc]; omega
  rw [bv_ofNat_add]
  exact node_frame (rs := [(dst, dst + 64)]) (fun a ha => (mR a).trans (mU5 a ha)) (I.savMem hnz c hc st hst) (by omega) (by rng; rcases hdstSb with h | h <;> omega)

/-! ### Top-level specs of `CODE_SG_ht_leaf_tips` -/

/-- **`CODE_SG_ht_leaf_tips` (fast path, `saveBuf = 0`)**: computes `htLeafTipsM l tree lf cs` and writes its 64-byte H0-LN block at `dst`. -/
theorem sg_htLeafTips_spec (s : MachineState) (hpc : s.pc = SG_PC_ht_leaf_tips)
    (l tree lf dst : Nat) (cs : List Nat) (cb : Word) (hl : l < 4) (hlf : lf < htN l)
    (hdst8 : dst % 8 = 0) (hdstLo : 0x5000 ≤ dst) (hdstHi : dst + 64 ≤ MS_STATE)
    (hcb : CBuf cb) (hcs : CoefAt s cb cs)
    (hsp : StackOK s 160) (hgp : s.getReg .x3 = 0x1000#64)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 lf) (ha3 : s.getReg .x13 = 0#64)
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 (htL l)) (ha5 : s.getReg .x15 = BitVec.ofNat 64 (htW l - 1))
    (ha6 : s.getReg .x16 = cb) (ha7 : s.getReg .x17 = BitVec.ofNat 64 dst) :
    SimRun signImage s (htLeafTipsM l tree lf cs) 41000 (fun t ys c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (dst, dst + 64), stk s 160] ∧
      ys.length = 3 ∧ (∀ j < 8, t.getMem (BitVec.ofNat 64 (dst + 8 * j)) = leafBlkW l tree lf j ys) ∧
      Cost c 48000 (htL l * (htW l - 1))) := by
  have hbd := TreeT.htL_bd hl
  obtain ⟨sp8, splo, sphi⟩ := hsp
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 128 := ⟨(s.getReg .x2).toNat - 128, by omega⟩
  have hx2 : s.getReg .x2 = BitVec.ofNat 64 (F + 128) := by rw [← hF, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hF] at sp8 splo sphi
  obtain ⟨t3, sPro, I0⟩ := lt_prologue s hpc F l tree lf 0 dst cb hl (by omega) (by omega) sphi hx2 hgp ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7
  have step := fun c r a b xs saved t hc I es hes hR =>
    lt_fast_step (tree := tree) (dst := dst) hl hlf (by omega) (by omega) sphi hcb hcs (c := c) (r := r) (a := a) (b := b) (xs := xs) (saved := saved) (t := t) hc I es hes hR
  let f1 : Nat → OracleComp HashSpec Node := fun c => htChainM l tree lf c 0 (htW l - 1) (startOf cs lf c)
  let f2 : List Node → Nat → OracleComp HashSpec Node := fun es c => foldChainM l tree lf c es 0 (htW l - 1) (startOf cs lf c)
  have e1 : ∀ c < foldA l, f1 c = ltRunM l tree lf c [] 0 (htW l - 1) (startOf cs lf c) := fun c hc => by simp only [f1, ltRunM, if_pos hc]
  have e2 : ∀ es c, foldA l ≤ c → f2 es c = ltRunM l tree lf c es 0 (htW l - 1) (startOf cs lf c) := fun es c hc => by simp only [f2, ltRunM, if_neg (Nat.not_lt.2 hc)]
  have loop1 := TreeT.seqM_run (image := signImage) (f := f1) (I := fun i xs t => ∃ sv, LtInv F l tree lf 0 dst cb s i xs sv t) (n := foldA l)
    (m := 580 + 32 + 21 * (htW l - 1)) (K := 800 + 32 + 23 * (htW l - 1)) (B := htW l - 1)
    (fun i xs t hi ⟨sv, I⟩ => by
      rw [e1 i hi]
      exact (step i 32 21 23 xs sv t (by omega) I [] (fun h => absurd h (by omega)) (Or.inl ⟨hi, rfl, rfl, rfl⟩)).conseq le_rfl (by rintro u y k ⟨J, hk⟩ _; exact ⟨⟨_, J⟩, hk⟩))
    (foldA l) 0 [] t3 (by omega) ⟨[], I0⟩
  have num : foldA l * (580 + 32 + 21 * (htW l - 1)) + (580 + 221 + 26 * (htW l - 1) + 2 * (580 + 45 + 26 * (htW l - 1))) ≤ 40500 ∧
      foldA l * (800 + 32 + 23 * (htW l - 1)) + (800 + 221 + 28 * (htW l - 1) + 2 * (800 + 45 + 28 * (htW l - 1))) ≤ 47500 ∧
      foldA l * (htW l - 1) + (2 + 1) * (htW l - 1) = htL l * (htW l - 1) := by interval_cases l <;> decide
  obtain ⟨num1, num2, num3⟩ := num
  have hTipsEq : htLeafTipsM l tree lf cs = seqM f1 (foldA l) 0 >>= fun ws => seqM (f2 ws) 3 (foldA l) := rfl
  rw [hTipsEq]
  refine TreeT.steps_run (m := foldA l * (580 + 32 + 21 * (htW l - 1)) + ((580 + 221 + 26 * (htW l - 1) + 2 * (580 + 45 + 26 * (htW l - 1))) + 43)) sPro ?_ (by omega)
  refine SimRun.bind_flat loop1 ?_
  rintro t4 ws c1 ⟨⟨sv1, I1⟩, hc1⟩ _
  rw [List.nil_append] at I1
  have hes : ws.take (foldA l) = ws := List.take_of_length_le (by rw [I1.len])
  have step2 : ∀ {r a b : Nat} i xs t, i < htL l → (∃ sv, LtInv F l tree lf 0 dst cb s i xs sv t) ∧ foldA l ≤ i ∧ xs.take (foldA l) = ws → ltRt l i r a b →
      SimRun signImage t (f2 ws i) (580 + r + a * (htW l - 1)) (fun u y c =>
        ((∃ sv, LtInv F l tree lf 0 dst cb s (i + 1) (xs ++ [y]) sv u) ∧ foldA l ≤ i + 1 ∧ (xs ++ [y]).take (foldA l) = ws) ∧
        Cost c (800 + r + b * (htW l - 1)) (htW l - 1)) := fun i xs t hi ⟨⟨sv, I⟩, h1, h2⟩ hR => by
    rw [e2 _ i h1]
    refine (step i _ _ _ xs sv t hi I _ (fun _ => h2.symm) hR).conseq le_rfl ?_
    rintro u y c ⟨J, hc⟩ _
    exact ⟨⟨⟨_, J⟩, by omega, by rw [List.take_append_of_le_length (by rw [I.len]; exact h1), h2]⟩, hc⟩
  have loop2 := TreeT.seqM_run_first (image := signImage) (f := f2 ws) (n := htL l)
    (I := fun i xs t => foldA l < i ∧ (∃ sv, LtInv F l tree lf 0 dst cb s i xs sv t) ∧ foldA l ≤ i ∧ xs.take (foldA l) = ws)
    (m := 580 + 45 + 26 * (htW l - 1)) (K := 800 + 45 + 28 * (htW l - 1)) (B := htW l - 1)
    (m0 := 580 + 221 + 26 * (htW l - 1)) (K0 := 800 + 221 + 28 * (htW l - 1))
    (fun i xs t hi ⟨h0, I⟩ => (step2 i xs t hi I (Or.inr (Or.inr ⟨h0, rfl, rfl, rfl⟩))).conseq le_rfl (by rintro u y c ⟨J, hc⟩ _; exact ⟨⟨by omega, J⟩, hc⟩))
    2 (foldA l) ws t4 (by omega)
    ((step2 (foldA l) ws t4 (by omega) ⟨⟨sv1, I1⟩, le_rfl, hes⟩ (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))).conseq le_rfl (by rintro u y c ⟨J, hc⟩ _; exact ⟨⟨by omega, J⟩, hc⟩))
  refine loop2.then_steps_var (M := 43) ?_
  rintro u ys c2 ⟨⟨-, ⟨sv2, I2⟩, -, -⟩, hc2⟩ _
  have hyl : ys.length = 3 := by have := I2.len; rw [List.length_append, I1.len] at this; omega
  obtain ⟨w, sE, hRet, hBlk, -⟩ := lt_epilogue hl hlf (by omega) (by omega) sphi hdst8 hdstLo hdstHi (fun h => absurd rfl h) hx2 I1.len hyl I2
  refine ⟨43, 43, w, le_rfl, sE, ⟨hRet.1, hRet.2.1, fun a ha => ?_⟩, hyl, hBlk,
    HtS.cost_mono (HtS.cost_add (TreeT.cost_steps 175 175) (HtS.cost_add hc1 (HtS.cost_add hc2 (TreeT.cost_steps 43 43)))) (by omega) (by omega)⟩
  rngat ha
  have hstk := ha.2.2.2.2; simp only [stk, hF] at hstk
  exact hRet.2.2 a (by rng; exact ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, by simp only [saveEnd, ↓reduceIte]; omega, by omega⟩)

/-- **`CODE_SG_ht_leaf_tips` (save path, `saveBuf ≠ 0`)**: computes `htLeafSaveAllM l tree lf cs`, writes its 64-byte H0-LN block at `dst`, and saves all chain values at `saveBuf`. -/
theorem sg_htLeafSaveAll_spec (s : MachineState) (hpc : s.pc = SG_PC_ht_leaf_tips)
    (l tree lf saveBuf dst : Nat) (cs : List Nat) (cb : Word) (hl : l < 4) (hlf : lf < htN l)
    (hsb8 : saveBuf % 32 = 0) (hsbLo : 0x70000 ≤ saveBuf) (hsbHi : saveBuf + 32 * htL l * htW l ≤ 0x90000)
    (hdst8 : dst % 8 = 0) (hdstLo : 0x5000 ≤ dst) (hdstHi : dst + 64 ≤ MS_STATE)
    (hdstDisj : dst + 64 ≤ saveBuf ∨ saveBuf + 32 * htL l * htW l ≤ dst)
    (hcb : CBuf cb) (hcs : CoefAt s cb cs)
    (hsp : StackOK s 160) (hgp : s.getReg .x3 = 0x1000#64)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 lf) (ha3 : s.getReg .x13 = BitVec.ofNat 64 saveBuf)
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 (htL l)) (ha5 : s.getReg .x15 = BitVec.ofNat 64 (htW l - 1))
    (ha6 : s.getReg .x16 = cb) (ha7 : s.getReg .x17 = BitVec.ofNat 64 dst) :
    SimRun signImage s (htLeafSaveAllM l tree lf cs) 105000 (fun t res c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (dst, dst + 64), (saveBuf, saveBuf + 32 * htL l * htW l), stk s 160] ∧
      res.1.length = 3 ∧ (∀ j < 8, t.getMem (BitVec.ofNat 64 (dst + 8 * j)) = leafBlkW l tree lf j res.1) ∧
      SavedAt t (BitVec.ofNat 64 saveBuf) l res.2 ∧
      Cost c 115000 (htL l * (htW l - 1))) := by
  have hbd := TreeT.htL_bd hl
  obtain ⟨sp8, splo, sphi⟩ := hsp
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hnz : saveBuf ≠ 0 := by omega
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 128 := ⟨(s.getReg .x2).toNat - 128, by omega⟩
  have hx2 : s.getReg .x2 = BitVec.ofNat 64 (F + 128) := by rw [← hF, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hF] at sp8 splo sphi
  obtain ⟨t3, sPro, I0⟩ := lt_prologue s hpc F l tree lf saveBuf dst cb hl (by omega) (by omega) sphi hx2 hgp ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7
  have step := fun c r a b xs saved t hc I es hes hR =>
    lt_save_step (tree := tree) (dst := dst) hl hlf (by omega) (by omega) sphi hsb8 hsbLo hsbHi hcb hcs (c := c) (r := r) (a := a) (b := b) (xs := xs) (saved := saved) (t := t) hc I es hes hR
  let f1 : Nat → OracleComp HashSpec (Node × List Node) := fun c => htChainAllM l tree lf c 0 (htW l - 1) (startOf cs lf c)
  let f2 : List Node → Nat → OracleComp HashSpec (Node × List Node) := fun es c => foldChainAllM l tree lf c es 0 (htW l - 1) (startOf cs lf c)
  have e1 : ∀ c < foldA l, f1 c = ltRunAllM l tree lf c [] 0 (htW l - 1) (startOf cs lf c) := fun c hc => by simp only [f1, ltRunAllM, if_pos hc]
  have e2 : ∀ es c, foldA l ≤ c → f2 es c = ltRunAllM l tree lf c es 0 (htW l - 1) (startOf cs lf c) := fun es c hc => by simp only [f2, ltRunAllM, if_neg (Nat.not_lt.2 hc)]
  have loop1 := TreeT.seqM_run (image := signImage) (f := f1)
    (I := fun i ps t => LtInv F l tree lf saveBuf dst cb s i (ps.map Prod.fst) (ps.map Prod.snd) t) (n := foldA l)
    (m := 590 + (htW l - 1) * (13 + 32 + 21)) (K := 820 + (htW l - 1) * (13 + 32 + 23)) (B := htW l - 1)
    (fun i ps t hi I => by
      rw [e1 i hi]
      exact (step i 32 21 23 (ps.map Prod.fst) (ps.map Prod.snd) t (by omega) I [] (fun h => absurd h (by omega)) (Or.inl ⟨hi, rfl, rfl, rfl⟩)).conseq le_rfl (by
        rintro u p k ⟨J, hk⟩ _; simpa only [List.map_append, List.map_singleton] using ⟨J, hk⟩))
    (foldA l) 0 [] t3 (by omega) I0
  have num : foldA l * (590 + (htW l - 1) * (13 + 32 + 21)) + (590 + (htW l - 1) * (13 + 221 + 26) + 2 * (590 + (htW l - 1) * (13 + 45 + 26))) ≤ 104000 ∧
      foldA l * (820 + (htW l - 1) * (13 + 32 + 23)) + (820 + (htW l - 1) * (13 + 221 + 28) + 2 * (820 + (htW l - 1) * (13 + 45 + 28))) ≤ 114000 ∧
      foldA l * (htW l - 1) + (2 + 1) * (htW l - 1) = htL l * (htW l - 1) := by interval_cases l <;> decide
  obtain ⟨num1, num2, num3⟩ := num
  have hSavEq : htLeafSaveAllM l tree lf cs =
      seqM f1 (foldA l) 0 >>= fun ws => (fun ts => (ts.map Prod.fst, (ws ++ ts).map Prod.snd)) <$> seqM (f2 (ws.map Prod.fst)) 3 (foldA l) := by
    unfold htLeafSaveAllM; simp only [map_eq_bind_pure_comp, Function.comp_def]; rfl
  rw [hSavEq]
  refine TreeT.steps_run (m := foldA l * (590 + (htW l - 1) * (13 + 32 + 21)) + ((590 + (htW l - 1) * (13 + 221 + 26) + 2 * (590 + (htW l - 1) * (13 + 45 + 26))) + 43)) sPro ?_ (by omega)
  refine SimRun.bind_flat loop1 ?_
  rintro t4 ws c1 ⟨I1, hc1⟩ _
  rw [List.nil_append] at I1
  have hes : (ws.map Prod.fst).take (foldA l) = ws.map Prod.fst := List.take_of_length_le (by rw [I1.len])
  have step2 : ∀ {r a b : Nat} i ps t, i < htL l → LtInv F l tree lf saveBuf dst cb s i (ps.map Prod.fst) (ps.map Prod.snd) t ∧ foldA l ≤ i ∧ (ps.map Prod.fst).take (foldA l) = ws.map Prod.fst → ltRt l i r a b →
      SimRun signImage t (f2 (ws.map Prod.fst) i) (590 + (htW l - 1) * (13 + r + a)) (fun u p c =>
        (LtInv F l tree lf saveBuf dst cb s (i + 1) ((ps ++ [p]).map Prod.fst) ((ps ++ [p]).map Prod.snd) u ∧ foldA l ≤ i + 1 ∧ ((ps ++ [p]).map Prod.fst).take (foldA l) = ws.map Prod.fst) ∧
        Cost c (820 + (htW l - 1) * (13 + r + b)) (htW l - 1)) := fun i ps t hi ⟨I, h1, h2⟩ hR => by
    rw [e2 _ i h1]
    refine (step i _ _ _ (ps.map Prod.fst) (ps.map Prod.snd) t hi I _ (fun _ => h2.symm) hR).conseq le_rfl ?_
    rintro u p c ⟨J, hc⟩ _
    exact ⟨⟨by simpa only [List.map_append, List.map_singleton] using J, by omega,
      by rw [List.map_append, List.take_append_of_le_length (by rw [I.len]; exact h1), h2]⟩, hc⟩
  have loop2 := TreeT.seqM_run_first (image := signImage) (f := f2 (ws.map Prod.fst)) (n := htL l)
    (I := fun i ps t => foldA l < i ∧ LtInv F l tree lf saveBuf dst cb s i (ps.map Prod.fst) (ps.map Prod.snd) t ∧ foldA l ≤ i ∧ (ps.map Prod.fst).take (foldA l) = ws.map Prod.fst)
    (m := 590 + (htW l - 1) * (13 + 45 + 26)) (K := 820 + (htW l - 1) * (13 + 45 + 28)) (B := htW l - 1)
    (m0 := 590 + (htW l - 1) * (13 + 221 + 26)) (K0 := 820 + (htW l - 1) * (13 + 221 + 28))
    (fun i ps t hi ⟨h0, I⟩ => (step2 i ps t hi I (Or.inr (Or.inr ⟨h0, rfl, rfl, rfl⟩))).conseq le_rfl (by rintro u p c ⟨J, hc⟩ _; exact ⟨⟨by omega, J⟩, hc⟩))
    2 (foldA l) ws t4 (by omega)
    ((step2 (foldA l) ws t4 (by omega) ⟨I1, le_rfl, hes⟩ (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))).conseq le_rfl (by rintro u p c ⟨J, hc⟩ _; exact ⟨⟨by omega, J⟩, hc⟩))
  refine (loop2.map (fun ts => (ts.map Prod.fst, (ws ++ ts).map Prod.snd))).then_steps_var (M := 43) ?_
  rintro u res c2 ⟨ts, ⟨⟨-, I2, -, -⟩, hc2⟩, rfl⟩ _
  have htsl : (ts.map Prod.fst).length = 3 := by have := I2.len; rw [List.map_append, List.length_append, I1.len] at this; omega
  rw [List.map_append] at I2
  obtain ⟨w, sE, hRet, hBlk, hSav⟩ := lt_epilogue hl hlf (by omega) (by omega) sphi hdst8 hdstLo hdstHi (fun _ => ⟨hdstDisj, hsbHi⟩) hx2 I1.len htsl I2
  refine ⟨43, 43, w, le_rfl, sE, ⟨hRet.1, hRet.2.1, fun a ha => ?_⟩, htsl, hBlk, hSav hnz,
    HtS.cost_mono (HtS.cost_add (TreeT.cost_steps 175 175) (HtS.cost_add hc1 (HtS.cost_add hc2 (TreeT.cost_steps 43 43)))) (by omega) (by omega)⟩
  rngat ha
  have hstk := ha.2.2.2.2.2; simp only [stk, hF] at hstk
  exact hRet.2.2 a (by rng; exact ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, by simp only [saveEnd, if_neg hnz]; exact ha.2.2.2.2.1, by omega⟩)

end ShrincsGolfCandidate.S2769.Machine.SgLeaf
