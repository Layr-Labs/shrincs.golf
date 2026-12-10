import ShrincsGolfCandidate.Match.Machine.TreeAllAt
import ShrincsGolfCandidate.Match.Machine.TreeAllRun
import ShrincsGolfCandidate.Match.Machine.SrAll

/-! # Keygen's specialized 59w `ht_leaf` and 51w `ht_tree` (`HtTreeSpec3Kg`) -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeKg

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.S2769.Scheme.Fold (wireFoldLeaf foldChainM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2795.Machine.TreeT
open ShrincsGolfCandidate.S2769.Machine.TreeT

set_option maxRecDepth 16000
set_option maxHeartbeats 400000

/-! ### Keygen `ht_leaf` (59w at `KG_PC_ht_leaf = 0x1ea4`) -/

abbrev KL (k : Nat) : Word := KG_PC_ht_leaf + BitVec.ofNat 64 (4 * k)
abbrev KT (k : Nat) : Word := KG_PC_ht_tree + BitVec.ofNat 64 (4 * k)

private def klBlk {cfg : Config} {k len fuel : Nat} {r : Result} (hrun : symRun cfg ((CODE_ht_leaf.drop k).take len) (KL k) fuel = some r)
    (h : k + len ≤ 59) (s : MachineState) (hpc : s.pc = KL k) (ho : r.obligs s) : Steps keygenImage s r.steps r.cycles (r.toState s) :=
  symRun_sound hrun (CodeAt.sub codeAt_KG_ht_leaf k len h) s hpc ho

private def ktBlk {cfg : Config} {k len fuel : Nat} {r : Result} (hrun : symRun cfg ((CODE_ht_tree.drop k).take len) (KT k) fuel = some r)
    (h : k + len ≤ 51) (s : MachineState) (hpc : s.pc = KT k) (ho : r.obligs s) : Steps keygenImage s r.steps r.cycles (r.toState s) :=
  symRun_sound hrun (CodeAt.sub codeAt_KG_ht_tree k len h) s hpc ho

shrincs_block kl0 := symRun {} ((CODE_ht_leaf.drop 0).take 1) (KL 0) 20
shrincs_block kl2 := symRun {} ((CODE_ht_leaf.drop 2).take 9) (KL 2) 30
shrincs_block kl14 := symRun {} ((CODE_ht_leaf.drop 14).take 1) (KL 14) 20
shrincs_block kl15 := symRun {} ((CODE_ht_leaf.drop 15).take 6) (KL 15) 30
shrincs_block kl22 := symRun {} ((CODE_ht_leaf.drop 22).take 9) (KL 22) 30
shrincs_block kl32 := symRun {} ((CODE_ht_leaf.drop 32).take 9) (KL 32) 30
shrincs_block kl41 := symRun {} ((CODE_ht_leaf.drop 41).take 1) (KL 41) 20
shrincs_block kl43 := symRun {} ((CODE_ht_leaf.drop 43).take 12) (KL 43) 30
shrincs_block kl57 := symRun {} ((CODE_ht_leaf.drop 57).take 1) (KL 57) 20

shrincs_block kt0 := symRun {} ((CODE_ht_tree.drop 0).take 1) (KT 0) 20
shrincs_block kt2 := symRun {} ((CODE_ht_tree.drop 2).take 6) (KT 2) 30
shrincs_block kt8 := symRun {} ((CODE_ht_tree.drop 8).take 2) (KT 8) 20
shrincs_block kt10 := symRun {} ((CODE_ht_tree.drop 10).take 7) (KT 10) 30
shrincs_block kt18 := symRun {} ((CODE_ht_tree.drop 18).take 7) (KT 18) 30
shrincs_block kt26 := symRun {} ((CODE_ht_tree.drop 26).take 5) (KT 26) 30
shrincs_block kt32 := symRun { noAlias := true } ((CODE_ht_tree.drop 32).take 13) (KT 32) 40
shrincs_block kt45 := symRun {} ((CODE_ht_tree.drop 45).take 3) (KT 45) 20
shrincs_block kt49 := symRun {} ((CODE_ht_tree.drop 49).take 1) (KT 49) 20

private theorem kl_sv : CallT0At keygenImage (KL 1) KG_PC_save :=
  ⟨0xc4dff2ef#32, _, codeAt_KG_ht_leaf.piece 1 1 (by decide +kernel), rfl, by decide⟩
private theorem kl_c0 : CallAt keygenImage (KL 21) (KG_PC_mulmod + FIELD_poly_at69) :=
  ⟨0xf51ff0ef#32, _, codeAt_KG_ht_leaf.piece 21 1 (by decide +kernel), rfl, by decide⟩
private theorem kl_c1 : CallAt keygenImage (KL 31) KG_PC_run_fold :=
  ⟨0x154000ef#32, _, codeAt_KG_ht_leaf.piece 31 1 (by decide +kernel), rfl, by decide⟩
private theorem kl_c2 : CallAt keygenImage (KL 42) KG_PC_fold_buf :=
  ⟨0x110000ef#32, _, codeAt_KG_ht_leaf.piece 42 1 (by decide +kernel), rfl, by decide⟩
private theorem kl_c3 : CallAt keygenImage (KL 56) KG_PC_hout_nodem :=
  ⟨0xaf5ff0ef#32, _, codeAt_KG_ht_leaf.piece 56 1 (by decide +kernel), rfl, by decide⟩
private theorem kl_rs : JumpAt keygenImage (KL 58) KG_PC_restore :=
  ⟨0xba1ff06f#32, _, codeAt_KG_ht_leaf.piece 58 1 (by decide +kernel), rfl, by decide⟩

private theorem kt_sv : CallT0At keygenImage (KT 1) (KG_PC_save + 8#64) :=
  ⟨0xb69ff2ef#32, _, codeAt_KG_ht_tree.piece 1 1 (by decide +kernel), rfl, by decide⟩
private theorem kt_c0 : CallAt keygenImage (KT 17) (KG_PC_mulmod + FIELD_coefs69) :=
  ⟨0xd71ff0ef#32, _, codeAt_KG_ht_tree.piece 17 1 (by decide +kernel), rfl, by decide⟩
private theorem kt_c1 : CallAt keygenImage (KT 25) KG_PC_ht_leaf :=
  ⟨0xeb1ff0ef#32, _, codeAt_KG_ht_tree.piece 25 1 (by decide +kernel), rfl, by decide⟩
private theorem kt_c2 : CallAt keygenImage (KT 31) KG_PC_leaf_pos :=
  ⟨0xe7dff0ef#32, _, codeAt_KG_ht_tree.piece 31 1 (by decide +kernel), rfl, by decide⟩
private theorem kt_c3 : CallAt keygenImage (KT 48) KG_PC_ms_search :=
  ⟨0x880ff0ef#32, _, codeAt_KG_ht_tree.piece 48 1 (by decide +kernel), rfl, by decide⟩
private theorem kt_rs : JumpAt keygenImage (KT 50) (KG_PC_restore + 8#64) :=
  ⟨0xaddff06f#32, _, codeAt_KG_ht_tree.piece 50 1 (by decide +kernel), rfl, by decide⟩

/-- Registers kept across keygen `ht_leaf`'s chain loop. -/
private structure KgLeafRegs (t : MachineState) (F l tree lf : Nat) (cb : Word) (c : Nat) : Prop where
  r2 : t.getReg .x2 = BitVec.ofNat 64 F
  r3 : t.getReg .x3 = 0x1000#64
  r8 : t.getReg .x8 = BitVec.ofNat 64 l
  r9 : t.getReg .x9 = BitVec.ofNat 64 tree
  r18 : t.getReg .x18 = BitVec.ofNat 64 lf
  r20 : t.getReg .x20 = BitVec.ofNat 64 (htL l)
  r21 : t.getReg .x21 = BitVec.ofNat 64 (htW l - 1)
  r22 : t.getReg .x22 = cb
  r27 : t.getReg .x27 = BitVec.ofNat 64 c

private theorem KgLeafRegs.keep {s t : MachineState} {F l tree lf : Nat} {cb : Word} {c : Nat}
    (h : KgLeafRegs s F l tree lf cb c) (hr : RegsPreserved callerClob s t) : KgLeafRegs t F l tree lf cb c :=
  ⟨(hr _ (by decide)).trans h.r2, (hr _ (by decide)).trans h.r3, (hr _ (by decide)).trans h.r8, (hr _ (by decide)).trans h.r9,
   (hr _ (by decide)).trans h.r18, (hr _ (by decide)).trans h.r20, (hr _ (by decide)).trans h.r21, (hr _ (by decide)).trans h.r22,
   (hr _ (by decide)).trans h.r27⟩

private structure KgLeafInv (F l tree lf : Nat) (cb : Word) (s : MachineState) (i : Nat) (xs : List (Node × Node)) (t : MachineState) : Prop where
  pc : t.pc = if i < htL l then KL 15 else KL 41
  regs : KgLeafRegs t F l tree lf cb i
  len : xs.length = i
  hi : t.getReg .x24 = BitVec.ofNat 64 (hiMaskOf (xs.map Prod.fst))
  keep : RegsPreserved leafAll69 s t
  mem : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3900, 0x3bd0), (F - 32, F + 128)] s t
  saved : Saved leafSave69 F s t
  ends : ∀ j < i, t.getMem (BitVec.ofNat 64 (0x1610 + 16 * j)) = nodeLo0 (xs.getD j 0).1 ∧ t.getMem (BitVec.ofNat 64 (0x1618 + 16 * j)) = nodeLo1 (xs.getD j 0).1
  zero : ∀ n, 0x1610 + 16 * i ≤ n → n < 0x1780 → n % 8 = 0 → t.getMem (BitVec.ofNat 64 n) = 0#64
  pair : foldA l < i → PairBlk t l tree ((xs.map Prod.fst).take (foldA l))

private theorem KgLeafInv.pre {F l tree lf : Nat} {cb : Word} {s : MachineState} {i : Nat} {xs : List (Node × Node)} {t : MachineState} (hl : l < 4)
    (I : KgLeafInv F l tree lf cb s i xs t) : FoldPre t l tree i ((xs.map Prod.fst).take (foldA l)) := fun hi => by
  obtain ⟨hL1, hL2, -, -, hA, hM⟩ := S2769.Machine.TreeT.htL_bd hl
  have hlen := I.len
  refine ⟨by rw [List.length_take, List.length_map]; omega, ?_⟩
  split_ifs with h
  · have e : (xs.map Prod.fst).take (foldA l) = xs.map Prod.fst := List.take_of_length_le (by rw [List.length_map]; omega)
    rw [e]
    refine ⟨fun j hj => ?_, I.hi⟩
    by_cases h1 : j < i
    · have g : (xs.map Prod.fst).getD j 0 = (xs.getD j 0).1 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega)]; rfl
      rw [g]; exact I.ends j h1
    · rw [List.getD_eq_default _ _ (by rw [List.length_map]; omega), show nodeLo0 0 = 0#64 from rfl, show nodeLo1 0 = 0#64 from rfl]
      have : htL l % 21 ≤ 1 := by omega
      exact ⟨I.zero _ (by omega) (by omega) (by omega), I.zero _ (by omega) (by omega) (by omega)⟩
  · exact I.pair (by omega)

private theorem kg_lf_chain {F l tree lf : Nat} {cb : Word} (cs : List Nat) (s : MachineState) (hl : l < 4) (hlf : lf < 4096)
    (hF8 : F % 8 = 0) (hFlo : 0x200020 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES) (hcb : CBuf cb) (hcs : CoefAt s cb cs)
    (i : Nat) (xs : List (Node × Node)) (t : MachineState) (hi : i < htL l) (I : KgLeafInv F l tree lf cb s i xs t)
    (es : List Node) (hes : foldA l ≤ i → es = (xs.map Prod.fst).take (foldA l)) {r a b : Nat} (hR : Rt l i r a b) :
    SimRun keygenImage t (oneChainM l tree lf cs [] es i) (560 + r + a * (htW l - 1)) (fun u y c =>
      KgLeafInv F l tree lf cb s (i + 1) (xs ++ [y]) u ∧ Cost c (780 + r + b * (htW l - 1)) (htW l - 1)) := by
  obtain ⟨hL1, hL2, hW1, hW2, -⟩ := S2769.Machine.TreeT.htL_bd hl
  have hFhi' := hFhi; unfold MEMORY_BYTES at hFhi'
  have hb : cb.toNat = 0x4100 ∨ cb.toNat = 0x4300 ∨ cb.toNat = 0x4700 := by rcases hcb with rfl | rfl | rfl <;> decide
  have pre : FoldPre t l tree i es := fun h => by rw [hes h]; exact I.pre hl h
  have hpc : t.pc = KL 15 := by rw [I.pc, if_pos hi]
  -- [15..20] poly_at args
  have st1 := klBlk kl15 (by decide) t hpc (by simp [Result.obligs, kl15.res, Oblig.all])
  set s1 := kl15.res.toState t
  have r1 : RegsPreserved callerClob t s1 := SymState.regsPreserved rfl t _
  have m1 : ∀ a, s1.getMem a = t.getMem a := SymState.memEq_of_nil rfl t _
  have v1 : s1.getReg .x10 = BitVec.ofNat 64 (L_MAX * (lf % 4) + i + 1) := by
    simp only [s1, Result.toState, SymState.toState_getReg, kl15.res, RegFile.get, E.eval, BinOp.eval, I.regs.r18, I.regs.r27]
    have e : (BitVec.ofNat 64 lf &&& 3#64 : Word) = BitVec.ofNat 64 (lf % 4) := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      change lf % 2 ^ 64 &&& (2 ^ 2 - 1) = _; rw [Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]; omega
    rw [e]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, L_MAX]; omega
  -- [21] call poly_at
  obtain ⟨s2, a2, p2, ra2, r2, m2⟩ := call_step kl_c0 s1 rfl
  have R2 : RegsPreserved callerClob t s2 := r1.trans r2 (fun _ h => h) (by decide)
  have M2 : ∀ a, s2.getMem a = t.getMem a := fun a => (m2 a).trans (m1 a)
  have sp2 : (s2.getReg .x2).toNat = F := by rw [(I.regs.keep R2).r2, BitVec.toNat_ofNat]; omega
  obtain ⟨s3, n3, y3, hn3, hy3, a3, v3, p3, r3, m3⟩ := polyAt_spec fieldAt_KG s2 p2 (L_MAX * (lf % 4) + i + 1) cb cs (by simp only [L_MAX]; omega) hcb
    (coef_keep (rs := []) (fun a _ => M2 a) (coef_keep I.mem hcs hcb (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)) hcb (by simp))
    ⟨by rw [sp2]; exact hF8, by rw [sp2]; omega, by rw [sp2]; unfold MEMORY_BYTES; omega⟩
    ((r2 _ (by decide)).trans v1) ((r2 _ (by decide)).trans I.regs.r22)
  rw [ra2] at p3
  have R3 : RegsPreserved callerClob t s3 := R2.trans r3 (fun _ h => h) (fun _ h => h)
  have M3 : MemEqOutside [(F - 32, F)] t s3 := fun a ha => (m3 a (by rw [stk, sp2]; exact ha)).trans (M2 a)
  -- [22..30] run_fold args
  have st4 := klBlk kl22 (by decide) s3 p3 (by simp [Result.obligs, kl22.res, Oblig.all])
  set s4 := kl22.res.toState s3
  have r4 : RegsPreserved callerClob s3 s4 := SymState.regsPreserved rfl s3 _
  have m4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil rfl s3 _
  have R4 : RegsPreserved callerClob t s4 := R3.trans r4 (fun _ h => h) (fun _ h => h)
  have M4 : MemEqOutside [(F - 32, F)] t s4 := fun a ha => (m4 a).trans (M3 a ha)
  have hdr4 : s4.getReg .x13 = packHdr0 0 KIND_F_HT l lf i 0 0 := by
    simp only [s4, Result.toState, SymState.toState_getReg, kl22.res, RegFile.get, E.eval, BinOp.eval, (I.regs.keep R3).r8, (I.regs.keep R3).r18, (I.regs.keep R3).r27]
    exact packHdr0_fHt l lf i (by omega) hlf (by omega)
  -- [31] call run_fold
  obtain ⟨s5, a5, p5, ra5, r5, m5⟩ := call_step kl_c1 s4 rfl
  have k5 : ∀ r ≠ Reg.x1, s5.getReg r = s4.getReg r := fun r hr => r5 r (by simpa using hr)
  have R5 : RegsPreserved callerClob t s5 := R4.trans r5 (fun _ h => h) (by decide)
  have M5 : MemEqOutside [(F - 32, F)] t s5 := fun a ha => (m5 a).trans (M4 a ha)
  have ugp : s5.getReg .x3 = 0x1000#64 := (R5 _ (by decide)).trans I.regs.r3
  have A5 : ChainArgs s5 l tree lf i 0 (htW l - 1) (startOf cs lf i) :=
    ⟨⟨(k5 _ (by decide)).trans v3.1, (k5 _ (by decide)).trans v3.2.1, (k5 _ (by decide)).trans v3.2.2⟩,
     (k5 _ (by decide)).trans hdr4, (k5 _ (by decide)).trans (I.regs.keep R3).r9, (k5 _ (by decide)).trans rfl,
     (k5 _ (by decide)).trans (I.regs.keep R3).r21, (k5 _ (by decide)).trans rfl⟩
  have hrun : SimRun keygenImage s5 (runM l tree lf i es 0 (htW l - 1) (startOf cs lf i)) (r + a * (htW l - 1)) (fun u res k =>
      u.pc = KL 32 ∧ NodeRegs u .x10 .x11 .x12 res ∧ RegsPreserved callerClob s5 u ∧
      MemEqOutside [(0x1000, 0x1060), (0x3900, 0x3bd0)] s5 u ∧ (foldA l ≤ i → PairBlk u l tree es) ∧ Cost k (r + b * (htW l - 1)) (htW l - 1)) := by
    by_cases h0 : i < foldA l
    · rw [runM, if_pos h0]
      obtain ⟨-, rfl, rfl, rfl⟩ | ⟨z, -⟩ | ⟨z, -⟩ | ⟨z, -⟩ := hR
      · refine (runFoldLow_KG s5 l tree lf i 0 (htW l - 1) (startOf cs lf i) p5 ugp hl h0 (by omega) A5).conseq (by omega) ?_
        rintro u res k ⟨h2, ⟨h1, h5, h6⟩, h8⟩ _
        exact ⟨h1.trans ra5, h2, h5.mono (by decide), fun a ha => h6 a fun r hx => ha r (by simp_all), fun h => absurd h (by omega), cost_mono h8 (by omega) le_rfl⟩
      all_goals omega
    · rw [runM, if_neg h0]
      have P5 : FoldPre s5 l tree i es := pre.keep hl (R5 _ (by decide)) M5 (by simp only [List.forall_mem_singleton]; omega)
      obtain ⟨p1, p2⟩ := P5 (by omega)
      have hC : r = 1 + foldC l i ∧ a = foldStep l i ∧ b = foldStepC l i := by
        unfold foldC foldStep foldStepC; rcases hR with ⟨z, -⟩ | ⟨z, rfl, rfl, rfl⟩ | ⟨z, rfl, rfl, rfl⟩ | ⟨z, rfl, rfl, rfl⟩ <;> (split_ifs <;> omega)
      obtain ⟨rfl, rfl, rfl⟩ := hC
      refine (runFoldHigh_KG s5 l tree lf i 0 (htW l - 1) (startOf cs lf i) es p5 ugp hl (by omega) hi (by omega) p1 A5 p2).conseq (by omega) ?_
      rintro u res k ⟨h2, h3, ⟨h1, h5, h6⟩, h8⟩ _
      exact ⟨h1.trans ra5, h2, h5.mono (by decide), h6, fun _ => h3, cost_mono h8 (by omega) le_rfl⟩
  rw [← oneChainM_fst l tree lf cs [] es i (by simp)] at hrun
  have hpreSteps : Steps keygenImage t (6 + 1 + n3 + 9 + 1) (9 + 1 + y3 + 9 + 1) s5 :=
    (((st1.trans a2).trans a3).trans st4).trans a5
  have hrun2 := SimRun.steps_then hpreSteps (simRun_ghost 0 hrun)
  -- [32..40] store end, update s8, s11++, branch
  refine (SimRun.then_steps_var (M := 9) hrun2 ?_).conseq (by omega) (fun _ _ _ h _ => h)
  rintro u y c ⟨c1, ⟨up, un, ur, um, uP, uc⟩, _, rfl⟩ _
  have Ru : RegsPreserved callerClob t u := R5.trans ur (fun _ h => h) (fun _ h => h)
  have Ku := I.regs.keep Ru
  have egp : (0x1000#64 + 1552#64 : Word) = 5648#64 := by decide
  have e1 : (5648#64 + BitVec.ofNat 64 i <<< 4 : Word) = BitVec.ofNat 64 (0x1610 + 16 * i) := by
    rw [shl_ofNat, Nat.mul_comm i, BitVec.ofNat_add]; rfl
  have e2 : (5648#64 + BitVec.ofNat 64 i <<< 4 + 8#64 : Word) = BitVec.ofNat 64 (0x1618 + 16 * i) := by
    rw [e1, ← BitVec.ofNat_add]; congr 1; omega
  have e3 : (BitVec.ofNat 64 i).toNat % 64 = i := by rw [BitVec.toNat_ofNat]; omega
  have e4 : (BitVec.ofNat 64 i + 1#64 : Word) = BitVec.ofNat 64 (i + 1) := (BitVec.ofNat_add _ _).symm
  have hs : (4#64 : Word).toNat % 64 = 4 := rfl
  have st6 := klBlk kl32 (by decide) u up (by
    simp only [Result.obligs, kl32.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, Ku.r3, Ku.r27, hs, egp, e1, e2, BitVec.add_zero]; oblw)
  set v := kl32.res.toState u
  have rv : RegsPreserved [.x5, .x6, .x24, .x27] u v := SymState.regsPreserved rfl u _
  have mv : MemEqOutside [(0x1610 + 16 * i, 0x1620 + 16 * i)] u v := by
    apply SymState.memEqOutside u _
    intro kv hkv a ha
    simp only [kl32.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, BinOp.eval, Ku.r3, Ku.r27, hs, egp, e1, e2, BitVec.add_zero] <;> rintro rfl <;> natw at ha' <;> omega
  have pv : v.pc = if i + 1 < htL l then KL 15 else KL 41 := by
    simp only [v, Result.toState, SymState.toState_pc, kl32.res, E.eval, CmpOp.eval, BinOp.eval, Ku.r27, Ku.r20, e4, ult_ofNat (show i + 1 < 2 ^ 64 by omega) (show htL l < 2 ^ 64 by omega)]
    by_cases h0 : i + 1 < htL l <;> (simp [h0]; decide)
  have Mv : ∀ a : Word, (a.toNat < 0x1000 ∨ 0x1060 ≤ a.toNat) → (a.toNat < 0x3900 ∨ 0x3bd0 ≤ a.toNat) →
      (a.toNat < 0x1610 + 16 * i ∨ 0x1620 + 16 * i ≤ a.toNat) → (a.toNat < F - 32 ∨ F ≤ a.toNat) → v.getMem a = t.getMem a := fun a h1 h2 h3 h4 => by
    rw [mv a (by simp only [List.forall_mem_singleton]; exact h3), um a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨h1, h2⟩),
      M5 a (by simp only [List.forall_mem_singleton]; exact h4)]
  have hlen := I.len
  refine ⟨9, 9, v, le_rfl, st6, ⟨pv,
    ⟨(rv _ (by decide)).trans Ku.r2, (rv _ (by decide)).trans Ku.r3, (rv _ (by decide)).trans Ku.r8, (rv _ (by decide)).trans Ku.r9,
     (rv _ (by decide)).trans Ku.r18, (rv _ (by decide)).trans Ku.r20, (rv _ (by decide)).trans Ku.r21, (rv _ (by decide)).trans Ku.r22,
     (congrArg (· + 1#64) Ku.r27).trans e4⟩,
    by simp [hlen], ?_, (I.keep.trans Ru (fun _ h => h) (by decide)).trans rv (fun _ h => h) (by decide),
    fun a ha => ?_, fun p hp => ?_, fun j hj => ?_, fun n h1 h2 h3 => ?_, fun h => ?_⟩,
    cost_mono (cost_add (cost_add (cost_steps _ _) uc) (cost_steps _ _)) (by omega) (by omega)⟩
  · have h24 : v.getReg .x24 = u.getReg .x24 ||| (u.getReg .x12 <<< i) := by
      simp only [v, Result.toState, SymState.toState_getReg, kl32.res, RegFile.get, E.eval, BinOp.eval, Ku.r27, e3]
    rw [h24, Ru .x24 (by decide), I.hi, un.2.2, List.map_append, List.map_singleton, ← hiMaskOf_or_append _ _ (by rw [List.length_map]; omega), List.length_map, hlen]
  · have ha' := ha; simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha'
    rw [Mv a (by omega) (by omega) (by omega) (by omega), I.mem a ha]
  · have h96 : p.2 ≤ 96 := by revert p; decide
    rw [Mv _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega), I.saved p hp]
  · rw [getD_snoc _ _ _ _ (by omega), hlen]
    split_ifs with h
    · rw [Mv _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega),
          Mv _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega)]
      exact I.ends j h
    · obtain rfl : j = i := by omega
      constructor
      · simp only [v, Result.toState, SymState.toState_getMem, kl32.res, memEval, Addr.eval, E.eval, BinOp.eval, Ku.r3, Ku.r27, hs, egp, e1, e2, BitVec.add_zero]
        memw; exact un.1
      · simp only [v, Result.toState, SymState.toState_getMem, kl32.res, memEval, Addr.eval, E.eval, BinOp.eval, Ku.r3, Ku.r27, hs, egp, e1, e2, BitVec.add_zero]
        memw; exact un.2.1
  · rw [Mv _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega)]; exact I.zero n (by omega) h2 h3
  · have e : ((xs ++ [y]).map Prod.fst).take (foldA l) = es := by
      rw [hes (by omega), List.map_append, List.take_append_of_le_length (by rw [List.length_map]; omega)]
    rw [e]; exact pairKeep hl (uP (by omega)) mv (by simp only [List.forall_mem_singleton]; omega)

private theorem e8_add (k : Nat) : (BitVec.ofNat 64 (0x15d0 + k) + 8#64 : Word) = BitVec.ofNat 64 (0x15d8 + k) := by
  rw [← BitVec.ofNat_add]; congr 1; omega

/-- Keygen's 59w `CODE_ht_leaf` computes `htLeafM l tree lf cs []`. -/
theorem kg_htLeaf_spec (s : MachineState) (hpc : s.pc = KG_PC_ht_leaf) (l tree lf : Nat) (cs : List Nat) (cb : Word)
    (hl : l < 4) (hlf : lf < htN l) (hcb : CBuf cb) (hcs : CoefAt s cb cs) (hsp : StackOK s 160) (hgp : s.getReg .x3 = 0x1000#64)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree) (ha2 : s.getReg .x12 = BitVec.ofNat 64 lf)
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 (htL l)) (ha5 : s.getReg .x15 = BitVec.ofNat 64 (htW l - 1)) (ha6 : s.getReg .x16 = cb) :
    SimRun keygenImage s (htLeafM l tree lf cs []) 39000 (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3900, 0x3bd0), stk s 160] ∧
      NodeRegs t .x10 .x11 .x12 r.1 ∧ r.1.toNat < MERKLE_RADIX ∧ Cost c 45500 (htL l * (htW l - 1) + 2)) := by
  obtain ⟨hL1, hL2, hW1, hW2, hA, -⟩ := S2769.Machine.TreeT.htL_bd hl
  obtain ⟨sp8, splo, sphi⟩ := hsp
  have hN := S2769.Machine.TreeT.htN_bd hl
  have hmb : MEMORY_BYTES = 16777216 := rfl
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 128 := ⟨(s.getReg .x2).toNat - 128, by omega⟩
  have hx2 : s.getReg .x2 = BitVec.ofNat 64 (F + 128) := by rw [← hF, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hF] at sp8 splo sphi
  -- Prologue: [0] addi sp,-128; [1] jal t0, save; save0; [2..10] setup; [11..13] zeroLoop; [14] s11=0
  have hf0 : (BitVec.ofNat 64 (F + 128) + 18446744073709551488#64 : Word) = BitVec.ofNat 64 F := by
    have := (leafFrame F).1; simpa using this
  have st0 := klBlk kl0 (by decide) s (by rw [hpc]; rfl) (by simp [Result.obligs, kl0.res, Oblig.all])
  set s0 := kl0.res.toState s
  have r0 : RegsPreserved [.x2] s s0 := SymState.regsPreserved rfl s _
  have m0 : ∀ a, s0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have sp0 : s0.getReg .x2 = BitVec.ofNat 64 F := by
    simp only [s0, Result.toState, SymState.toState_getReg, kl0.res, RegFile.get, E.eval, BinOp.eval, hx2, hf0]
  have st_sv0 := kl_sv.step s0 rfl
  set s0b := (s0.setReg .x5 (KL 1 + 4#64)).setPC KG_PC_save
  have sp0bn : (s0b.getReg .x2).toNat = F := by rw [show s0b.getReg .x2 = BitVec.ofNat 64 F from sp0, BitVec.toNat_ofNat]; omega
  obtain ⟨s1, st_sv1, p1, r_sv, m_sv⟩ := SaveRestore.save0_spec codeAt_KG_save s0b rfl (by rw [sp0bn]; omega) (by rw [sp0bn]; omega)
  have p1' : s1.pc = KL 2 := by rw [p1]; change (KL 1 + 4#64) &&& ~~~1#64 = KL 2; decide
  have r1 : RegsPreserved [.x2, .x5] s s1 := fun r hr => by
    have h5 : r ≠ .x5 := fun h => hr (by simp [h])
    have h2 : r ≠ .x2 := fun h => hr (by simp [h])
    rw [r_sv r (by simp), show s0b.getReg r = s0.getReg r from by
      simp only [s0b, MachineState.getReg_setPC]
      exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h5),
      r0 r (by simpa using h2)]
  have m1 : MemEqOutside [(F, F + 104)] s s1 := fun a ha => by
    have ha' := ha _ List.mem_cons_self
    rw [m_sv a]; simp only [show s0b.getReg .x2 = BitVec.ofNat 64 F from sp0]
    repeat (rw [if_neg (by rintro rfl; natw at ha'; omega)])
    exact m0 a
  have sv1 : Saved leafSave69 F s s1 := by
    simp only [Saved, leafSave69, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    have hreg : ∀ r : Reg, r ≠ .x2 → r ≠ .x5 → s0b.getReg r = s.getReg r := fun r h2 h5 => by
      rw [show s0b.getReg r = s0.getReg r from by simp only [s0b, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h5)]
      exact r0 r (by simpa using h2)
    have hne : ∀ i j : Nat, i ≤ 96 → j ≤ 96 → i ≠ j → BitVec.ofNat 64 (F + i) ≠ BitVec.ofNat 64 (F + j) := fun i j hi hj hn h =>
      hn (by have := congrArg BitVec.toNat h; natw at this; omega)
    have hne0 : ∀ i : Nat, i ≤ 96 → i ≠ 0 → BitVec.ofNat 64 (F + i) ≠ BitVec.ofNat 64 F := fun i hi hn h =>
      hne i 0 hi (by decide) hn (by simpa using h)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [m_sv]; simp only [show s0b.getReg .x2 = BitVec.ofNat 64 F from sp0, bv_ofNat_add, Nat.add_zero, ↓reduceIte];
       repeat (first | rw [if_pos rfl] | rw [if_neg (hne0 _ (by decide) (by decide))] | rw [if_neg (hne _ _ (by decide) (by decide) (by decide))]);
       exact hreg _ (by decide) (by decide))
  have st1 := klBlk kl2 (by decide) s1 p1' (by simp [Result.obligs, kl2.res, Oblig.all])
  set t1 := kl2.res.toState s1
  have rt1 : RegsPreserved leafAll69 s1 t1 := SymState.regsPreserved rfl s1 _
  have mt1 : ∀ a, t1.getMem a = s1.getMem a := SymState.memEq_of_nil rfl s1 _
  have w5 : t1.getReg .x5 = BitVec.ofNat 64 0x1600 := by
    simp only [t1, Result.toState, SymState.toState_getReg, kl2.res, RegFile.get, E.eval, BinOp.eval, r1 .x3 (by decide), hgp]; decide
  have w6 : t1.getReg .x6 = BitVec.ofNat 64 0x1780 := by
    simp only [t1, Result.toState, SymState.toState_getReg, kl2.res, RegFile.get, E.eval, BinOp.eval, r1 .x3 (by decide), hgp]; decide
  have hz : CodeAt keygenImage (KL 11) CODE_zeroLoop := codeAt_KG_ht_leaf.piece 11 3 (by decide +kernel)
  obtain ⟨t2, st2, pc2, r2, z2, m2⟩ := zeroLoop_spec hz 0x1600 0x1780 (by decide) (by decide) (by decide) (by decide) 47 0x1600 (by decide) le_rfl (by decide) t1 rfl w5 w6
  have st3 := klBlk kl14 (by decide) t2 (by rw [pc2]; decide) (by simp [Result.obligs, kl14.res, Oblig.all])
  set t3 := kl14.res.toState t2
  have r3 : RegsPreserved [.x27] t2 t3 := SymState.regsPreserved rfl t2 _
  have m3 : ∀ a, t3.getMem a = t2.getMem a := SymState.memEq_of_nil rfl t2 _
  have k3 : ∀ r, r ∉ [Reg.x27, .x5] → t3.getReg r = t1.getReg r := fun r hr =>
    (r3 r (fun h => hr (by revert h; cases r <;> decide))).trans (r2 r (fun h => hr (by revert h; cases r <;> decide)))
  have Rall : RegsPreserved leafAll69 s t3 :=
    ((r1.trans rt1 (by decide) (fun _ h => h)).trans r2 (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide)
  have aP : Steps keygenImage s 170 170 t3 := Steps.of_eq (((((st0.trans st_sv0).trans st_sv1).trans st1).trans st2).trans st3) rfl rfl
  have sp1 : s1.getReg .x2 = BitVec.ofNat 64 F := (r_sv .x2 (by decide)).trans (show s0b.getReg .x2 = BitVec.ofNat 64 F from sp0)
  have I0 : KgLeafInv F l tree lf cb s 0 [] t3 := by
    refine ⟨by rw [if_pos (by omega)]; rfl,
      ⟨(k3 _ (by decide)).trans (by simp only [t1, Result.toState, SymState.toState_getReg, kl2.res, RegFile.get, E.eval, sp1]),
       (Rall _ (by decide)).trans hgp, (k3 _ (by decide)).trans ((r1 _ (by decide)).trans ha0),
       (k3 _ (by decide)).trans ((r1 _ (by decide)).trans ha1), (k3 _ (by decide)).trans ((r1 _ (by decide)).trans ha2),
       (k3 _ (by decide)).trans ((r1 _ (by decide)).trans ha4), (k3 _ (by decide)).trans ((r1 _ (by decide)).trans ha5),
       (k3 _ (by decide)).trans ((r1 _ (by decide)).trans ha6), rfl⟩,
      rfl, (k3 _ (by decide)).trans rfl, Rall, fun a ha => ?_, fun p hp => ?_, fun _ h => absurd h (by omega),
      fun n h1 h2 h3 => (m3 _).trans (z2 n (by omega) h2 h3), fun h => absurd h (by omega)⟩
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
      rw [m3, m2 a (by simp only [List.forall_mem_singleton]; omega), mt1, m1 a (by simp only [List.forall_mem_singleton]; omega)]
    · have hp96 : p.2 ≤ 96 := by revert p; decide
      rw [m3, m2 _ (by simp only [List.forall_mem_singleton]; natw; omega), mt1]; exact sv1 p hp
  -- Chain loops
  have step := kg_lf_chain (F := F) (l := l) (tree := tree) (lf := lf) (cb := cb) cs s hl (by omega) (by omega) (by omega) sphi hcb hcs
  let f1 : Nat → OracleComp HashSpec (Node × Node) := fun c => do
    let mid ← htChainM l tree lf c 0 (htW l - 1 - [].getD c 0) (startOf cs lf c)
    let fin ← htChainM l tree lf c (htW l - 1 - [].getD c 0) ([].getD c 0) mid
    pure (fin, mid)
  let f2 : List Node → Nat → OracleComp HashSpec (Node × Node) := fun es c => do
    let mid ← foldChainM l tree lf c es 0 (htW l - 1 - [].getD c 0) (startOf cs lf c)
    let fin ← foldChainM l tree lf c es (htW l - 1 - [].getD c 0) ([].getD c 0) mid
    pure (fin, mid)
  have e1 : ∀ c < foldA l, f1 c = oneChainM l tree lf cs [] [] c := fun c hc => by simp only [f1, oneChainM, runM, if_pos hc]
  have e2 : ∀ es c, foldA l ≤ c → f2 es c = oneChainM l tree lf cs [] es c := fun es c hc => by simp only [f2, oneChainM, runM, if_neg (Nat.not_lt.2 hc)]
  have loop1 := seqM_run (image := keygenImage) (f := f1) (I := KgLeafInv F l tree lf cb s) (n := foldA l)
    (m := 560 + 34 + 19 * (htW l - 1)) (K := 780 + 34 + 21 * (htW l - 1)) (B := htW l - 1)
    (fun i xs t hi I => by rw [e1 i hi]; exact step i xs t (by omega) I [] (fun h => absurd h (by omega)) (Or.inl ⟨hi, rfl, rfl, rfl⟩)) (foldA l) 0 [] t3 (by omega) I0
  have num : foldA l * (560 + 34 + 19 * (htW l - 1)) +
        ((560 + 213 + 33 * (htW l - 1)) + (560 + 38 + 38 * (htW l - 1)) + (560 + 38 + 44 * (htW l - 1))) ≤ 38700 ∧
      foldA l * (780 + 34 + 21 * (htW l - 1)) +
        ((780 + 213 + 38 * (htW l - 1)) + (780 + 38 + 43 * (htW l - 1)) + (780 + 38 + 49 * (htW l - 1))) ≤ 45200 ∧
      foldA l * (htW l - 1) + ((htW l - 1) + ((htW l - 1) + (htW l - 1))) = htL l * (htW l - 1) := by
    rcases layer_cases hl with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨num1, num2, num3⟩ := num
  have e : htLeafM l tree lf cs [] = seqM f1 (foldA l) 0 >>= fun xs => seqM (f2 (xs.map Prod.fst)) 3 (foldA l) >>= fun ys =>
      hQuery (wireFoldLeaf l tree lf (ys.map Prod.fst)) >>= fun ans => pure (merkleNodeOf ans, (xs ++ ys).map Prod.snd) := rfl
  rw [e]
  refine steps_run (m := foldA l * (560 + 34 + 19 * (htW l - 1)) +
    (((560 + 213 + 33 * (htW l - 1)) + (560 + 38 + 38 * (htW l - 1)) + (560 + 38 + 44 * (htW l - 1))) + 51)) aP ?_ (by omega)
  refine VfCommonHelpers.SimRun.bind_flat loop1 ?_
  rintro u1 ws c1 ⟨I1, hc1⟩ _
  rw [List.nil_append] at I1
  have hes : (ws.map Prod.fst).take (foldA l) = ws.map Prod.fst := List.take_of_length_le (by rw [List.length_map, I1.len])
  have step2 : ∀ {r a b : Nat} i xs t, i < htL l → KgLeafInv F l tree lf cb s i xs t ∧ foldA l ≤ i ∧ (xs.map Prod.fst).take (foldA l) = ws.map Prod.fst → Rt l i r a b →
      SimRun keygenImage t (f2 (ws.map Prod.fst) i) (560 + r + a * (htW l - 1)) (fun u y c =>
        (KgLeafInv F l tree lf cb s (i + 1) (xs ++ [y]) u ∧ foldA l ≤ i + 1 ∧ ((xs ++ [y]).map Prod.fst).take (foldA l) = ws.map Prod.fst) ∧
        Cost c (780 + r + b * (htW l - 1)) (htW l - 1)) := fun i xs t hi ⟨I, h1, h2⟩ hR => by
    rw [e2 _ i h1]
    refine (step i xs t hi I _ (fun _ => h2.symm) hR).conseq le_rfl ?_
    rintro u y c ⟨J, hc⟩ _
    exact ⟨⟨J, by omega, by rw [List.map_append, List.take_append_of_le_length (by rw [List.length_map, I.len]; exact h1), h2]⟩, hc⟩
  have loop2 : SimRun keygenImage u1 (seqM (f2 (ws.map Prod.fst)) 3 (foldA l))
      ((560 + 213 + 33 * (htW l - 1)) + (560 + 38 + 38 * (htW l - 1)) + (560 + 38 + 44 * (htW l - 1)))
      (fun u ys c => KgLeafInv F l tree lf cb s (htL l) (ws ++ ys) u ∧
        Cost c ((780 + 213 + 38 * (htW l - 1)) + (780 + 38 + 43 * (htW l - 1)) + (780 + 38 + 49 * (htW l - 1)))
          ((htW l - 1) + ((htW l - 1) + (htW l - 1)))) := by
    have hs3 : seqM (f2 (ws.map Prod.fst)) 3 (foldA l) =
        f2 (ws.map Prod.fst) (foldA l) >>= fun y0 => f2 (ws.map Prod.fst) (foldA l + 1) >>= fun y1 =>
        f2 (ws.map Prod.fst) (foldA l + 2) >>= fun y2 => pure [y0, y1, y2] := by simp [seqM, bind_assoc, pure_bind, Nat.add_assoc]
    rw [hs3]
    refine (VfCommonHelpers.SimRun.bind_flat (m₂ := (560 + 38 + 38 * (htW l - 1)) + (560 + 38 + 44 * (htW l - 1)))
      (step2 (foldA l) ws u1 (by omega) ⟨I1, le_rfl, hes⟩ (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))) ?_).conseq (by omega) (fun _ _ _ h _ => h)
    rintro v0 y0 c0 ⟨J0, hc0⟩ _
    refine VfCommonHelpers.SimRun.bind_flat (m₂ := 560 + 38 + 44 * (htW l - 1))
      (step2 (foldA l + 1) (ws ++ [y0]) v0 (by omega) J0 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))) ?_
    rintro v1 y1 c1' ⟨J1, hc1'⟩ _
    refine VfCommonHelpers.SimRun.bind_flat (m₂ := 0)
      (step2 (foldA l + 2) ((ws ++ [y0]) ++ [y1]) v1 (by omega) J1 (Or.inr (Or.inr (Or.inr ⟨by omega, rfl, rfl, rfl⟩)))) ?_
    rintro v2 y2 c2' ⟨⟨I2, -, -⟩, hc2'⟩ _
    refine (SimRun.of_steps_val [y0, y1, y2] (Steps.refl v2)).conseq le_rfl ?_
    rintro v ys _ ⟨rfl, rfl, rfl⟩ _
    refine ⟨by simpa only [show foldA l + 2 + 1 = htL l by omega, List.append_assoc, List.cons_append, List.nil_append] using I2,
      cost_mono (cost_add hc0 (cost_add hc1' (cost_add hc2' (cost_steps _ _)))) (by omega) (by omega)⟩
  refine VfCommonHelpers.SimRun.bind_flat loop2 ?_
  rintro u ys c ⟨I, hc⟩ _
  clear e loop1 loop2 step2 step f1 f2 e1 e2
  -- Tail: [41] a0=s4; [42] fold_buf; [43..54] hdr; [55] ecall; [56] hout_nodem; [57..58] restore0
  have hlen := I.len
  have hys : (ws ++ ys).drop (foldA l) = ys := by rw [← I1.len, List.drop_left]
  have hld : (ys.map Prod.fst).length = 3 := by rw [← hys, List.length_map, List.length_drop]; omega
  have hhm : hiMaskOf (ys.map Prod.fst) < 2 ^ 24 := lt_of_lt_of_le (hiMaskOf_lt_pow _) (Nat.pow_le_pow_right (by decide) (by omega))
  have h24 : u.getReg .x24 >>> (htL l - 3) = BitVec.ofNat 64 (hiMaskOf (ys.map Prod.fst)) := by
    have eq := hiMaskOf_append (((ws ++ ys).take (foldA l)).map Prod.fst) (((ws ++ ys).drop (foldA l)).map Prod.fst)
    have hlt := hiMaskOf_lt_pow (((ws ++ ys).take (foldA l)).map Prod.fst)
    have hall := hiMaskOf_lt_pow ((ws ++ ys).map Prod.fst)
    rw [← List.map_append, List.take_append_drop] at eq
    rw [List.length_map, List.length_take, Nat.min_eq_left (by omega)] at eq hlt
    rw [List.length_map] at hall
    have h64 : hiMaskOf ((ws ++ ys).map Prod.fst) < 2 ^ 64 := hall.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [I.hi, show htL l - 3 = foldA l by omega]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt (hhm.trans (by decide)),
      Nat.shiftRight_eq_div_pow, eq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, Nat.zero_add, hys]
  have a41 := klBlk kl41 (by decide) u (by rw [I.pc, if_neg (by omega)]) (by simp [Result.obligs, kl41.res, Oblig.all])
  set q1 := kl41.res.toState u
  have r41 : RegsPreserved [.x10] u q1 := SymState.regsPreserved rfl u _
  have m41 : ∀ a, q1.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  obtain ⟨q2, a42, p42, ra42, r42, m42⟩ := call_step kl_c2 q1 rfl
  obtain ⟨q3, a42b, x10, x24, p42b, r42b, m42b⟩ := foldBuf_KG q2 (htL l) p42 ((r42 _ (by decide)).trans ((r41 _ (by decide)).trans I.regs.r3)) (by omega) hL2
    ((r42 _ (by decide)).trans I.regs.r20)
  rw [ra42] at p42b
  have R42 : RegsPreserved (.x24 :: callerClob) u q3 :=
    ((r41.trans r42 (by decide) (by decide) : RegsPreserved (.x24 :: callerClob) u q2)).trans r42b (fun _ h => h) (by decide)
  have M42 : ∀ a, q3.getMem a = u.getMem a := fun a => (m42b a).trans ((m42 a).trans (m41 a))
  have y24 : q3.getReg .x24 = BitVec.ofNat 64 (hiMaskOf (ys.map Prod.fst)) := by rw [x24, r42 _ (by decide), r41 _ (by decide), h24]
  have y3 : q3.getReg .x3 = 0x1000#64 := (R42 _ (by decide)).trans I.regs.r3
  have y8 : q3.getReg .x8 = BitVec.ofNat 64 l := (R42 _ (by decide)).trans I.regs.r8
  have y9 : q3.getReg .x9 = BitVec.ofNat 64 tree := (R42 _ (by decide)).trans I.regs.r9
  have y18 : q3.getReg .x18 = BitVec.ofNat 64 lf := (R42 _ (by decide)).trans I.regs.r18
  have e8 := e8_add (16 * htL l)
  have a43 := klBlk kl43 (by decide) q3 p42b (by
    simp only [Result.obligs, kl43.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, x10, e8, BitVec.add_zero]; oblw)
  set q4 := kl43.res.toState q3
  have rq4 : RegsPreserved (.x24 :: callerClob) u q4 := R42.trans (SymState.regsPreserved (clob := callerClob) rfl q3 _) (fun _ h => h) (by decide)
  have mq4 : MemEqOutside [(0x15d0 + 16 * htL l, 0x15e0 + 16 * htL l)] u q4 := fun a ha => by
    rw [← M42]
    refine SymState.memEqOutside (ranges := [(0x15d0 + 16 * htL l, 0x15e0 + 16 * htL l)]) q3 _ ?_ a ha
    intro kv hkv a ha; simp only [kl43.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, x10, e8, BitVec.add_zero] <;> rintro rfl <;> natw at ha' <;> omega
  have q4_10 : q4.getReg .x10 = BitVec.ofNat 64 (0x15d0 + 16 * htL l) := by simp only [q4, Result.toState, SymState.toState_getReg, kl43.res, RegFile.get, E.eval, x10]
  have q4_12 : q4.getReg .x12 = ADDR_HOUT := by simp only [q4, Result.toState, SymState.toState_getReg, kl43.res, RegFile.get, E.eval, BinOp.eval, y3]; decide
  have hf : fetch keygenImage q4 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at codeAt_KG_ht_leaf 55 0x00000073#32 rfl q4 rfl, decode_ecall]
  have hv : hashArgumentsValid q4 = true := by
    rcases layer_cases hl with rfl | rfl | rfl | rfl <;> exact hashArgumentsValid_of q4 _ ADDR_HOUT 1 q4_10 rfl q4_12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput q4 = wireFoldLeaf l tree lf (ys.map Prod.fst) := by
    unfold wireFoldLeaf wireCircuit
    apply hashInput_eq_mkQuery q4 (BitVec.ofNat 64 (0x15d0 + 16 * htL l)) 1 (by decide) _ q4_10 rfl (by natw; omega) (by natw; omega)
    intro j hj; rw [← BitVec.ofNat_add]
    by_cases hj0 : j = 0
    · subst hj0; rw [← packHdr0_wotsLeaf l lf _ (by omega) (by omega) hhm, ← y8, ← y18, ← y24]
      simp only [q4, Result.toState, SymState.toState_getMem, kl43.res, memEval, Addr.eval, E.eval, BinOp.eval, x10, e8, BitVec.add_zero]; memw
    by_cases hj1 : j = 1
    · subst hj1; rw [show 0x15d0 + 16 * htL l + 8 * 1 = 0x15d8 + 16 * htL l by omega]
      simp only [q4, Result.toState, SymState.toState_getMem, kl43.res, memEval, Addr.eval, E.eval, BinOp.eval, y9, x10, e8, BitVec.add_zero]; memw
    simp only [hj0, hj1, if_false]
    rw [mq4 _ (by simp only [List.forall_mem_singleton]; natw; omega)]
    unfold nodesPayloadWord
    have hge : (ys.map Prod.fst)[(j - 2) / 2]? = some ((ws ++ ys).getD (foldA l + (j - 2) / 2) 0).1 := by
      conv_lhs => rw [← hys]
      rw [List.getElem?_map, List.getElem?_drop, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [hge]; dsimp only
    have endi := I.ends (foldA l + (j - 2) / 2) (by omega)
    split_ifs with hp
    · rw [show 0x15d0 + 16 * htL l + 8 * j = 0x1610 + 16 * (foldA l + (j - 2) / 2) by omega]; exact endi.1
    · rw [show 0x15d0 + 16 * htL l + 8 * j = 0x1618 + 16 * (foldA l + (j - 2) / 2) by omega]; exact endi.2
  have htail : SimRun keygenImage u (hQuery (wireFoldLeaf l tree lf (ys.map Prod.fst))) 51 (fun v ans c =>
      Ret s v callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3900, 0x3bd0), stk s 160] ∧
      NodeRegs v .x10 .x11 .x12 (merkleNodeOf ans) ∧ (merkleNodeOf ans).toNat < MERKLE_RADIX ∧ Cost c 55 1) := by
    refine (SimRun.then_steps_var (M := 30) (SimRun.steps_then (((a41.trans a42).trans a42b).trans a43) (SimRun.of_hash hf rfl hv hq)) ?_).conseq (by simp only [kl41.res, kl43.res]; omega) (fun _ _ _ h _ => h)
    rintro w ans c' ⟨c1', ⟨rfl, rfl⟩, _, rfl⟩ _
    have hwo := writeHash_getMem_words q4 ans; rw [q4_12] at hwo
    have m_wh : MemEqOutside [(0x1040, 0x1060)] q4 (writeHash q4 ans) := fun a ha => by
      simp only [List.forall_mem_singleton] at ha; apply writeHash_getMem_ne <;> rw [q4_12] <;> rintro rfl <;> revert ha <;> decide
    obtain ⟨w1, aw1, pw1, raw1, rw1, mw1⟩ := call_step kl_c3 (writeHash q4 ans) (by rw [writeHash_pc]; rfl)
    obtain ⟨w2, aw2, pw2, v0, v1, v2, rw2, mw2⟩ := ShrincsGolfCandidate.S2769.Machine.houtNodeM_spec codeAt_KG_hout_nodem w1 pw1
      ((rw1 _ (by decide)).trans ((writeHash_regsPreserved [] q4 ans _ (by decide)).trans ((rq4 _ (by decide)).trans I.regs.r3))) ans
      ((mw1 _).trans hwo.1) ((mw1 _).trans hwo.2.1) ((mw1 _).trans hwo.2.2.1)
    have Rw2 : RegsPreserved (.x24 :: callerClob) u w2 :=
      ((rq4.trans (writeHash_regsPreserved [] q4 ans) (fun _ h => h) (by decide)).trans rw1 (fun _ h => h) (by decide)).trans rw2 (fun _ h => h) (by decide)
    have Mw2 : MemEqOutside [(0x1040, 0x1060), (0x15d0 + 16 * htL l, 0x15e0 + 16 * htL l)] u w2 := fun a ha => by
      rw [mw2, mw1, m_wh a (by intro r hr; exact ha r (by rw [List.mem_singleton.mp hr]; exact List.mem_cons_self)),
        mq4 a (by intro r hr; exact ha r (List.mem_cons_of_mem _ hr))]
    have spw2 : w2.getReg .x2 = BitVec.ofNat 64 F := (Rw2 _ (by decide)).trans I.regs.r2
    have aw3 := klBlk kl57 (by decide) w2 (pw2.trans raw1) (by simp [Result.obligs, kl57.res, Oblig.all])
    set w3 := kl57.res.toState w2
    have rw3 : RegsPreserved [.x5] w2 w3 := SymState.regsPreserved rfl w2 _
    have mw3 : ∀ a, w3.getMem a = w2.getMem a := SymState.memEq_of_nil rfl w2 _
    have t0v : w3.getReg .x5 = BitVec.ofNat 64 (F + 128) := by
      simp only [w3, Result.toState, SymState.toState_getReg, kl57.res, RegFile.get, E.eval, BinOp.eval, spw2, BitVec.ofNat_add]
    have aw4 := kl_rs.step w3 rfl
    set w4 := w3.setPC KG_PC_restore
    have spw4 : w4.getReg .x2 = BitVec.ofNat 64 F := (rw3 _ (by decide)).trans spw2
    have spw4n : (w4.getReg .x2).toNat = F := by rw [spw4, BitVec.toNat_ofNat]; omega
    obtain ⟨w5, aw5, pw5, g1, g8, g9, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g2, rw5, mw5⟩ :=
      SaveRestore.restore0_spec codeAt_KG_restore w4 rfl (by rw [spw4n]; omega) (by rw [spw4n]; omega)
    have sv4 : Saved leafSave69 F s w2 := I.saved.keep Mw2 (by decide) (by omega)
      (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega) (by decide)
    have S5 : ∀ p ∈ leafSave69, w5.getReg p.1 = s.getReg p.1 := by
      have H : ∀ o : Nat, w4.getMem (w4.getReg .x2 + BitVec.ofNat 64 o) = w2.getMem (BitVec.ofNat 64 (F + o)) := fun o => by
        simp [w4, spw4, mw3, BitVec.ofNat_add]
      have H0 : w4.getMem (w4.getReg .x2) = w2.getMem (BitVec.ofNat 64 (F + 0)) := by simp [w4, spw4, mw3]
      simp only [leafSave69, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨g1.trans (H0.trans (sv4 (.x1, 0) (by decide))), g8.trans ((H 8).trans (sv4 (.x8, 8) (by decide))),
        g9.trans ((H 16).trans (sv4 (.x9, 16) (by decide))), g18.trans ((H 24).trans (sv4 (.x18, 24) (by decide))),
        g19.trans ((H 32).trans (sv4 (.x19, 32) (by decide))), g20.trans ((H 40).trans (sv4 (.x20, 40) (by decide))),
        g21.trans ((H 48).trans (sv4 (.x21, 48) (by decide))), g22.trans ((H 56).trans (sv4 (.x22, 56) (by decide))),
        g23.trans ((H 64).trans (sv4 (.x23, 64) (by decide))), g24.trans ((H 72).trans (sv4 (.x24, 72) (by decide))),
        g25.trans ((H 80).trans (sv4 (.x25, 80) (by decide))), g26.trans ((H 88).trans (sv4 (.x26, 88) (by decide))),
        g27.trans ((H 96).trans (sv4 (.x27, 96) (by decide)))⟩
    refine ⟨30, 33, w5, le_rfl, ((((aw1.trans aw2).trans aw3).trans aw4).trans aw5), ⟨?_, fun r hr => ?_, fun a ha => ?_⟩,
      ⟨(rw5 _ (by decide)).trans ((rw3 _ (by decide)).trans v0), (rw5 _ (by decide)).trans ((rw3 _ (by decide)).trans v1),
       (rw5 _ (by decide)).trans ((rw3 _ (by decide)).trans v2)⟩, merkle_lt ans, ?_⟩
    · rw [pw5, ← g1, S5 (.x1, 0) (by decide)]
    · by_cases h2 : r = .x2
      · subst h2; exact (g2.trans t0v).trans hx2.symm
      by_cases h3 : r ∈ leafSave69.map Prod.fst
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h3; exact S5 p hp
      · have sub2 : ∀ r ∈ leafAll69, r ∈ callerClob ∨ r = .x2 ∨ r ∈ leafSave69.map Prod.fst := by decide
        have hA : r ∉ leafAll69 := fun h => (sub2 r h).elim hr (fun h => h.elim h2 h3)
        have h5 : r ≠ .x5 := fun h => hr (by subst h; decide)
        rw [rw5 r (by intro h; exact h3 (by revert h h2; cases r <;> decide)), show w4.getReg r = w3.getReg r from rfl, rw3 r (by simp [h5]),
          Rw2 r (fun h => hA ((by decide : ∀ r ∈ Reg.x24 :: callerClob, r ∈ leafAll69) r h)), I.keep r hA]
    · simp only [stk, hF, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
      rw [mw5, show w4.getMem a = w3.getMem a from rfl, mw3, Mw2 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega),
        I.mem a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)]
    · unfold Cost ExecCost.add; simp only [wireFoldLeaf, wireCircuit, mkQuery_blocks, ORACLE_QUERY_RISCV_CYCLES, kl41.res, kl43.res]; omega
  have htail' := htail.map (fun ans => (merkleNodeOf ans, (ws ++ ys).map Prod.snd))
  rw [map_eq_bind_pure_comp] at htail'
  refine htail'.conseq le_rfl ?_
  rintro v r c2 ⟨ans, ⟨q1, q2, q3, q4⟩, rfl⟩ _
  exact ⟨q1, q2, q3, cost_mono (cost_add (cost_steps _ _) (cost_add hc1 (cost_add hc q4))) (by omega) (by omega)⟩

/-! ### Keygen `ht_tree` (51w at `KG_PC_ht_tree = 0x1f90`) -/

private structure KgTreeRegs (t : MachineState) (F tree M i : Nat) : Prop where
  r2 : t.getReg .x2 = BitVec.ofNat 64 F
  r3 : t.getReg .x3 = 0x1000#64
  r8 : t.getReg .x8 = 3#64
  r9 : t.getReg .x9 = BitVec.ofNat 64 tree
  r18 : t.getReg .x18 = ADDR_L3_HEAP
  r21 : t.getReg .x21 = BitVec.ofNat 64 M
  r22 : t.getReg .x22 = BitVec.ofNat 64 i

private theorem KgTreeRegs.keep {s t : MachineState} {F tree M i : Nat} (h : KgTreeRegs s F tree M i)
    {cl : List Reg} (hr : RegsPreserved cl s t) (hc : ∀ r ∈ [Reg.x2, .x3, .x8, .x9, .x18, .x21, .x22], r ∉ cl) : KgTreeRegs t F tree M i := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hc
  exact ⟨(hr _ h1).trans h.r2, (hr _ h2).trans h.r3, (hr _ h3).trans h.r8, (hr _ h4).trans h.r9, (hr _ h5).trans h.r18, (hr _ h6).trans h.r21, (hr _ h7).trans h.r22⟩

private def kgTreeW (F : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1600, 0x1780), (0x3900, 0x3bd0), (0x4000, 0x40a0), (0x4100, 0x4228), (ADDR_L3_HEAP.toNat + 64, ADDR_L3_HEAP.toNat + 64 * 2 ^ htHeight 3), (F - 160, F + 112)]

private structure KgLeavesInv (F tree M : Nat) (s : MachineState) (i : Nat) (xs : List (Node × List Node)) (t : MachineState) : Prop where
  regs : KgTreeRegs t F tree M i
  keep : RegsPreserved treeAll s t
  mem : MemEqOutside (kgTreeW F) s t
  saved : Saved treeSave F s t
  tab : t.getMem (BitVec.ofNat 64 (F + 96)) = s.getReg .x16
  len : xs.length = i
  lt : ∀ x ∈ xs, x.1.toNat < MERKLE_RADIX
  nodes : ∀ j < i, NodeAt t (BitVec.ofNat 64 (ADDR_L3_HEAP.toNat + 32 * leafSlot 3 j)) (xs.getD j (0, [])).1

attribute [local irreducible] htShape msCyc

private theorem kg_fuel_ok : 20 + (nGrps 3 * 188173 + (4 + (msCyc 3 + (htShape 3).hard + 15))) ≤ trCyc 3 + msCyc 3 + trBl 3 := by
  unfold trCyc trBl
  have h : ∀ a b c d e : Nat, a ≤ b → 20 + (a + (4 + (c + d + 15))) ≤ (b + 1000) + c + (e + d) := fun _ _ _ _ _ h => by omega
  exact h _ _ _ _ _ (Nat.mul_le_mul_left (nGrps 3) (show 188173 ≤ 214173 by decide))

private theorem kg_cost_c : 20 + (nGrps 3 * 214173 + (4 + (msCyc 3 + 15))) ≤ trCyc 3 + msCyc 3 := by
  unfold trCyc; omega

private theorem kg_cost_b : 0 + (nGrps 3 * (4 * (htL 3 * (htW 3 - 1) + 2) + 5) + (0 + ((htShape 3).hard + 0))) ≤ trBl 3 := by
  unfold trBl; omega

/-- Keygen's 51w `CODE_ht_tree` satisfies `HtTreeSpec3Kg`. -/
theorem htTree_spec_kg : HtTreeSpec3Kg := by
  intro s seed tree heap m tab hpc htr hheap hm hm8 hmlo hmhi htab ht8 htlo hthi hseed hsp hgp ha0 ha1 ha2 ha5 ha6
  subst hheap
  obtain ⟨hs8, hslo, hshi⟩ := hsp
  simp only [MS_TAB_END] at hslo
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have hH3 : htHeight 3 = 9 := rfl
  have hN3 : htN 3 = 416 := rfl
  have hG3 : nGrps 3 = 104 := rfl
  have hT3 : tip0 3 = 208 := by decide
  have hHeap3 : ADDR_L3_HEAP.toNat = 0x50000 := rfl
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 112 := ⟨(s.getReg .x2).toNat - 112, by omega⟩
  have hx2 : s.getReg .x2 = BitVec.ofNat 64 (F + 112) := by rw [← hF, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hMe : BitVec.ofNat 64 m.toNat = m := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  set M := m.toNat
  have hMR : MetaR s M 3 := by
    rw [← hMe] at hm
    exact ⟨(congrArg s.getMem (BitVec.add_zero _).symm).trans (hm.get (by decide) (i := 0) (by decide)),
      hm.get (by decide) (i := 1) (by decide), hm.get (by decide) (i := 3) (by decide),
      hm.get (by decide) (i := 4) (by decide), hm.get (by decide) (i := 13) (by decide), hm.get (by decide) (i := 14) (by decide)⟩
  have hstill : ∀ {t : MachineState}, MemEqOutside (kgTreeW F) s t → MetaR t M 3 ∧ SkSeedInMem t seed := fun {t} hm' => by
    have K : ∀ a : Word, (a.toNat < 0x1000 ∨ F + 112 ≤ a.toNat) → t.getMem a = s.getMem a := fun a ha =>
      hm' a (by simp only [kgTreeW, hHeap3, hH3]; rngs; omega)
    exact ⟨⟨(K _ (by natw; omega)).trans hMR.m0, (K _ (by natw; omega)).trans hMR.m8, (K _ (by natw; omega)).trans hMR.m24,
      (K _ (by natw; omega)).trans hMR.m32, (K _ (by natw; omega)).trans hMR.m104, (K _ (by natw; omega)).trans hMR.m112⟩,
      ⟨(K _ (by natw; omega)).trans hseed.1, (K _ (by natw; omega)).trans hseed.2⟩⟩
  -- Prologue: [0] addi sp,-112; [1] jal t0, save+8; save2; [2..7] sd a6,96(sp), s0..s6
  have hf0 : (BitVec.ofNat 64 (F + 112) + 18446744073709551504#64 : Word) = BitVec.ofNat 64 F := by
    have := (treeFrame F).1; simpa using this
  have st0 := ktBlk kt0 (by decide) s (by rw [hpc]; rfl) (by simp [Result.obligs, kt0.res, Oblig.all])
  set s0 := kt0.res.toState s
  have r0 : RegsPreserved [.x2] s s0 := SymState.regsPreserved rfl s _
  have m0 : ∀ a, s0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have sp0 : s0.getReg .x2 = BitVec.ofNat 64 F := by
    simp only [s0, Result.toState, SymState.toState_getReg, kt0.res, RegFile.get, E.eval, BinOp.eval, hx2, hf0]
  have st_sv0 := kt_sv.step s0 rfl
  set s0b := (s0.setReg .x5 (KT 1 + 4#64)).setPC (KG_PC_save + 8#64)
  have sp0bn : (s0b.getReg .x2).toNat = F := by rw [show s0b.getReg .x2 = BitVec.ofNat 64 F from sp0, BitVec.toNat_ofNat]; omega
  obtain ⟨s1, st_sv1, p1, r_sv, m_sv⟩ := SaveRestore.save2_spec codeAt_KG_save s0b rfl (by rw [sp0bn]; omega) (by rw [sp0bn]; omega)
  have p1' : s1.pc = KT 2 := by rw [p1]; change (KT 1 + 4#64) &&& ~~~1#64 = KT 2; decide
  have r1 : RegsPreserved [.x2, .x5] s s1 := fun r hr => by
    have h5 : r ≠ .x5 := fun h => hr (by simp [h])
    have h2 : r ≠ .x2 := fun h => hr (by simp [h])
    rw [r_sv r (by simp), show s0b.getReg r = s0.getReg r from by
      simp only [s0b, MachineState.getReg_setPC]
      exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h5),
      r0 r (by simpa using h2)]
  have sp1 : s1.getReg .x2 = BitVec.ofNat 64 F := (r_sv _ (by decide)).trans sp0
  have m1 : MemEqOutside [(F, F + 88)] s s1 := fun a ha => by
    have ha' := ha _ List.mem_cons_self
    rw [m_sv a]; simp only [show s0b.getReg .x2 = BitVec.ofNat 64 F from sp0]
    repeat (rw [if_neg (by rintro rfl; natw at ha'; omega)])
    exact m0 a
  have sv1 : Saved treeSave F s s1 := by
    simp only [Saved, treeSave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    have hreg : ∀ r : Reg, r ≠ .x2 → r ≠ .x5 → s0b.getReg r = s.getReg r := fun r h2 h5 => by
      rw [show s0b.getReg r = s0.getReg r from by simp only [s0b, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h5)]
      exact r0 r (by simpa using h2)
    have hne : ∀ i j : Nat, i ≤ 80 → j ≤ 80 → i ≠ j → BitVec.ofNat 64 (F + i) ≠ BitVec.ofNat 64 (F + j) := fun i j hi hj hn h =>
      hn (by have := congrArg BitVec.toNat h; natw at this; omega)
    have hne0 : ∀ i : Nat, i ≤ 80 → i ≠ 0 → BitVec.ofNat 64 (F + i) ≠ BitVec.ofNat 64 F := fun i hi hn h =>
      hne i 0 hi (by decide) hn (by simpa using h)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [m_sv]; simp only [show s0b.getReg .x2 = BitVec.ofNat 64 F from sp0, bv_ofNat_add, Nat.add_zero, ↓reduceIte];
       repeat (first | rw [if_pos rfl] | rw [if_neg (hne0 _ (by decide) (by decide))] | rw [if_neg (hne _ _ (by decide) (by decide) (by decide))]);
       exact hreg _ (by decide) (by decide))
  have st1 := ktBlk kt2 (by decide) s1 p1' (by
    simp only [Result.obligs, kt2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, sp1]; oblw)
  set t1 := kt2.res.toState s1
  have rt1 : RegsPreserved treeAll s1 t1 := SymState.regsPreserved rfl s1 _
  have Rall : RegsPreserved treeAll s t1 := r1.trans rt1 (by decide) (fun _ h => h)
  have mt1 : ∀ a, a ≠ BitVec.ofNat 64 (F + 96) → t1.getMem a = s1.getMem a := fun a ha => by
    simp only [t1, Result.toState, SymState.toState_getMem, kt2.res, memEval, Addr.eval, E.eval, sp1, bv_ofNat_add]; rw [if_neg ha]
  have aP : Steps keygenImage s 20 20 t1 := Steps.of_eq (((st0.trans st_sv0).trans st_sv1).trans st1) rfl rfl
  have I0 : KgLeavesInv F tree M s 0 [] t1 := by
    refine ⟨⟨by simp only [t1, Result.toState, SymState.toState_getReg, kt2.res, RegFile.get, E.eval, sp1],
      (Rall _ (by decide)).trans hgp, (r1 _ (by decide)).trans ha0,
      (r1 _ (by decide)).trans ha1, (r1 _ (by decide)).trans ha2, (r1 _ (by decide)).trans (ha5.trans hMe.symm), rfl⟩,
      Rall, fun a ha => ?_, fun p hp => ?_, ?_, rfl, by simp, fun _ h => absurd h (by omega)⟩
    · simp only [kgTreeW] at ha; rngs at ha
      rw [mt1 a (by rintro rfl; natw at ha; omega), m1 a (by simp only [List.forall_mem_singleton]; omega)]
    · have hp80 : p.2 ≤ 80 := by revert p; decide
      rw [mt1 _ (by intro h; have := congrArg BitVec.toNat h; natw at this; omega)]; exact sv1 p hp
    · simp only [t1, Result.toState, SymState.toState_getMem, kt2.res, memEval, Addr.eval, E.eval, sp1, bv_ofNat_add, ↓reduceIte]
      exact r1 _ (by decide)
  -- One leaf (from KT 18 to KT 8 / KT 45)
  have leaf_step : ∀ (co : List Nat) (i : Nat) (xs : List (Node × List Node)) (t : MachineState), i < htN 3 →
      KgLeavesInv F tree M s i xs t → t.pc = KT 18 → t.getReg .x23 = ADDR_COEF_A → CoefAt t ADDR_COEF_A co →
      SimRun keygenImage t (htLeafM 3 tree i co []) 39038 (fun u a c => u.pc = (if i + 1 < htN 3 then KT 8 else KT 45) ∧
        KgLeavesInv F tree M s (i + 1) (xs ++ [a]) u ∧ u.getReg .x23 = ADDR_COEF_A ∧ CoefAt u ADDR_COEF_A co ∧
        Cost c 45538 (htL 3 * (htW 3 - 1) + 2)) := by
    intro co i xs t hi I hpc18 h23 hco
    have hMRt := (hstill I.mem).1
    have hb := leafSlot_bd (by decide : 3 < 4) hi
    -- [18..24] ht_leaf args
    have a18 := ktBlk kt18 (by decide) t hpc18 (by
      simp only [Result.obligs, kt18.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, I.regs.r21]; oblw)
    set u1 := kt18.res.toState t
    have r18 : RegsPreserved callerClob t u1 := SymState.regsPreserved rfl t _
    have m18 : ∀ a, u1.getMem a = t.getMem a := SymState.memEq_of_nil rfl t _
    -- [25] call ht_leaf
    obtain ⟨u2, a25, p25, ra25, r25, m25⟩ := call_step kt_c1 u1 rfl
    have R2 : RegsPreserved callerClob t u2 := r18.trans r25 (fun _ h => h) (by decide)
    have M2 : ∀ a, u2.getMem a = t.getMem a := fun a => (m25 a).trans (m18 a)
    have k25 : ∀ r ≠ Reg.x1, u2.getReg r = u1.getReg r := fun r hr => r25 r (by simpa using hr)
    have sp2 : (u2.getReg .x2).toNat = F := by rw [(I.regs.keep R2 (by decide)).r2, BitVec.toNat_ofNat]; omega
    have hrun := kg_htLeaf_spec u2 p25 3 tree i co ADDR_COEF_A (by decide) hi (Or.inl rfl)
      (coef_keep (rs := []) (fun a _ => M2 a) hco (Or.inl rfl) (by simp))
      ⟨by rw [sp2]; omega, by rw [sp2]; omega, by rw [sp2]; omega⟩ ((R2 _ (by decide)).trans I.regs.r3)
      ((k25 _ (by decide)).trans I.regs.r8) ((k25 _ (by decide)).trans I.regs.r9) ((k25 _ (by decide)).trans I.regs.r22)
      ((k25 _ (by decide)).trans (by simp only [u1, Result.toState, SymState.toState_getReg, kt18.res, RegFile.get, E.eval, BinOp.eval, I.regs.r21, hMRt.m24]))
      ((k25 _ (by decide)).trans (by simp only [u1, Result.toState, SymState.toState_getReg, kt18.res, RegFile.get, E.eval, BinOp.eval, I.regs.r21, hMRt.m32]; decide))
      ((k25 _ (by decide)).trans h23)
    refine (SimRun.then_steps_var (M := 26) (SimRun.steps_then (a18.trans a25) hrun) ?_).conseq (by simp only [kt18.res]; omega) (fun _ _ _ h _ => h)
    rintro u3 a c ⟨c1, ⟨⟨q1, q2, q3⟩, q4, q5, q6⟩, _, rfl⟩ _
    have R3 : RegsPreserved callerClob t u3 := R2.trans q2 (fun _ h => h) (fun _ h => h)
    have M3 : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3900, 0x3bd0), (F - 160, F)] t u3 := fun b hb => by
      rw [q3 b (by rw [stk, sp2]; exact hb), M2]
    have mem3 : MemEqOutside (kgTreeW F) s u3 := fun b hb => by
      simp only [kgTreeW] at hb; rngs at hb
      rw [M3 b (by rngs; omega), I.mem b (by simp only [kgTreeW]; rngs; exact hb)]
    have hMR3 := (hstill mem3).1
    -- [26..30] leaf_pos args
    have a26 := ktBlk kt26 (by decide) u3 (q1.trans ra25) (by
      simp only [Result.obligs, kt26.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, (I.regs.keep R3 (by decide)).r21]; oblw)
    set u4 := kt26.res.toState u3
    have r26 : RegsPreserved callerClob u3 u4 := SymState.regsPreserved rfl u3 _
    have m26 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil rfl u3 _
    -- [31] call leaf_pos
    obtain ⟨u5, a31, p31, ra31, r31, m31⟩ := call_step kt_c2 u4 rfl
    obtain ⟨u6, a31b, y10, y11, p31b, r31b, m31b⟩ := leafPos_spec codeAt_KG_leaf_pos u5 p31 3 i (by decide) hi
      ((r31 _ (by decide)).trans (I.regs.keep R3 (by decide)).r22)
      ((r31 _ (by decide)).trans (by simp only [u4, Result.toState, SymState.toState_getReg, kt26.res, RegFile.get, E.eval, BinOp.eval, (I.regs.keep R3 (by decide)).r21, hMR3.m104]))
    have R6 : RegsPreserved callerClob u3 u6 := (r26.trans r31 (fun _ h => h) (by decide)).trans r31b (fun _ h => h) (by decide)
    have M6 : ∀ b, u6.getMem b = u3.getMem b := fun b => (m31b b (by simp)).trans ((m31 b).trans (m26 b))
    have hMR6 := (hstill (fun b hb => (M6 b).trans (mem3 b hb))).1
    have Ku6 := I.regs.keep (R3.trans R6 (fun _ h => h) (fun _ h => h)) (by decide)
    have k31 : ∀ r ∈ [Reg.x13, .x14, .x15], u6.getReg r = u4.getReg r := fun r hr => by
      have h1 : ∀ r ∈ [Reg.x13, .x14, .x15], r ∉ [Reg.x5, .x10, .x11] ∧ r ∉ [Reg.x1] := by decide
      exact (r31b r (h1 r hr).1).trans (r31 r (h1 r hr).2)
    -- [32..44] store heap node, s6++, branch
    have e1 : (1#64 <<< ((BitVec.ofNat 64 (htHeight 3) - BitVec.ofNat 64 (shallow 3 i) : Word).toNat % 64) : Word) = BitVec.ofNat 64 (2 ^ (htHeight 3 - shallow 3 i)) := by
      rw [bv_ofNat_sub hb.2.2.2 (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : htHeight 3 - shallow 3 i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : htHeight 3 - shallow 3 i < 64), show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, shl_ofNat, Nat.one_mul]
    have e2 : (ADDR_L3_HEAP + (BitVec.ofNat 64 (2 ^ (htHeight 3 - shallow 3 i)) + BitVec.ofNat 64 (leafIdx 3 i)) <<< ((5#64 : Word).toNat % 64) : Word) =
        BitVec.ofNat 64 (ADDR_L3_HEAP.toNat + 32 * leafSlot 3 i) := by
      rw [← BitVec.ofNat_add, show (5#64 : Word).toNat % 64 = 5 from rfl, shl_ofNat, show ADDR_L3_HEAP = BitVec.ofNat 64 ADDR_L3_HEAP.toNat from rfl,
        ← BitVec.ofNat_add, Nat.mul_comm _ (2 ^ 5)]; rfl
    have e4 : (BitVec.ofNat 64 i + 1#64 : Word) = BitVec.ofNat 64 (i + 1) := (BitVec.ofNat_add _ _).symm
    have a32 := ktBlk kt32 (by decide) u6 (p31b.trans ra31) (by
      simp only [Result.obligs, kt32.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, Ku6.r21, Ku6.r18, y10, y11, hMR6.m0, e1, e2]
      have hslot := hb.2.2.1; simp only [ADDR_L3_HEAP] at *; oblw)
    set u7 := kt32.res.toState u6
    have r32 : RegsPreserved [.x5, .x6, .x22] u6 u7 := SymState.regsPreserved rfl u6 _
    have m32 : MemEqOutside [(ADDR_L3_HEAP.toNat + 32 * leafSlot 3 i, ADDR_L3_HEAP.toNat + 32 * leafSlot 3 i + 32)] u6 u7 := by
      apply SymState.memEqOutside u6 _
      intro kv hkv b hb'; simp only [kt32.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      have ha' := hb' _ List.mem_cons_self
      rcases hkv with rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, BinOp.eval, Ku6.r21, Ku6.r18, y10, y11, hMR6.m0, e1, e2] <;> rintro rfl <;> natw at ha' <;> omega
    have R7 : RegsPreserved (.x22 :: callerClob) t u7 :=
      (R3.trans R6 (fun _ h => h) (fun _ h => h)).trans r32 (fun _ h => List.mem_cons_of_mem _ h) (by decide)
    have M7 : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3900, 0x3bd0), (F - 160, F), (ADDR_L3_HEAP.toNat + 32 * leafSlot 3 i, ADDR_L3_HEAP.toNat + 32 * leafSlot 3 i + 32)] t u7 := fun b hb' => by
      rngs at hb'; rw [m32 b (by rngs; exact hb'.2.2.2.2), M6, M3 b (by rngs; exact ⟨hb'.1, hb'.2.1, hb'.2.2.1, hb'.2.2.2.1⟩)]
    have pu7 : u7.pc = if i + 1 < htN 3 then KT 8 else KT 45 := by
      simp only [u7, Result.toState, SymState.toState_pc, kt32.res, E.eval, CmpOp.eval, BinOp.eval, Ku6.r22, Ku6.r21, hMR6.m8, e4,
        ult_ofNat (show i + 1 < 2 ^ 64 by omega) (show htN 3 < 2 ^ 64 by decide)]
      by_cases h0 : i + 1 < htN 3 <;> (simp [h0]; decide)
    have K7 : ∀ b : Word, (0x1780 ≤ b.toNat ∧ b.toNat < 0x3900 ∨ 0x3bd0 ≤ b.toNat) → (b.toNat < F - 160 ∨ F ≤ b.toNat) →
        (b.toNat < ADDR_L3_HEAP.toNat + 32 * leafSlot 3 i ∨ ADDR_L3_HEAP.toNat + 32 * leafSlot 3 i + 32 ≤ b.toNat) → u7.getMem b = t.getMem b := fun b h1 h2 h3 =>
      M7 b (by rngs; omega)
    have hlen := I.len
    refine ⟨26, 26, u7, le_rfl, Steps.of_eq (((a26.trans a31).trans a31b).trans a32) rfl rfl, pu7,
      ⟨⟨(R7 _ (by decide)).trans I.regs.r2, (R7 _ (by decide)).trans I.regs.r3, (R7 _ (by decide)).trans I.regs.r8,
        (R7 _ (by decide)).trans I.regs.r9, (R7 _ (by decide)).trans I.regs.r18, (R7 _ (by decide)).trans I.regs.r21,
        (congrArg (· + 1#64) Ku6.r22).trans e4⟩,
       I.keep.trans R7 (fun _ h => h) (by decide), fun b hb' => ?_, fun p hp => ?_, ?_, by simp [hlen], ?_, fun j hj => ?_⟩,
      (R7 _ (by decide)).trans h23, coef_keep M7 hco (Or.inl rfl) (by have hslot := hb.2.1; rngs; simp only [hHeap3, show ADDR_COEF_A.toNat = 0x4100 from rfl] at *; omega),
      cost_mono (cost_add (cost_add (cost_steps _ _) q6) (cost_steps _ _)) (by simp only [kt18.res, kt26.res, kt32.res]; omega) (by omega)⟩
    · have hb'' := hb'; simp only [kgTreeW] at hb''; rngs at hb''
      rw [m32 b (by rngs; omega), M6, mem3 b hb']
    · have h80 : p.2 ≤ 80 := by revert p; decide
      rw [K7 _ (by natw; omega) (by natw; omega) (by simp only [ADDR_L3_HEAP] at *; natw; omega)]; exact I.saved p hp
    · rw [K7 _ (by natw; omega) (by natw; omega) (by simp only [ADDR_L3_HEAP] at *; natw; omega)]; exact I.tab
    · intro x hx; rcases List.mem_append.mp hx with h | h
      · exact I.lt x h
      · rw [List.mem_singleton.mp h]; exact q5
    · rw [getD_snoc _ _ _ _ (by omega), hlen]
      split_ifs with h
      · have hne := leafSlot_inj (by decide : 3 < 4) (by omega : j < htN 3) hi (by omega)
        have hbj := leafSlot_bd (by decide : 3 < 4) (by omega : j < htN 3)
        obtain ⟨o0, o8, o16⟩ := I.nodes j h
        refine ⟨?_, ?_, ?_⟩ <;> rw [K7 _ (by simp only [ADDR_L3_HEAP] at *; natw; omega) (by simp only [ADDR_L3_HEAP] at *; natw; omega) (by simp only [ADDR_L3_HEAP] at *; natw; omega)] <;> assumption
      · obtain rfl : j = i := by omega
        refine ⟨?_, ?_, ?_⟩ <;> (simp only [u7, Result.toState, SymState.toState_getMem, kt32.res, memEval, Addr.eval, E.eval, BinOp.eval, Ku6.r21, Ku6.r18, y10, y11, hMR6.m0, e1, e2, BitVec.add_zero]; memw)
        · exact (k31 .x13 (by decide)).trans q4.1
        · exact (k31 .x14 (by decide)).trans q4.2.1
        · exact (k31 .x15 (by decide)).trans q4.2.2
  -- One group of 4 leaves (from KT 8 to KT 8 / KT 45)
  have group_step : ∀ (g : Nat) (xs : List (Node × List Node)) (t : MachineState), 4 * g < htN 3 →
      KgLeavesInv F tree M s (4 * g) xs t → t.pc = KT 8 →
      SimRun keygenImage t (coefsM seed 3 tree g >>= fun co => seqM (fun j => htLeafM 3 tree (4 * g + j) co []) (grpLeaves 3 g) 0) 188173 (fun u ys c =>
        u.pc = (if 4 * g + grpLeaves 3 g < htN 3 then KT 8 else KT 45) ∧ KgLeavesInv F tree M s (4 * g + grpLeaves 3 g) (xs ++ ys) u ∧
        Cost c 214173 (4 * (htL 3 * (htW 3 - 1) + 2) + 5)) := by
    intro g xs t hg I hpc8
    have hMRt := (hstill I.mem).1
    have a8 := ktBlk kt8 (by decide) t hpc8 (by simp [Result.obligs, kt8.res, Oblig.all])
    set t2 := kt8.res.toState t
    have p8 : t2.pc = KT 10 := by
      simp only [t2, Result.toState, SymState.toState_pc, kt8.res, E.eval, CmpOp.eval, BinOp.eval, I.regs.r22, and3_ofNat, Nat.mul_mod_right]; rfl
    have r8 : RegsPreserved [.x5] t t2 := SymState.regsPreserved rfl t _
    have m8 : ∀ a, t2.getMem a = t.getMem a := SymState.memEq_of_nil rfl t _
    have a10 := ktBlk kt10 (by decide) t2 p8 (by
      simp only [Result.obligs, kt10.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, (I.regs.keep r8 (by decide)).r21]; oblw)
    set t3 := kt10.res.toState t2
    have r10 : RegsPreserved (.x23 :: callerClob) t t3 := r8.trans (SymState.regsPreserved rfl t2 _) (by decide) (fun _ h => h)
    have m10 : ∀ a, t3.getMem a = t.getMem a := fun a => (SymState.memEq_of_nil rfl t2 _ a).trans (m8 a)
    obtain ⟨t4, a17, p17, ra17, r17, m17⟩ := call_step kt_c0 t3 rfl
    have R4 : RegsPreserved (.x23 :: callerClob) t t4 := r10.trans r17 (fun _ h => h) (by decide)
    have M4 : ∀ a, t4.getMem a = t.getMem a := fun a => (m17 a).trans (m10 a)
    have k17 : ∀ r ≠ Reg.x1, t4.getReg r = t3.getReg r := fun r hr => r17 r (by simpa using hr)
    have sp4 : (t4.getReg .x2).toNat = F := by rw [(I.regs.keep R4 (by decide)).r2, BitVec.toNat_ofNat]; omega
    have x12 : t3.getReg .x12 = BitVec.ofNat 64 g := by
      simp only [t3, Result.toState, SymState.toState_getReg, kt10.res, RegFile.get, E.eval, BinOp.eval, (I.regs.keep r8 (by decide)).r22]
      rw [show (2#64 : Word).toNat % 64 = 2 from rfl, shr_ofNat _ 2 (by omega), show 4 * g / 2 ^ 2 = g by omega]
    have hcoRun := coefs_spec fieldAt_KG t4 p17 seed 3 tree g ADDR_COEF_A (by decide) (by unfold nGrps; omega) (Or.inl rfl)
      ⟨by rw [sp4]; omega, by rw [sp4]; omega, by rw [sp4]; omega⟩ (hstill (fun b hb => (M4 b).trans (I.mem b hb))).2
      ((k17 _ (by decide)).trans (I.regs.keep r8 (by decide)).r8) ((k17 _ (by decide)).trans (I.regs.keep r8 (by decide)).r9)
      ((k17 _ (by decide)).trans x12)
      ((k17 _ (by decide)).trans (by simp only [t3, Result.toState, SymState.toState_getReg, kt10.res, RegFile.get, E.eval, BinOp.eval, (I.regs.keep r8 (by decide)).r21, m8, hMRt.m8]))
      ((k17 _ (by decide)).trans (by simp only [t3, Result.toState, SymState.toState_getReg, kt10.res, RegFile.get, E.eval]))
    have hhead : SimRun keygenImage t (coefsM seed 3 tree g) 32013 (fun u co c => u.pc = KT 18 ∧ KgLeavesInv F tree M s (4 * g) xs u ∧
        u.getReg .x23 = ADDR_COEF_A ∧ CoefAt u ADDR_COEF_A co ∧ Cost c 32013 5) := by
      refine steps_run ((a8.trans a10).trans a17) (hcoRun.conseq (m₂ := 32000) le_rfl ?_) (by decide)
      rintro u co c ⟨⟨q1, q2, q3⟩, q4, _, q6⟩ _
      have Ru : RegsPreserved (.x23 :: callerClob) t u := R4.trans q2 (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h)
      have Mu : MemEqOutside [(0x1000, 0x1040), (0x4000, 0x40a0), (0x4100, 0x4228), (F - 160, F)] t u := fun b hb => by
        rw [q3 b (by rw [stk, sp4, show ADDR_COEF_A.toNat = 0x4100 from rfl]; rngs at hb ⊢; omega), M4]
      have K : ∀ b : Word, (0x19c0 ≤ b.toNat ∧ b.toNat < 0x4000 ∨ 0x4228 ≤ b.toNat) → (b.toNat < F - 160 ∨ F ≤ b.toNat) → u.getMem b = t.getMem b := fun b h1 h2 => Mu b (by rngs; omega)
      refine ⟨q1.trans ra17, ⟨I.regs.keep Ru (by decide), I.keep.trans Ru (fun _ h => h) (by decide), fun b hb => ?_, fun p hp => ?_, ?_, I.len, I.lt, fun j hj => ?_⟩,
        (q2 _ (by decide)).trans ((k17 _ (by decide)).trans (by simp only [t3, Result.toState, SymState.toState_getReg, kt10.res, RegFile.get, E.eval])),
        q4, cost_mono (cost_add (cost_steps _ _) q6) (by decide) (by decide)⟩
      · have hb'' := hb; simp only [kgTreeW] at hb''; rngs at hb''; rw [Mu b (by rngs; omega), I.mem b hb]
      · have h80 : p.2 ≤ 80 := by revert p; decide
        rw [K _ (by natw; omega) (by natw; omega)]; exact I.saved p hp
      · rw [K _ (by natw; omega) (by natw; omega)]; exact I.tab
      · have hbj := leafSlot_bd (by decide : 3 < 4) (by omega : j < htN 3)
        obtain ⟨o0, o8, o16⟩ := I.nodes j hj
        refine ⟨?_, ?_, ?_⟩ <;> rw [K _ (by simp only [ADDR_L3_HEAP] at *; natw; omega) (by simp only [ADDR_L3_HEAP] at *; natw; omega)] <;> assumption
    have hgl : grpLeaves 3 g = min 4 (htN 3 - 4 * g) := rfl
    refine (VfCommonHelpers.SimRun.bind_flat (m₂ := 4 * 39040) hhead ?_).conseq (by decide) (fun _ _ _ h _ => h)
    rintro u1 co c1 ⟨p1, I1, h23, hco, hc1⟩ _
    have loop := seqM_run (image := keygenImage) (f := fun j => htLeafM 3 tree (4 * g + j) co []) (n := grpLeaves 3 g) (m := 39040) (K := 45540) (B := htL 3 * (htW 3 - 1) + 2)
      (I := fun j ys u => u.pc = (if j < grpLeaves 3 g then KT 18 else if 4 * g + j < htN 3 then KT 8 else KT 45) ∧
        KgLeavesInv F tree M s (4 * g + j) (xs ++ ys) u ∧ u.getReg .x23 = ADDR_COEF_A ∧ CoefAt u ADDR_COEF_A co) ?_
      (grpLeaves 3 g) 0 [] u1 (by omega) ⟨by rw [p1, if_pos (by omega)], by rwa [List.append_nil], h23, hco⟩
    · refine loop.conseq (Nat.mul_le_mul_right _ (by omega)) ?_
      rintro u ys c ⟨⟨q1, q2, _, _⟩, hc⟩ _; rw [if_neg (by omega)] at q1
      exact ⟨q1, by simpa using q2, cost_mono (cost_add hc1 hc) (by have := Nat.mul_le_mul_right 45540 (show grpLeaves 3 g ≤ 4 by omega); omega)
        (by have := Nat.mul_le_mul_right (htL 3 * (htW 3 - 1) + 2) (show grpLeaves 3 g ≤ 4 by omega); omega)⟩
    · rintro j ys u hj ⟨q1, q2, q3, q4⟩
      rw [if_pos hj] at q1
      refine (SimRun.then_steps_var (M := 2) (leaf_step co (4 * g + j) (xs ++ ys) u (by omega) q2 q1 q3 q4) ?_).conseq le_rfl (fun _ _ _ h _ => h)
      rintro v a c ⟨e1, e2, e3, e4, e5⟩ _; rw [List.append_assoc] at e2
      by_cases hj' : j + 1 < grpLeaves 3 g
      · rw [if_pos (by omega)] at e1
        have b1 := ktBlk kt8 (by decide) v e1 (by simp [Result.obligs, kt8.res, Oblig.all])
        set w := kt8.res.toState v
        have b2 : w.pc = KT 18 := by
          simp only [w, Result.toState, SymState.toState_pc, kt8.res, E.eval, CmpOp.eval, BinOp.eval, e2.regs.r22, and3_ofNat]
          have hne : (4 * g + j + 1) % 4 ≠ 0 := by omega
          have : (BitVec.ofNat 64 ((4 * g + j + 1) % 4) != 0#64) = true := bne_iff_ne.mpr (ofNat_ne (by omega) (by omega) hne)
          rw [this]; rfl
        have b3 : RegsPreserved [.x5] v w := SymState.regsPreserved rfl v _
        have b4 : ∀ a, w.getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
        have nk : ∀ {a : Word} {nd : Node}, NodeAt v a nd → NodeAt w a nd := fun h => ⟨(b4 _).trans h.1, (b4 _).trans h.2.1, (b4 _).trans h.2.2⟩
        refine ⟨2, 2, w, le_rfl, b1, ⟨by rw [b2, if_pos hj'], ⟨e2.regs.keep b3 (by decide), e2.keep.trans b3 (fun _ h => h) (by decide),
          fun b hb => (b4 b).trans (e2.mem b hb), fun p hp => (b4 _).trans (e2.saved p hp), (b4 _).trans e2.tab, e2.len, e2.lt, fun j hj => nk (e2.nodes j hj)⟩,
          (b3 _ (by decide)).trans e3, coef_keep (rs := []) (fun a _ => b4 a) e4 (Or.inl rfl) (by simp)⟩, cost_mono (cost_add e5 (cost_steps _ _)) (by omega) (by omega)⟩
      · exact ⟨0, 0, v, by decide, Steps.refl _, ⟨by rw [e1, if_neg hj']; rfl, e2, e3, e4⟩, cost_mono (cost_add e5 (cost_steps _ _)) (by omega) (by omega)⟩
  -- All groups + ms_search + restore2
  have hleaves : SimRun keygenImage t1 (htLeavesM seed 3 tree none []) (nGrps 3 * 188173) (fun u xs c =>
      u.pc = KT 45 ∧ KgLeavesInv F tree M s (htN 3) xs u ∧ Cost c (nGrps 3 * 214173) (nGrps 3 * (4 * (htL 3 * (htW 3 - 1) + 2) + 5))) := by
    have e : htLeavesM seed 3 tree none [] = List.flatten <$> seqM (fun g => coefsM seed 3 tree g >>= fun co =>
        seqM (fun j => htLeafM 3 tree (4 * g + j) co []) (grpLeaves 3 g) 0) (nGrps 3) 0 := by rw [map_eq_bind_pure_comp]; rfl
    have loop := seqM_run (image := keygenImage) (n := nGrps 3) (m := 188173) (K := 214173) (B := 4 * (htL 3 * (htW 3 - 1) + 2) + 5)
      (f := fun g => coefsM seed 3 tree g >>= fun co => seqM (fun j => htLeafM 3 tree (4 * g + j) co []) (grpLeaves 3 g) 0)
      (I := fun g xss u => u.pc = (if 4 * g < htN 3 then KT 8 else KT 45) ∧ KgLeavesInv F tree M s (min (4 * g) (htN 3)) xss.flatten u) ?_
      (nGrps 3) 0 [] t1 (by omega) ⟨by rw [if_pos (by decide)]; rfl, by rw [Nat.mul_zero, Nat.zero_min]; exact I0⟩
    · rw [e]; refine (loop.map List.flatten).conseq le_rfl ?_
      rintro u ys c ⟨xss, ⟨⟨q1, q2⟩, q3⟩, rfl⟩ _; rw [if_neg (by decide)] at q1; rw [Nat.min_eq_right (by decide), List.nil_append] at q2; exact ⟨q1, q2, q3⟩
    · rintro g xss u hg ⟨q1, q2⟩
      rw [if_pos (by omega)] at q1; rw [Nat.min_eq_left (by omega)] at q2
      refine (group_step g _ u (by omega) q2 q1).conseq le_rfl ?_
      rintro v ys c ⟨e1, e2, e3⟩ _
      refine ⟨⟨?_, ?_⟩, e3⟩
      · have hgl4 : grpLeaves 3 g = 4 := by unfold grpLeaves; rw [hN3]; omega
        rw [e1, hgl4, show 4 * g + 4 = 4 * (g + 1) by omega]
      · have hgl4 : grpLeaves 3 g = 4 := by unfold grpLeaves; rw [hN3]; omega
        rw [hgl4] at e2
        rw [List.flatten_append, List.flatten_singleton, show min (4 * (g + 1)) (htN 3) = 4 * g + 4 by rw [hN3]; omega]; exact e2
  clear leaf_step group_step
  unfold htTreeS
  refine steps_run (m := nGrps 3 * 188173 + (4 + (msCyc 3 + (htShape 3).hard + 15))) aP ?_ kg_fuel_ok
  refine VfCommonHelpers.SimRun.bind_flat hleaves ?_
  clear hleaves aP I0 st1 mt1 rt1 Rall t1 st_sv1 m_sv r_sv sv1 m1 sp1 r1 p1' p1 s1 st_sv0 s0b sp0bn sp0 m0 r0 st0 s0 hf0 hstill hMR
  rintro t2 xs c2 ⟨p2, I2, hc2⟩ _
  -- [45..47] ms_search args
  have a45 := ktBlk kt45 (by decide) t2 p2 (by simp only [Result.obligs, kt45.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, I2.regs.r2]; oblw)
  set t3 := kt45.res.toState t2
  have r45 : RegsPreserved [.x10, .x11, .x12] t2 t3 := SymState.regsPreserved rfl t2 _
  have m45 : ∀ a, t3.getMem a = t2.getMem a := SymState.memEq_of_nil rfl t2 _
  obtain ⟨t4, a48, p48, ra48, r48, m48⟩ := call_step kt_c3 t3 rfl
  have M4 : ∀ b, t4.getMem b = t2.getMem b := fun b => (m48 b).trans (m45 b)
  have R4 : RegsPreserved callerClob t2 t4 := r45.trans r48 (by decide) (by decide)
  have k4 : ∀ r ≠ Reg.x1, t4.getReg r = t3.getReg r := fun r hr => r48 r (by simpa using hr)
  have sp4 : t4.getReg .x2 = BitVec.ofNat 64 F := (R4 _ (by decide)).trans I2.regs.r2
  have sp4n : (t4.getReg .x2).toNat = F := by rw [sp4, BitVec.toNat_ofNat]; omega
  obtain ⟨nds, hnds⟩ : ∃ nds, xs.map Prod.fst = nds := ⟨_, rfl⟩
  have hnl : nds.length = htN 3 := by rw [← hnds, List.length_map, I2.len]
  have hnt : ∀ x ∈ nds, InMerkle x := by rw [← hnds]; intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact I2.lt y hy
  have hnd : ∀ i < htN 3, NodeAt t4 (BitVec.ofNat 64 (ADDR_L3_HEAP.toNat + 32 * leafSlot 3 i)) (nds.getD i 0) := fun i hi => by
    have h := I2.nodes i hi; rw [← fst_getD, hnds] at h; exact ⟨(M4 _).trans h.1, (M4 _).trans h.2.1, (M4 _).trans h.2.2⟩
  have htab4 : MsTabAt t4 tab 3 := fun i hi => by
    have hn : (tab + BitVec.ofNat 64 (8 * i)).toNat = tab.toNat + 8 * i := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [M4, I2.mem _ (by simp only [kgTreeW, hHeap3, hH3]; rngs; rw [hn]; omega)]; exact htab i hi
  have run := Sr.TopE.ms_spec_keygen t4 (htCtx 3 tree nds) (htShape 3) (htHeight 3) 3 tree tab ADDR_L3_HEAP p48 (.ht 3 tree nds (by decide) htr) rfl
    htab4 ht8 (by rw [sp4n]; omega) hthi (by decide) (by decide) (by decide)
    (fun i h1 h2 => by
      obtain ⟨⟨b1, b2⟩, b3, b4⟩ := tipLeaf_slot (by decide : 3 < 4) h1 h2
      have g1 := hnd _ b1; have g2 := hnd _ b3
      rw [b2, show 32 * (2 * i) = 64 * i by omega, BitVec.ofNat_add] at g1
      rw [b4, show 32 * (2 * i + 1) = 64 * i + 32 by omega, BitVec.ofNat_add] at g2
      exact ⟨g1, g2⟩)
    ⟨by rw [sp4n]; omega, by rw [sp4n]; simp only [MS_TAB_END]; omega, by rw [sp4n]; omega⟩ ((R4 _ (by decide)).trans I2.regs.r3)
    ((k4 _ (by decide)).trans (by simp only [t3, Result.toState, SymState.toState_getReg, kt45.res, RegFile.get, E.eval, BinOp.eval, I2.regs.r2, bv_ofNat_add]; exact I2.tab.trans ha6))
    ((k4 _ (by decide)).trans I2.regs.r18) ((k4 _ (by decide)).trans I2.regs.r9)
  simp only [hnds]
  refine steps_run (m := msCyc 3 + (htShape 3).hard + 15) (a45.trans a48) ?_ (by simp only [kt45.res]; omega)
  have run' := run.map (fun t => (⟨nds, xs.map Prod.snd, t⟩ : TreeOut))
  rw [map_eq_bind_pure_comp] at run'
  refine (SimRun.then_steps_var (M := 15) run' ?_).conseq le_rfl (fun _ _ _ h _ => h)
  rintro t5 r c5 ⟨top, ⟨⟨p5, r5, m5⟩, hc5, q5⟩, rfl⟩ _
  rw [stk, sp4n] at m5
  have sp5 : t5.getReg .x2 = BitVec.ofNat 64 F := (r5 _ (by decide)).trans sp4
  have a49 := ktBlk kt49 (by decide) t5 (p5.trans ra48) (by simp [Result.obligs, kt49.res, Oblig.all])
  set t5b := kt49.res.toState t5
  have r49 : RegsPreserved [.x5] t5 t5b := SymState.regsPreserved rfl t5 _
  have m49 : ∀ a, t5b.getMem a = t5.getMem a := SymState.memEq_of_nil rfl t5 _
  have t0v : t5b.getReg .x5 = BitVec.ofNat 64 (F + 112) := by
    simp only [t5b, Result.toState, SymState.toState_getReg, kt49.res, RegFile.get, E.eval, BinOp.eval, sp5, BitVec.ofNat_add]
  have a50 := kt_rs.step t5b rfl
  set t5c := t5b.setPC (KG_PC_restore + 8#64)
  have sp5c : t5c.getReg .x2 = BitVec.ofNat 64 F := (r49 _ (by decide)).trans sp5
  have sp5cn : (t5c.getReg .x2).toNat = F := by rw [sp5c, BitVec.toNat_ofNat]; omega
  obtain ⟨t6, a50b, p6, g1, g8, g9, g18, g19, g20, g21, g22, g23, g24, g25, g2, r6, m6⟩ :=
    SaveRestore.restore2_spec codeAt_KG_restore t5c rfl (by rw [sp5cn]; omega) (by rw [sp5cn]; omega)
  have M6 : MemEqOutside [(0x1000, 0x1060), (ADDR_L3_HEAP.toNat + 64, ADDR_L3_HEAP.toNat + 64 * tip0 3), (MS_STATE, MS_TAB_END), (F - 144, F)] t2 t6 := fun b hb => by
    rw [m6, show t5c.getMem b = t5b.getMem b from rfl, m49, m5 b hb, M4]
  simp only [MS_STATE, MS_TAB_END] at M6 ⊢
  have sv : ∀ p ∈ treeSave, t6.getReg p.1 = s.getReg p.1 := by
    have H : ∀ o : Nat, o ≤ 80 → t5c.getMem (t5c.getReg .x2 + BitVec.ofNat 64 o) = t2.getMem (BitVec.ofNat 64 (F + o)) := fun o ho => by
      have hm2 : t5.getMem (BitVec.ofNat 64 (F + o)) = t2.getMem (BitVec.ofNat 64 (F + o)) := by
        rw [m5 _ (by rngs; simp only [hHeap3, hT3, MS_STATE, MS_TAB_END] at *; natw; omega), M4]
      simpa [t5c, sp5c, m49, BitVec.ofNat_add] using hm2
    have H0 : t5c.getMem (t5c.getReg .x2) = t2.getMem (BitVec.ofNat 64 (F + 0)) := by
      have hm2 : t5.getMem (BitVec.ofNat 64 (F + 0)) = t2.getMem (BitVec.ofNat 64 (F + 0)) := by
        rw [m5 _ (by rngs; simp only [hHeap3, hT3, MS_STATE, MS_TAB_END] at *; natw; omega), M4]
      simpa [t5c, sp5c, m49] using hm2
    simp only [treeSave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨g1.trans (H0.trans (I2.saved (.x1, 0) (by decide))), g8.trans ((H 8 (by decide)).trans (I2.saved (.x8, 8) (by decide))),
      g9.trans ((H 16 (by decide)).trans (I2.saved (.x9, 16) (by decide))), g18.trans ((H 24 (by decide)).trans (I2.saved (.x18, 24) (by decide))),
      g19.trans ((H 32 (by decide)).trans (I2.saved (.x19, 32) (by decide))), g20.trans ((H 40 (by decide)).trans (I2.saved (.x20, 40) (by decide))),
      g21.trans ((H 48 (by decide)).trans (I2.saved (.x21, 48) (by decide))), g22.trans ((H 56 (by decide)).trans (I2.saved (.x22, 56) (by decide))),
      g23.trans ((H 64 (by decide)).trans (I2.saved (.x23, 64) (by decide))), g24.trans ((H 72 (by decide)).trans (I2.saved (.x24, 72) (by decide))),
      g25.trans ((H 80 (by decide)).trans (I2.saved (.x25, 80) (by decide)))⟩
  refine ⟨15, 15, t6, le_rfl, (a49.trans a50).trans a50b, ⟨?_, fun r hr => ?_, fun b hb => ?_⟩, ?_, ⟨hnl, hnt, fun i hi => ?_⟩, ?_⟩
  · rw [p6, ← g1, sv (.x1, 0) (by decide)]
  · by_cases h2 : r = .x2
    · subst h2; exact (g2.trans t0v).trans hx2.symm
    by_cases hs : r ∈ treeSave.map Prod.fst
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs; exact sv p hp
    · have h1 : ∀ r ∈ treeAll, r ∈ callerClob ∨ r = .x2 ∨ r ∈ treeSave.map Prod.fst := by decide
      have hA : r ∉ treeAll := fun h => (h1 r h).elim hr (fun h => h.elim h2 hs)
      have h5 : r ≠ .x5 := fun h => hr (by subst h; decide)
      rw [r6 r (by intro h; exact hs (by revert h h2; cases r <;> decide)), show t5c.getReg r = t5b.getReg r from rfl, r49 r (by simp [h5]), r5 r hr, R4 r hr, I2.keep r hA]
  · have hb' := hb; simp only [stk, hF] at hb'; rngs at hb'
    rw [M6 b (by rngs; simp only [hHeap3, hT3, hH3] at *; omega),
      I2.mem b (by simp only [kgTreeW, hHeap3, hH3]; rngs; exact ⟨hb'.1, hb'.2.1, hb'.2.2.1, hb'.2.2.2.1, hb'.2.2.2.2.1, hb'.2.2.2.2.2.1, by omega⟩)]
  · refine cost_mono (cost_add (cost_steps _ _) (cost_add hc2 (cost_add (cost_steps _ _) (cost_add hc5 (cost_steps _ _))))) ?_ ?_
    · simpa only [kt45.res] using kg_cost_c
    · exact kg_cost_b
  · have hb := leafSlot_bd (by decide : 3 < 4) hi
    have hb2 := leafSlot_tip (by decide : 3 < 4) hi
    have h := I2.nodes i hi; rw [← fst_getD, hnds] at h
    rw [show ADDR_L3_HEAP + BitVec.ofNat 64 (32 * (2 ^ (htHeight 3 - shallow 3 i) + leafIdx 3 i)) = BitVec.ofNat 64 (ADDR_L3_HEAP.toNat + 32 * leafSlot 3 i) by
      rw [show ADDR_L3_HEAP = BitVec.ofNat 64 ADDR_L3_HEAP.toNat from rfl, ← BitVec.ofNat_add]; rfl]
    refine h.of_memEqOutside M6 ?_ ?_ ?_ <;> rngs <;> simp only [hHeap3, hT3, hH3, MS_STATE, MS_TAB_END] at hb hb2 ⊢ <;> natw <;> omega
  · have x6 : t6.getReg .x10 = t5.getReg .x10 := ((r6 _ (by decide)).trans (show t5c.getReg .x10 = t5b.getReg .x10 from rfl)).trans (r49 _ (by decide))
    cases top with
    | none => exact x6.trans q5
    | some p => exact ⟨x6.trans q5.1, q5.2.congr (fun a => (m6 a).trans ((show t5c.getMem a = t5b.getMem a from rfl).trans (m49 a)))⟩

end ShrincsGolfCandidate.S2769.Machine.TreeKg
