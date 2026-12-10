import ShrincsGolfCandidate.Match.Machine.HtSignTreeR

/-!
# The end of a tree round: word 129 of `ht_sign` and `hs_again`

The program asks the message call of the accepted pair once more and drops the answer. With `mid_run` this gives `TreeRSpec`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.HtS.TR

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### The scheme side -/

/-- The repeated call, after a success. -/
def askTop (tr lf l : Nat) : Nat ⊕ (LayerOut × List Nat) → OracleComp HashSpec (Nat ⊕ (LayerOut × List Nat))
  | .inl k => pure (.inl k)
  | .inr x => do
    let _ ← hQuery (wireHWots (l + 1) tr lf 0 x.1.top.1 x.1.top.2)
    pure (.inr x)

/-- The repeated call is the last one of the tree. -/
theorem signTree_again (U : WordFn) (seed : BitVec 128) (p : HTPos) (l ctr : Nat) (pre up : Pre) (ds : List Nat) : signTreeS (againU U) seed p l ctr pre up ds =
    signTreeS U seed p l ctr pre up ds >>= askTop (htTree (l + 1) p.nat) (p.leafAt (l + 1)) l := by
  simp only [signTreeS, htTreeU, againU, bind_assoc]
  refine bind_congr fun lv => bind_congr fun r => ?_
  rcases r with _ | ⟨q, a⟩
  · simp only [pure_bind, askTop]
  · simp only [pure_bind, bind_assoc, askTop, nodesOf, upCtx, if_true]

/-! ### The program -/

shrincs_block a0 := symRun {} (hsC 89 1) (hsP 89) 60
shrincs_block a1 := symRun { noAlias := true } (CODE_hs_again.take 20) SG_PC_hs_again 60
shrincs_block a2 := symRun {} ((CODE_hs_again.drop 21).take 1) (SG_PC_hs_again + 84#64) 60

/-- The block of the call. -/
theorem a1_run {s : MachineState} {l tr lf : Nat} {a b : Node} (hpc : s.pc = SG_PC_hs_again) (hl : l < 3) (hlf : lf < 1024) (h11 : s.getReg .x11 = BitVec.ofNat 64 0x100000) (h20 : s.getReg .x20 = BitVec.ofNat 64 (l + 1))
    (h21 : s.getReg .x21 = BitVec.ofNat 64 tr) (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (ha : NodeAt s (BitVec.ofNat 64 0x100040) a) (hb : NodeAt s (BitVec.ofNat 64 0x100060) b)
    (ka : InMerkle a) (kb : InMerkle b) :
    ∃ t, Steps signImage s 20 20 t ∧ t.pc = SG_PC_hs_again + 80#64 ∧ t.getReg .x5 = 0#64 ∧ t.getReg .x10 = 0x1000#64 ∧ t.getReg .x11 = 64#64 ∧ t.getReg .x12 = 0x1040#64 ∧
      (∀ j < 8, t.getMem (0x1000#64 + BitVec.ofNat 64 (8 * j)) = if j = 0 then BitVec.ofNat 64 (TAG_H_WOTS + ((l + 1) % 16) * 2 ^ 8 + (lf % 4096) * 2 ^ 12 + (0 % 2 ^ 24) * 2 ^ 24 +
          nodeHiBit a * 2 ^ 48 + nodeHiBit b * 2 ^ 49)
        else if j = 1 then BitVec.ofNat 64 tr else if j = 2 then nodeLo0 a else if j = 3 then nodeLo1 a else if j = 4 then nodeLo0 b else if j = 5 then nodeLo1 b else 0) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] s t ∧ MemEqOutside [(0x1000, 0x1040)] s t := by
  obtain ⟨a0', a1', _⟩ := ha
  obtain ⟨b0', b1', _⟩ := hb
  simp only [bv_ofNat_add, Nat.reduceAdd] at a0' a1' b0' b1'
  have e8 := shlN (a := l + 1) (k := 8) (by decide) (by omega)
  have e12 := shlN (a := lf) (k := 12) (by decide) (by omega)
  have eh := hdr_or l hl lf hlf
  have ew : TAG_H_WOTS + ((l + 1) % 16) * 2 ^ 8 + (lf % 4096) * 2 ^ 12 + (0 % 2 ^ 24) * 2 ^ 24 + nodeHiBit a * 2 ^ 48 + nodeHiBit b * 2 ^ 49 = 4 + (l + 1) * 2 ^ 8 + lf * 2 ^ 12 := by
    rw [merkle_hiBit_zero ka, merkle_hiBit_zero kb, Nat.mod_eq_of_lt (by omega : l + 1 < 16), Nat.mod_eq_of_lt (by omega : lf < 4096)]; unfold TAG_H_WOTS; omega
  have hc : CodeAt signImage SG_PC_hs_again (CODE_hs_again.take 20) := by have := CodeAt.sub codeAt_SG_hs_again 0 20 (by decide); simpa using this
  refine ⟨_, symRun_sound a1 hc s hpc ?_, by simp only [Result.toState_pc, a1.res, E.eval]; decide, rfl, rfl, rfl, rfl, fun j hj => ?_, SymState.regsPreserved rfl s _,
    memOne (by decide) fun x hx => ?_⟩
  · ev [a1.res, h11]
    repeat' first | exact accN0 (by omega) (by omega) | decide | refine ⟨?_, ?_⟩
  · rw [ew]
    interval_cases j <;> ev [a1.res, h11, h20, h21, h22, rsh8, rsh12, e8, e12, eh] <;> simp [a0', a1', b0', b1']
  · have k : ∀ n : Nat, 0x1000 ≤ n → n < 0x1040 → x ≠ BitVec.ofNat 64 n := hx
    ev [a1.res, h11, h20, h21, h22, rsh8, rsh12, e8, e12, eh]
    simp [k]

/-- Word 129 and `hs_again`. -/
theorem again_run {s : MachineState} {l tr lf : Nat} {a b : Node} (hpc : s.pc = hsP 89) (hl : l < 3) (hlf : lf < 1024) (h11 : s.getReg .x11 = BitVec.ofNat 64 0x100000) (h20 : s.getReg .x20 = BitVec.ofNat 64 (l + 1))
    (h21 : s.getReg .x21 = BitVec.ofNat 64 tr) (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (ha : NodeAt s (BitVec.ofNat 64 0x100040) a) (hb : NodeAt s (BitVec.ofNat 64 0x100060) b)
    (ka : InMerkle a) (kb : InMerkle b) :
    SimRun signImage s (hQuery (wireHWots (l + 1) tr lf 0 a b)) 24 (fun t _ c => t.pc = hsP 121 ∧ RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] s t ∧
      MemEqOutside [(0x1000, 0x1060)] s t ∧ Cost c 24 1) := by
  have s0 : Steps signImage s 1 1 (a0.res.toState s) := hs_steps 89 1 a0 (by decide) s hpc (by simp [Result.obligs, a0.res, Oblig.all])
  have r0 : RegsPreserved [] s (a0.res.toState s) := SymState.regsPreserved rfl s _
  have m0 : ∀ x, (a0.res.toState s).getMem x = s.getMem x := SymState.memEq_of_nil rfl s _
  have p0 : (a0.res.toState s).pc = SG_PC_hs_again := by simp only [Result.toState_pc, a0.res, E.eval]
  generalize a0.res.toState s = s' at *
  have M0 : MemEqOutside [] s s' := fun x _ => m0 x
  obtain ⟨u, s1, p1, v5, v10, v11, v12, hw, r1, m1⟩ := a1_run p0 hl hlf ((r0 _ (by simp)).trans h11) ((r0 _ (by simp)).trans h20) ((r0 _ (by simp)).trans h21) ((r0 _ (by simp)).trans h22)
    (node_frame M0 ha (by decide) (by simp)) (node_frame M0 hb (by decide) (by simp)) ka kb
  have hf : fetch signImage u = some (.base .ECALL) := by rw [CodeAt.fetch_at codeAt_SG_hs_again 20 0x00000073#32 rfl u p1, decode_ecall]
  have hva : hashArgumentsValid u = true := hashArgumentsValid_of u _ _ 1 v10 v11 v12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput u = wireHWots (l + 1) tr lf 0 a b := by
    unfold wireHWots
    exact hashInput_eq_mkQuery u _ 1 le_rfl _ v10 v11 (by decide) (by decide) hw
  refine srun (m := 2) (s0.trans s1) ?_ (by decide)
  refine (SimRun.of_hash hf v5 hva hq).then_steps_var (M := 1) ?_
  rintro _ ans _ ⟨rfl, rfl⟩ _
  have hwo : MemEqOutside [(0x1040, 0x1060)] u (writeHash u ans) := fun x hx => by
    have hx := hx (0x1040, 0x1060) (List.mem_cons_self ..)
    apply writeHash_getMem_ne <;> rw [v12] <;> rintro rfl <;> revert hx <;> decide
  have hzp : (writeHash u ans).pc = SG_PC_hs_again + 84#64 := by rw [writeHash_pc, p1]; decide
  have hzr : ∀ r, (writeHash u ans).getReg r = u.getReg r := writeHash_getReg u ans
  generalize writeHash u ans = z at *
  have s2 := symRun_sound a2 (CodeAt.sub codeAt_SG_hs_again 21 1 (by decide)) z hzp (by simp [Result.obligs, a2.res, Oblig.all])
  have r3 : RegsPreserved [] z (a2.res.toState z) := SymState.regsPreserved rfl z _
  have m3 : ∀ x, (a2.res.toState z).getMem x = z.getMem x := SymState.memEq_of_nil rfl z _
  refine ⟨1, 1, _, le_rfl, s2, by simp only [Result.toState_pc, a2.res, E.eval]; decide, fun r hr => ?_, fun x hx => ?_, ?_⟩
  · rw [r3 r (by simp), hzr, r1 r hr, r0 r (by simp)]
  · rngat hx
    rw [m3, hwo x (by rng; omega), m1 x (by rng; omega), m0]
  · have : (wireHWots (l + 1) tr lf 0 a b).blocks = 1 := mkQuery_blocks _ _ _
    simp only [Cost, ExecCost.add, this]; omega

/-- **One tree of `ht_sign`.** -/
theorem tree_round (hT : HtTreeUSpec) : TreeRSpec := by
  intro s seed t3 gd F l ctr pre up ds hF hl hpc env wt sb h8
  obtain ⟨hlo, hhi, _⟩ := hF.num
  have hlu : gd.pos.leafAt (l + 1) < 1024 := lt_of_lt_of_le (pos_nums gd.pos (l := l + 1) (by omega)).1 ((by decide : ∀ k < 4, htN k ≤ 1024) _ (by omega))
  have hLu : htL (l + 1) ≤ 22 := by interval_cases l <;> decide
  obtain ⟨o1, o2, o3⟩ := off_nums (l := l) (by omega)
  obtain ⟨_, _, _, _, h37, _⟩ := pos_nums gd.pos (l := l) (by omega)
  have hmA : ∀ j, mnodeA j = 0x30a0 + 32 * j := fun _ => rfl
  rw [signTree_again]
  have hm := mid_run hT s seed t3 gd F l ctr pre up ds hF hl hpc env wt sb h8
  generalize trCyc l + msCyc l + PC * mTop l = T at *
  refine (SimRun.bind_flat (m₂ := 25) hm ?_).conseq (by omega) fun _ _ _ h _ => h
  rintro t r c ⟨rt, mt, ct, hr⟩ _
  rcases r with k | ⟨o, d⟩
  · exact sdone (Steps.refl _) ⟨rt, mt, cost_mono (cost_add ct (cost_st 0 0)) (by omega) (by omega), hr⟩ (Nat.zero_le _)
  obtain ⟨p1, x11, lr, got, lim, pt, ⟨na, nb⟩, ka, kb⟩ := hr
  have q := (again_run p1 hl hlu x11 lr.x20 lr.x21 lr.x22 na nb ka kb).map fun _ => (.inr (o, d) : Nat ⊕ (LayerOut × List Nat))
  rw [map_eq_bind_pure_comp] at q
  refine q.conseq (by omega) ?_
  rintro u _ c2 ⟨_, ⟨p2, r2, m2, c2'⟩, rfl⟩ _
  refine ⟨rt.trans r2 (fun _ h => h) (by decide), fun a ha => ?_, cost_mono (cost_add ct c2') (by omega) (by omega), p2, LR.keep lr r2 (by decide),
    ⟨?_, wdigs_frame m2 got.wd hLu (by rng; omega), got.lt⟩, ⟨?_, ?_, w2_frame (by omega) m2 lim.rem (by rng; omega), fun c hc => ?_, fun j hj => ?_⟩, pt.frame m2 (by omega) (by rng; omega)⟩
  · rw [m2 a, mt a ha]
    simp only [treeR, uMem, List.cons_append, List.nil_append] at ha
    rngat ha
    omega
  · rw [← got.ctr, ctr_addr]; exact fr m2 (by omega) (by rng; omega)
  · rw [← lim.ctr, ctr_addr]; exact fr m2 (by omega) (by rng; omega)
  · have := lim.nonce
    rw [NonceAt, non_addr] at this ⊢
    exact (fr m2 (by omega) (by rng; omega)).trans this
  · have e : slotA (1 + htChainOff l + c) = slotA (1 + htChainOff l) + 32 * c := by unfold slotA; ring
    exact node_frame m2 (lim.chains c hc) (by omega) (by rng; omega)
  · have e : laySlot gd.pos l + j < pEnd gd.pos l := Nat.add_lt_add_left hj _
    exact node_frame m2 (lim.path j hj) (by rw [hmA]; omega) (by rng; rw [hmA]; omega)

end ShrincsGolfCandidate.S2769.Machine.HtS.TR
