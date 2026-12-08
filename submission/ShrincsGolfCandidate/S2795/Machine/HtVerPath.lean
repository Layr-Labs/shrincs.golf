import ShrincsGolfCandidate.S2795.Machine.HtVerClimb

/-! # `ht_verify`: the path of one layer -/

namespace ShrincsGolfCandidate.S2795.Machine.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.RepSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

variable {s0 : MachineState} {gd : GoodDigest} {p : ParsedSig} {authTop : Node}

/-! ### The path as a list -/

/-- Path of layer `l`, as in `verifyLayerM`. -/
def pathOf (q : HTPos) (sg : ParsedSig) (auth0 : Node) (l : Nat) : List Node :=
  auth0 :: (List.range (singleLen q l)).map (fun j => sg.node (singleOff q l + j)) ++
    (List.range (htDbl l)).map fun j => sg.node (dblOff l + j)

theorem shallow_le (l lf : Nat) (hl : l < 4) (hlf : lf < htN l) : shallow l lf ≤ l % 2 := by
  unfold shallow
  split_ifs with h
  · interval_cases l <;> simp only [htN, htDeep] at h hlf <;> omega
  · omega

theorem leafAt_lt (q : HTPos) (l : Nat) (hl : l < 4) : q.leafAt l < htN l := by
  interval_cases l
  exacts [q.lf0.isLt, q.lf1.isLt, q.lf2.isLt, q.lf3.isLt]

theorem singleLen_eq (q : HTPos) (l : Nat) (hl : l < 4) : singleLen q l = l % 2 - shallow l (q.leafAt l) := by
  have := shallow_le l _ hl (leafAt_lt q l hl)
  unfold singleLen
  interval_cases l <;> simp only [htHeight, htDbl] <;> omega

theorem path_dbl (q : HTPos) (sg : ParsedSig) (auth0 : Node) (l j : Nat) (hl : l < 4) (hk : l % 2 < shallow l (q.leafAt l) + j)
    (hj : shallow l (q.leafAt l) + j < htHeight l) : (pathOf q sg auth0 l).getD j 0 =
      sg.node (dblOff l + (shallow l (q.leafAt l) + j - 1 - l % 2)) := by
  have hs := shallow_le l _ hl (leafAt_lt q l hl)
  have hL := singleLen_eq q l hl
  have hd : htHeight l = htDbl l + 1 + l % 2 := by interval_cases l <;> rfl
  unfold pathOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hL]; omega)]
  simp only [List.length_cons, List.length_map, List.length_range, hL]
  rw [List.getElem?_map, List.getElem?_range (by omega), Option.map_some, Option.getD_some, show j - (l % 2 - shallow l (q.leafAt l) + 1) = shallow l (q.leafAt l) + j - 1 - l % 2 by omega]

theorem singleOff_odd (q : HTPos) : singleOff q 1 = q.sh ∧ (shallow 3 (q.leafAt 3) = 0 → singleOff q 3 = 1) ∧ q.sh ≤ 2 := by
  have h4 := singleOff_four q
  have h0 := singleLen_eq q 0 (by decide)
  have h3 := singleLen_eq q 3 (by decide)
  have e4 : singleOff q 4 = singleOff q 3 + singleLen q 3 := rfl
  have e3 : singleOff q 3 = q.sh + singleLen q 0 + singleLen q 1 + singleLen q 2 := rfl
  have e1 : singleOff q 1 = q.sh + singleLen q 0 := rfl
  simp only [N_SINGLE] at h4
  omega

theorem path_single (q : HTPos) (sg : ParsedSig) (auth0 : Node) (l : Nat) (hl : l < 4) (h1 : l % 2 = 1) (hs : shallow l (q.leafAt l) = 0) :
    (pathOf q sg auth0 l).getD 1 0 = sg.node (singleOff q l) := by
  have hL := singleLen_eq q l hl
  rw [hs, h1] at hL
  unfold pathOf
  rw [hL]; rfl

/-! ### Choice of the sibling -/

shrincs_block b164 := symRun { noAlias := true } (sl 164 1) (pcv 164) 60
shrincs_block b165 := symRun { noAlias := true } (sl 165 5) (pcv 165) 60
shrincs_block b170 := symRun { noAlias := true } (sl 170 2) (pcv 170) 60

/-- Address of the doubled node that the climb reads at height `k`. -/
def dAd (l k : Nat) : Nat := mnodeA (dblOff l + (k - 1 - l % 2))

theorem dblOff_le : ∀ l < 4, dblOff l + htDbl l ≤ 37 := by decide

theorem dbl_node (V : Env s0 gd p authTop) {s : MachineState} (hF : Fr s0 s) {l j : Nat} (auth0 : Node) (hl : l < 4) (hk : l % 2 < shallow l (gd.pos.leafAt l) + j)
    (hj : shallow l (gd.pos.leafAt l) + j < if l = 3 then 8 else htHeight l) :
    NdA s (dAd l (shallow l (gd.pos.leafAt l) + j)) ((pathOf gd.pos p auth0 l).getD j 0) := by
  have hd : htHeight l = htDbl l + 1 + l % 2 := by interval_cases l <;> rfl
  have h37 := dblOff_le l hl
  have hj' : shallow l (gd.pos.leafAt l) + j < htHeight l := by
    by_cases h3 : l = 3
    · subst h3; simp only [if_pos rfl] at hj; exact lt_trans hj (by decide)
    · rwa [if_neg h3] at hj
  rw [path_dbl gd.pos p auth0 l j hl hk hj']
  unfold dAd
  generalize shallow l (gd.pos.leafAt l) + j = k at *
  have hS : ∀ i < 36, Saf (mnodeA i) ∧ Saf (mnodeA i + 8) ∧ Saf (mnodeA i + 16) := fun i hi => by unfold Saf mnodeA; omega
  have hlt : dblOff l + (k - 1 - l % 2) < 36 := by
    by_cases h3 : l = 3
    · subst h3; simp only [ite_true] at hj
      have : dblOff 3 = 30 := rfl
      omega
    · have : ∀ l < 3, dblOff l + htDbl l ≤ 30 := by decide
      have := this l (by omega)
      omega
  obtain ⟨a, b, c⟩ := hS (dblOff l + (k - 1 - l % 2)) hlt
  exact V.node hF _ _ (V.sig.nodes _ hlt) a b c

/-- The loop head: address of the next sibling. -/
theorem next_sib (V : Env s0 gd p authTop) {s : MachineState} (hF : Fr s0 s) {l j tree lf : Nat} (auth0 : Node) (hl : l < 4) (hj1 : 1 ≤ j)
    (hj : shallow l (gd.pos.leafAt l) + j < climbN l) (hR : LR s0 l tree lf s) (hpc : s.pc = pcv 164)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 (dAd l (shallow l (gd.pos.leafAt l) + j)))
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 (shallow l (gd.pos.leafAt l) + j)) (hx27 : s.getReg .x27 = BitVec.ofNat 64 (l % 2)) :
    ∃ t n A, n ≤ 6 ∧ Steps verifyImage s n n t ∧ t.pc = pcv 172 ∧ t.getReg .x5 = BitVec.ofNat 64 A ∧ A % 8 = 0 ∧ A + 24 ≤ 0x1000000 ∧
      NdA t A ((pathOf gd.pos p auth0 l).getD j 0) ∧ t.getReg .x24 = BitVec.ofNat 64 (dAd l (shallow l (gd.pos.leafAt l) + j + 1)) ∧
      RegsPreserved [.x5, .x6, .x24] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h9 := climbN_le l hl
  have hH : climbN l ≤ htHeight l := by interval_cases l <;> decide
  have s1 := stp b164 (by decide) s hpc (by simp [Result.obligs, b164.res, Oblig.all])
  have p1 : (b164.res.toState s).pc = if l % 2 < shallow l (gd.pos.leafAt l) + j then pcv 170 else pcv 165 := by
    simp only [Result.toState, SymState.toState_pc, b164.res, E.eval, CmpOp.eval, hx26, hx27]
    rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    simp only [decide_eq_true_eq]
  have r1 : RegsPreserved [.x5, .x6, .x24] s (b164.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (b164.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u24 : (b164.res.toState s).getReg .x24 = s.getReg .x24 := rfl
  generalize b164.res.toState s = u at *
  have hid : ∀ r ∈ ([.x5, .x6, .x24] : List Reg), r ∈ ([.x5, .x6, .x24] : List Reg) := fun _ h => h
  have h37 := dblOff_le l hl
  have hd : htHeight l = htDbl l + 1 + l % 2 := by interval_cases l <;> rfl
  by_cases h1 : l % 2 < shallow l (gd.pos.leafAt l) + j
  · rw [if_pos h1] at p1
    have s2 := stp b170 (by decide) u p1 (by simp [Result.obligs, b170.res, Oblig.all])
    have hn := dbl_node V hF auth0 hl h1 (by
      by_cases h3 : l = 3
      · subst h3; simp only [if_pos rfl]; exact hj
      · rw [if_neg h3]; omega)
    refine ⟨_, _, dAd l (shallow l (gd.pos.leafAt l) + j), by decide, s1.trans s2, rfl, u24.trans hx24, by unfold dAd mnodeA; omega, by unfold dAd mnodeA; omega,
      ?_, ?_, r1.trans (SymState.regsPreserved (clob := [.x5, .x6, .x24]) rfl u _) hid hid, fun a => (SymState.memEq_of_nil rfl u _ a).trans (m1 a)⟩
    · have m2 : ∀ a, (b170.res.toState u).getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u _ a).trans (m1 a)
      simpa only [NdA, m2] using hn
    · simp only [Result.toState, SymState.toState_getReg, b170.res, RegFile.get, E.eval, BinOp.eval, u24, hx24]
      refine (bv_ofNat_add _ 32).trans (congrArg _ ?_)
      unfold dAd mnodeA; omega
  · rw [if_neg h1] at p1
    have e1 : l % 2 = 1 := by omega
    have es : shallow l (gd.pos.leafAt l) = 0 := by omega
    obtain rfl : j = 1 := by omega
    obtain ⟨o1, o3, o6⟩ := singleOff_odd gd.pos
    obtain ⟨i, hi, e⟩ : ∃ i, i < 36 ∧ i = singleOff gd.pos l ∧ s0.getMem (BitVec.ofNat 64 (0x13c0 + 8 * l)) = BitVec.ofNat 64 (mnodeA i) := by
      obtain rfl | rfl : l = 1 ∨ l = 3 := by omega
      · exact ⟨gd.pos.sh, by omega, o1.symm, V.dig.sing1⟩
      · exact ⟨1, by omega, (o3 es).symm, V.dig.sing3⟩
    have ea : BitVec.ofNat 64 l <<< 3 + 5056#64 = BitVec.ofNat 64 (0x13c0 + 8 * l) := by interval_cases l <;> rfl
    have uv : u.getMem (BitVec.ofNat 64 (0x13c0 + 8 * l)) = BitVec.ofNat 64 (mnodeA i) := by
      rw [m1, V.get hF _ (by unfold Saf; omega), e.2]
    have hva := ofNat_valid (a := 0x13c0 + 8 * l) (by omega) (by omega)
    have u8 : u.getReg .x8 = BitVec.ofNat 64 l := (r1 _ (by decide)).trans hR.x8
    have s2 := stp b165 (by decide) u p1 (by
      simp only [Result.obligs, b165.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, u8, and_true]
      exact ea ▸ hva)
    have m2 : ∀ a, (b165.res.toState u).getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u _ a).trans (m1 a)
    refine ⟨_, _, mnodeA i, by decide, s1.trans s2, rfl, ?_, by unfold mnodeA; omega, by unfold mnodeA; omega,
      ?_, ?_, r1.trans (SymState.regsPreserved (clob := [.x5, .x6, .x24]) rfl u _) hid hid, m2⟩
    · simp only [Result.toState, SymState.toState_getReg, b165.res, RegFile.get, E.eval, BinOp.eval, u8]
      exact (congrArg u.getMem ea).trans uv
    · have hn := V.node hF (mnodeA i) _ (V.sig.nodes i hi) (by unfold Saf mnodeA; omega) (by unfold Saf mnodeA; omega) (by unfold Saf mnodeA; omega)
      rw [path_single _ _ _ l hl e1 es, ← e.1]
      simpa only [NdA, m2] using hn
    · refine (u24.trans hx24).trans (congrArg _ ?_)
      unfold dAd mnodeA; omega

/-! ### The loop -/

abbrev loopClob : List Reg := .x24 :: bodyClob

theorem climb_loop (V : Env s0 gd p authTop) {l tree lf : Nat} (auth0 : Node) (hl : l < 4) : ∀ (n j idx A : Nat) (cur : Node) (raw : BitVec 256) (s : MachineState),
    shallow l (gd.pos.leafAt l) + j + n + 1 = climbN l → idx < 1024 → Fr s0 s → LR s0 l tree lf s → s.pc = pcv 172 → s.getReg .x5 = BitVec.ofNat 64 A →
    A % 8 = 0 → A + 24 ≤ 0x1000000 → NdA s A ((pathOf gd.pos p auth0 l).getD j 0) → NodeRegs s .x20 .x21 .x22 cur →
    s.getReg .x23 = BitVec.ofNat 64 (climbN l) → s.getReg .x24 = BitVec.ofNat 64 (dAd l (shallow l (gd.pos.leafAt l) + j + 1)) → s.getReg .x25 = BitVec.ofNat 64 idx →
    s.getReg .x26 = BitVec.ofNat 64 (shallow l (gd.pos.leafAt l) + j) → s.getReg .x27 = BitVec.ofNat 64 (l % 2) →
    SimRun verifyImage s (htVerifyClimbM l tree (n + 1) (shallow l (gd.pos.leafAt l) + j) idx cur raw ((pathOf gd.pos p auth0 l).drop j)) (91 * (n + 1))
      (fun t r c => t.pc = pcv 209 ∧ NodeRegs t .x20 .x21 .x22 r.1 ∧ t.getReg .x24 = BitVec.ofNat 64 (dAd l (climbN l)) ∧
        t.getReg .x25 = BitVec.ofNat 64 (idx / 2 ^ (n + 1)) ∧ RegsPreserved loopClob s t ∧ MemEqOutside [(0x1000, 0x1060)] s t ∧
        Cost c (91 * (n + 1)) (((List.range' (shallow l (gd.pos.leafAt l) + j) (n + 1)).map fun k => 1 + htNodeExtra l k).sum)) := by
  intro n
  induction n with
  | zero =>
    intro j idx A cur raw s hjn hi hF hR hpc hx5 h8 hA hs hc hx23 hx24 hx25 hx26 hx27
    have hb := body_spec (s := s) hl (k := shallow l (gd.pos.leafAt l) + j) (by omega) hi hR hpc hx5 h8 hA hs hc hx25 hx23 hx26 hx27
    rw [htVerifyClimbM]
    simp only [htVerifyClimbM, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero] at hb ⊢
    refine (SimRun.bind_flat hb (m₂ := 0) (fun t ans c ht _ => simPure _ (Steps.refl t) ?_)).conseq (by omega) (fun _ _ _ h _ => h)
    obtain ⟨q1, q2, q3, q4, _, q6, q7, q8⟩ := ht
    rw [if_neg (by omega)] at q1
    refine ⟨q1, q2, ?_, by simpa using q3, q6.mono (by decide), q7,
      costMono (costAdd q8 (costSteps 0 0)) (by omega) (by simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)⟩
    rw [q6 .x24 (by decide), hx24, show shallow l (gd.pos.leafAt l) + j + 1 = climbN l by omega]
  | succ n ih =>
    intro j idx A cur raw s hjn hi hF hR hpc hx5 h8 hA hs hc hx23 hx24 hx25 hx26 hx27
    have hb := body_spec (s := s) hl (k := shallow l (gd.pos.leafAt l) + j) (by omega) hi hR hpc hx5 h8 hA hs hc hx25 hx23 hx26 hx27
    rw [htVerifyClimbM]
    have e0 : ((pathOf gd.pos p auth0 l).drop j).getD 0 0 = (pathOf gd.pos p auth0 l).getD j 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero]
    simp only [e0, List.drop_drop]
    refine (SimRun.bind_flat hb (m₂ := 6 + 91 * (n + 1)) (fun t ans c ht _ => ?_)).conseq (by omega) (fun _ _ _ h _ => h)
    obtain ⟨q1, q2, q3, q4, _, q6, q7, q8⟩ := ht
    rw [if_pos (by omega)] at q1
    have hFt : Fr s0 t := hF.step q7 (by simp)
    have hRt := hR.keep q6 (by decide)
    obtain ⟨u, m, B, hm, st, up, u5, uB, uB2, un, u24, ur, um⟩ := next_sib V hFt (j := j + 1) auth0 hl (by omega) (by omega) hRt q1
      ((q6 .x24 (by decide)).trans hx24) q4 ((q6 .x27 (by decide)).trans hx27)
    have hFu : Fr s0 u := hFt.step (rs := []) (fun a _ => um a) (by simp)
    have h := ih (j + 1) (idx / 2) B (merkleNodeOf (htNodeExtra l (shallow l (gd.pos.leafAt l) + j)) ans) ans u (by omega) (by omega) hFu (hRt.keep ur (by decide)) up u5 uB uB2 un
      (nrKeep q2 ur (by decide)) (by rw [ur .x23 (by decide), q6 .x23 (by decide), hx23]) u24 ((ur .x25 (by decide)).trans q3)
      ((ur .x26 (by decide)).trans q4) (by rw [ur .x27 (by decide), q6 .x27 (by decide), hx27])
    refine (simPre st h (Q := _) (fun v r c' hv => ?_)).conseq (by omega) (fun _ _ _ h _ => h)
    obtain ⟨w1, w2, w3, w4, w6, w7, w8⟩ := hv
    refine ⟨w1, w2, w3, ?_, ((q6.mono (by decide)).trans (ur.mono (c₂ := loopClob) (by decide)) (fun _ h => h) (fun _ h => h)).trans w6 (fun _ h => h) (fun _ h => h),
      fun a ha => (w7 a ha).trans ((um a).trans (q7 a ha)),
      costMono (costAdd q8 (costAdd (costSteps _ _) w8)) (by omega) (by
        rw [show List.range' (shallow l (gd.pos.leafAt l) + j) (n + 1 + 1) =
          (shallow l (gd.pos.leafAt l) + j) :: List.range' (shallow l (gd.pos.leafAt l) + (j + 1)) (n + 1) by
            rw [List.range'_succ, Nat.add_assoc], List.map_cons, List.sum_cons]; omega)⟩
    rw [w4, Nat.div_div_eq_div_mul, ← pow_succ']

end ShrincsGolfCandidate.S2795.Machine.HtVer
