import ShrincsGolfCandidate.Bgs4.Machine.WidthLiftChain
import ShrincsGolfCandidate.Bgs4.Machine.WidthBuildFields
import ShrincsGolfCandidate.Bgs4.Machine.WidthBuildLeaf
import ShrincsGolfCandidate.Bgs4.Machine.WidthBuildMerge
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthBuild
open ShrincsGolf Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Wire Scheme Rv Base Images BuildTree
set_option linter.unusedSimpArgs false
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000
open private htL_le_23 two_mul_xor_one two_mul_add_one_xor_one nat_xor_one_ne nat_xor_one_symm hbtAuthCheck_spec hbtPushNext_spec treehashMRet getD_append_sing treehashM_ret_eq from ShrincsGolfCandidate.Bgs4.Machine.BuildTree

theorem subtree {image : Image} [WidthLift.Mirror image] {base rcBase wsnBase : Word} [WidthLift.Gate image (base+148#64)] [WidthLift.Gate image (base+496#64)] [WidthLift.Gate image (base+740#64)] [WidthLift.Gate image (rcBase+92#64)]
    (lay : HtBuildTreeLayout image base rcBase wsnBase)
    (skSeed : BitVec 128) (layer tree height sigBase : Nat)
    (targetLeaf : Option Nat) (saveV : Option (Nat → Nat)) (sp : Word)
    (hl : layer < 16) (hh1 : 1 ≤ height) (hh2 : height ≤ 10)
    (htl_lt : ∀ tl, targetLeaf = some tl → tl < 2 ^ height)
    (hsp_al : sp.toNat % 8 = 0) (hsp_lo : 0x2e00 ≤ sp.toNat - 48) (hsp_hi : sp.toNat ≤ MEMORY_BYTES) :
    ∀ (k baseIdx : Nat) (s : MachineState),
      k ≤ height → (baseIdx + 1) * 2 ^ k ≤ 2 ^ height →
      s.pc = base + BitVec.ofNat 64 (4 * 9) →
      s.getReg .x2 = sp - 48#64 →
      s.getReg .x9 = BitVec.ofNat 64 layer →
      s.getReg .x18 = BitVec.ofNat 64 tree →
      s.getReg .x19 = BitVec.ofNat 64 height →
      s.getReg .x20 = targetLeafWord targetLeaf →
      s.getReg .x21 = BitVec.ofNat 64 sigBase →
      s.getReg .x22 = BitVec.ofNat 64 (baseIdx * 2 ^ k) →
      s.getReg .x23 = BitVec.ofNat 64 (2 ^ height) →
      s.getReg .x26 = BitVec.ofNat 64 (htL layer) →
      s.getReg .x27 = BitVec.ofNat 64 (htW layer - 1) →
      s.getMem 16#64 = skSeed.extractLsb' 0 64 →
      s.getMem 24#64 = skSeed.extractLsb' 64 64 →
      (∀ tl, targetLeaf = some tl →
        sigBase + htL layer + height ≤ TOTAL_NODES ∧
        (tl / 2 ^ k = baseIdx → SigHiZeroRange sigBase (sigBase + htL layer + k) s) ∧
        (k < height → tl / 2 ^ k = baseIdx ^^^ 1 →
          (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + (sigBase + htL layer + k) / 8))).getLsbD
            ((sigBase + htL layer + k) % 8) = false) ∧
        ∃ vf, saveV = some vf ∧ ∀ ci < htL layer, vf ci ≤ htW layer - 1 ∧
          (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci) →
      WidthLift.Run (WidthLift.physical image) s (treehashM skSeed layer tree targetLeaf saveV k baseIdx) (subtreeMaxSteps k)
        (fun t res cost =>
          t.pc = base + BitVec.ofNat 64 (4 * 141) ∧
          t.getReg .x22 = BitVec.ofNat 64 ((baseIdx + 1) * 2 ^ k - 1) ∧
          t.getReg .x24 = BitVec.ofNat 64 k ∧
          t.getReg .x25 = BitVec.ofNat 64 baseIdx ∧
          t.getReg .x14 = nodeLo0 res.1 ∧
          t.getReg .x15 = nodeLo1 res.1 ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
          RegsPreserved hbtBodyClob s t ∧
          HbtMemFrame sp targetLeaf sigBase (sigBase + htL layer + height) s t ∧
          StackSavedPreserved sp s t ∧
          TStackPreservedFrom k s t ∧
          (∀ tl, targetLeaf = some tl → tl / 2 ^ k = baseIdx →
            res.2.1.length = k ∧ res.2.2.length = htL layer ∧
            (∀ ci < htL layer, SigNodeAt t (sigBase + ci) (res.2.2.getD ci 0)) ∧
            (∀ h < k, SigNodeAt t (sigBase + htL layer + h) (res.2.1.getD h 0)) ∧
            (∀ idx < TOTAL_NODES, (idx < sigBase ∨ sigBase + htL layer + k ≤ idx) → SigSlotEq s t idx)) ∧
          (∀ tl, targetLeaf = some tl → k < height → tl / 2 ^ k = baseIdx ^^^ 1 →
            SigNodeAt t (sigBase + htL layer + k) res.1 ∧
            (∀ idx < TOTAL_NODES, idx ≠ sigBase + htL layer + k → SigSlotEq s t idx)) ∧
          (∀ tl, targetLeaf = some tl → tl / 2 ^ k ≠ baseIdx → ¬ (k < height ∧ tl / 2 ^ k = baseIdx ^^^ 1) →
            ∀ idx < TOTAL_NODES, SigSlotEq s t idx) ∧
          cost.steps ≤ subtreeMaxSteps k ∧ cost.cycles ≤ subtreeMaxCycles k) := by
  intro k
  induction k with
  | zero =>
    intro baseIdx s _ hbound hpc hsp hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs10 hs11 hsk0 hsk1 hsave
    have h2pow_le : 2 ^ height ≤ 1024 := Nat.pow_le_pow_right (by decide) hh2
    have hbi_lt : baseIdx < 4096 := by simp at hbound; omega
    have hleaf := leaf lay skSeed layer tree baseIdx sigBase targetLeaf saveV sp
      hl hbi_lt (fun x hx => lt_of_lt_of_le (htl_lt x hx) (by omega)) hsp_al hsp_lo hsp_hi
      s hpc hsp hs1 hs2 hs4 hs5 (by simpa using hs6) hs10 hs11 hsk0 hsk1
      (fun h => by
        obtain ⟨hsb, hhz, _, vf, hvf, hdigs⟩ := hsave baseIdx h
        exact ⟨by omega, by simpa using hhz (by simp), vf, hvf, hdigs⟩)
    unfold treehashM
    have htl_lt' : ∀ tl, targetLeaf = some tl → tl < 2 ^ height := htl_lt
    refine (WidthLift.Run.bind (ideal₂ := fun r => pure (r.1, [], r.2)) (m₂ := 24)
      (P₂ := fun _ _ _ t res c2 =>
        t.pc = base + BitVec.ofNat 64 (4 * 141) ∧
        t.getReg .x22 = BitVec.ofNat 64 ((baseIdx + 1) * 2 ^ 0 - 1) ∧
        t.getReg .x24 = BitVec.ofNat 64 0 ∧
        t.getReg .x25 = BitVec.ofNat 64 baseIdx ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        RegsPreserved hbtBodyClob s t ∧
        HbtMemFrame sp targetLeaf sigBase (sigBase + htL layer + height) s t ∧
        StackSavedPreserved sp s t ∧
        TStackPreservedFrom 0 s t ∧
        (∀ tl, targetLeaf = some tl → tl / 2 ^ 0 = baseIdx →
          res.2.1.length = 0 ∧ res.2.2.length = htL layer ∧
          (∀ ci < htL layer, SigNodeAt t (sigBase + ci) (res.2.2.getD ci 0)) ∧
          (∀ h < 0, SigNodeAt t (sigBase + htL layer + h) (res.2.1.getD h 0)) ∧
          (∀ idx < TOTAL_NODES, (idx < sigBase ∨ sigBase + htL layer + 0 ≤ idx) → SigSlotEq s t idx)) ∧
        (∀ tl, targetLeaf = some tl → 0 < height → tl / 2 ^ 0 = baseIdx ^^^ 1 →
          SigNodeAt t (sigBase + htL layer + 0) res.1 ∧
          (∀ idx < TOTAL_NODES, idx ≠ sigBase + htL layer + 0 → SigSlotEq s t idx)) ∧
        (∀ tl, targetLeaf = some tl → tl / 2 ^ 0 ≠ baseIdx → ¬ (0 < height ∧ tl / 2 ^ 0 = baseIdx ^^^ 1) →
          ∀ idx < TOTAL_NODES, SigSlotEq s t idx) ∧
        ∃ kA, kA ≤ 24 ∧ c2 = ⟨kA, kA, 0, 0⟩)
      hleaf (fun s1 lRes c1 ⟨hs1_pc, hlen2, hs1_14, hs1_15, hs1_16, hs1_22, hs1_24, hs1_25, hregsL, hhighL, hnoneL, hsigL, hslotL, hsvL, hstL, hcyL⟩ _ => by
        obtain ⟨kA, t, hstA, hkA, htpc, hregsA, hhighA, htsA, hnoneA, hsigA, hslotA, hauthA⟩ :=
          hbtAuthCheck_spec lay layer height 0 baseIdx sigBase targetLeaf lRes.1 hh1 hh2 (Nat.zero_le _) hbi_lt htl_lt'
            s1 hs1_pc (by rw [hregsL .x19 (by decide), hs3]) (by rw [hregsL .x20 (by decide), hs4])
            (by rw [hregsL .x21 (by decide), hs5]) hs1_24 hs1_25 (by rw [hregsL .x26 (by decide), hs10])
            hs1_14 hs1_15 hs1_16
            (fun tl htl _ hmatch => by
              obtain ⟨hsb, _, hhz0, _⟩ := hsave tl htl
              have hne_lf : targetLeaf ≠ some baseIdx := by
                rw [htl]; intro heq; injection heq with heq'; subst heq'
                simp only [pow_zero, Nat.div_one] at hmatch
                exact nat_xor_one_ne tl hmatch.symm
              have htl_xor : tl / 2 ^ 0 = baseIdx ^^^ 1 := by
                rw [hmatch, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
              refine ⟨by omega, ?_⟩
              exact (hslotL (sigBase + htL layer + 0) (by omega) (fun h => absurd h hne_lf)).hi_zero
                (hhz0 (by omega) htl_xor))
        refine (WidthLift.Mirror.of_steps_val (lRes.1, [], lRes.2) hstA).conseq (m₂ := 24) hkA ?_
        rintro t' res c2 ⟨ht', rfl, rfl⟩ _
        subst t'
        have hhigh_all : HighMemEqOutside [(0x1000, 0x1180), (0x1200, 0x1220), (0x2800, 0x2970), (0x2a00, 0x2a10), (sp.toNat - 8, sp.toNat)] s t :=
          hhighL.trans (hhighA.mono (by simp))
        have hmemFrame : HbtMemFrame sp targetLeaf sigBase (sigBase + htL layer + height) s t := by
          refine ⟨fun a hal hge hle hout => hhigh_all a hal hge hle (fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl
              · exact hout (0x1000, 0x1180) (by simp [htBuildTreeMem])
              · exact hout (0x1200, 0x1220) (by simp [htBuildTreeMem])
              · exact hout (0x2800, 0x2970) (by simp [htBuildTreeMem])
              · exact hout (0x2a00, 0x2a10) (by simp [htBuildTreeMem])
              · have := hout (sp.toNat - 48, sp.toNat) (by simp [htBuildTreeMem]); omega),
            fun hn a ha => (hnoneA hn a ha).trans (hnoneL hn a ha),
            SigPreservedOutside.trans ⟨hsigL.1, hsigL.2.1, fun idx hidx hout => hsigL.2.2 idx hidx (by omega)⟩ hsigA⟩
        have hts_all : TStackPreservedFrom 0 s t := by
          have htsL : TStackPreservedFrom 0 s s1 := fun j _ hj =>
            have hgo : ∀ off : Nat, off % 8 = 0 → off < 24 →
                s1.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)) = s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)) := fun off hal hoff => by
              have ha : (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)).toNat = 0x1600 + 32 * j + off := by
                simp only [ADDR_TSTACK, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
              exact hhighL _ (by omega) (by omega) (by unfold MEMORY_BYTES; omega) (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)
            ⟨by simpa using hgo 0 (by omega) (by omega), hgo 8 (by omega) (by omega), hgo 16 (by omega) (by omega)⟩
          exact htsL.trans htsA
        have hstk : StackSavedPreserved sp s t :=
          StackSavedPreserved.of_highMem hhigh_all hsp_al hsp_lo hsp_hi (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)
        refine ⟨htpc, by rw [hregsA .x22 (by decide), hs1_22]; congr 1; simp,
          by rw [hregsA .x24 (by decide), hs1_24], by rw [hregsA .x25 (by decide), hs1_25],
          by rw [hregsA .x14 (by decide), hs1_14], by rw [hregsA .x15 (by decide), hs1_15],
          by rw [hregsA .x16 (by decide), hs1_16],
          hregsL.trans hregsA (by decide) (by decide), hmemFrame, hstk, hts_all, ?_, ?_, ?_, kA, hkA, rfl⟩
        · intro tl htl heq; simp only [pow_zero, Nat.div_one] at heq; subst heq
          have hne_xor : tl ≠ tl ^^^ 1 := (nat_xor_one_ne tl).symm
          refine ⟨rfl, by rw [hlen2, if_pos htl], fun ci hci => ?_, fun _ h0 => by omega, fun idx hidx hout => ?_⟩
          · obtain ⟨hsb, _, _⟩ := hsave tl htl
            exact (hslotA (sigBase + ci) (by omega) (fun tl' htl' _ hm => by
              rw [htl] at htl'; injection htl' with h'; subst h'; simp only [pow_zero, Nat.div_one] at hm; exact absurd hm hne_xor)).sigNodeAt (hsvL htl ci hci)
          · exact (hslotL idx hidx (fun _ => by omega)).trans
              (hslotA idx hidx (fun tl' htl' _ hm => by
                rw [htl] at htl'; injection htl' with h'; subst h'; simp only [pow_zero, Nat.div_one] at hm; exact absurd hm hne_xor))
        · intro tl htl _ hmatch; simp only [pow_zero, Nat.div_one] at hmatch
          have hne_lf : targetLeaf ≠ some baseIdx := by
            rw [htl]; intro h; injection h with h'; subst h'; exact nat_xor_one_ne tl hmatch.symm
          refine ⟨hauthA tl htl hh1 (by simpa using nat_xor_one_symm hmatch), fun idx hidx hne => ?_⟩
          exact (hslotL idx hidx (fun h => absurd h hne_lf)).trans
            (hslotA idx hidx (fun _ _ _ _ => hne))
        · intro tl htl hne1 hne2 idx hidx
          simp only [pow_zero, Nat.div_one] at hne1 hne2
          have hne_lf : targetLeaf ≠ some baseIdx := by
            rw [htl]; intro h; injection h with h'; subst h'; exact hne1 rfl
          exact (hslotL idx hidx (fun h => absurd h hne_lf)).trans
            (hslotA idx hidx (fun tl' htl' hlt' hm => by
              rw [htl] at htl'; injection htl' with h'; subst h'; simp only [pow_zero, Nat.div_one] at hm
              exact absurd ⟨hlt', nat_xor_one_symm hm⟩ hne2)))).conseq (m₂ := subtreeMaxSteps 0) (by unfold subtreeMaxSteps; omega) ?_
    rintro t res c ⟨s1, lRes, c1, c2, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hstL, hcyL⟩, _,
      ⟨htpc, h22, h24, h25, h14, h15, h16, hr, hmf, hstk, hts, hc1, hc2, hc3, kA, hkA, rfl⟩, _, rfl⟩ _
    exact ⟨htpc, h22, h24, h25, h14, h15, h16, hr, hmf, hstk, hts, hc1, hc2, hc3,
      by simp only [ExecCost.add, subtreeMaxSteps]; omega,
      by simp only [ExecCost.add, subtreeMaxCycles]; omega⟩
  | succ k ih =>
    intro baseIdx s hk_le hbound hpc hsp hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs10 hs11 hsk0 hsk1 hsave
    have hk_lt : k < height := by omega
    have h2pow_le : 2 ^ height ≤ 1024 := Nat.pow_le_pow_right (by decide) hh2
    have hbi_boundL : (2 * baseIdx + 1) * 2 ^ k ≤ 2 ^ height := by
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      have hlt : (2 * baseIdx + 1) * 2 ^ k < (baseIdx + 1) * 2 ^ (k + 1) := by
        rw [pow_succ']; nlinarith
      omega
    have hbi_boundR : (2 * baseIdx + 1 + 1) * 2 ^ k ≤ 2 ^ height := by
      have heq : (2 * baseIdx + 1 + 1) * 2 ^ k = (baseIdx + 1) * 2 ^ (k + 1) := by
        rw [pow_succ']; ring
      rw [heq]; exact hbound
    have hbi2_lt : 2 * baseIdx + 1 < 4096 := by
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      have h2 : (2 * baseIdx + 1) * 1 ≤ (2 * baseIdx + 1) * 2 ^ k := Nat.mul_le_mul_left _ h1
      omega
    have hdiv_step : ∀ tl : Nat, tl / 2 ^ (k + 1) = (tl / 2 ^ k) / 2 := fun tl => by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
    -- 1. Left subtree `(k, 2 * baseIdx)`
    have hleft := ih (2 * baseIdx) s (by omega) hbi_boundL hpc hsp hs1 hs2 hs3 hs4 hs5
      (by rw [hs6, show 2 * baseIdx * 2 ^ k = baseIdx * 2 ^ (k + 1) by rw [pow_succ']; ring])
      hs7 hs10 hs11 hsk0 hsk1
      (fun tl htl => by
        obtain ⟨hsb, hhzIn, _, vf, hvf, hdigs⟩ := hsave tl htl
        refine ⟨hsb, fun hL => ?_, fun _ hR => ?_, vf, hvf, hdigs⟩
        · have hP : tl / 2 ^ (k + 1) = baseIdx := by rw [hdiv_step, hL]; omega
          intro idx h1 h2 h3; exact hhzIn hP idx h1 (by omega) h3
        · have hL' : tl / 2 ^ k = 2 * baseIdx + 1 := by rwa [two_mul_xor_one] at hR
          have hP : tl / 2 ^ (k + 1) = baseIdx := by rw [hdiv_step, hL']; omega
          exact hhzIn hP (sigBase + htL layer + k) (by omega) (by omega) (by omega))
    unfold treehashM
    refine (WidthLift.Run.bind (m₂ := 13 + subtreeMaxSteps k + (45 + 24))
      (P₂ := fun _ _ _ t (res : Node × List Node × List Node) c234 =>
        t.pc = base + BitVec.ofNat 64 (4 * 141) ∧
        t.getReg .x22 = BitVec.ofNat 64 ((baseIdx + 1) * 2 ^ (k + 1) - 1) ∧
        t.getReg .x24 = BitVec.ofNat 64 (k + 1) ∧
        t.getReg .x25 = BitVec.ofNat 64 baseIdx ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        RegsPreserved hbtBodyClob s t ∧
        HbtMemFrame sp targetLeaf sigBase (sigBase + htL layer + height) s t ∧
        StackSavedPreserved sp s t ∧
        TStackPreservedFrom (k + 1) s t ∧
        (∀ tl, targetLeaf = some tl → tl / 2 ^ (k + 1) = baseIdx →
          res.2.1.length = k + 1 ∧ res.2.2.length = htL layer ∧
          (∀ ci < htL layer, SigNodeAt t (sigBase + ci) (res.2.2.getD ci 0)) ∧
          (∀ h < k + 1, SigNodeAt t (sigBase + htL layer + h) (res.2.1.getD h 0)) ∧
          (∀ idx < TOTAL_NODES, (idx < sigBase ∨ sigBase + htL layer + (k + 1) ≤ idx) → SigSlotEq s t idx)) ∧
        (∀ tl, targetLeaf = some tl → k + 1 < height → tl / 2 ^ (k + 1) = baseIdx ^^^ 1 →
          SigNodeAt t (sigBase + htL layer + (k + 1)) res.1 ∧
          (∀ idx < TOTAL_NODES, idx ≠ sigBase + htL layer + (k + 1) → SigSlotEq s t idx)) ∧
        (∀ tl, targetLeaf = some tl → tl / 2 ^ (k + 1) ≠ baseIdx → ¬ (k + 1 < height ∧ tl / 2 ^ (k + 1) = baseIdx ^^^ 1) →
          ∀ idx < TOTAL_NODES, SigSlotEq s t idx) ∧
        c234.steps ≤ 13 + subtreeMaxSteps k + 45 + 24 ∧
        c234.cycles ≤ 13 + subtreeMaxCycles k + 174 + 24)
      hleft (fun s1 lRes c1
      ⟨hs1_pc, hs1_22, hs1_24, hs1_25, hs1_14, hs1_15, hs1_16, hregsL, hmfL, hstkL, htsL, hc1L, hc2L, hc3L, hstL, hcyL⟩ _ => by
      -- 2. Push left root onto `TSTACK[k]` and advance `s6` to `(2*baseIdx + 1) * 2^k`
      have hleafL_next : ((2 * baseIdx + 1) * 2 ^ k - 1) + 1 = (2 * baseIdx + 1) * 2 ^ k := by
        have h2 : 0 < (2 * baseIdx + 1) * 2 ^ k := Nat.mul_pos (by omega) (Nat.two_pow_pos k)
        omega
      have hleafL_lt : ((2 * baseIdx + 1) * 2 ^ k - 1) + 1 < 2 ^ height := by
        rw [hleafL_next]
        have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
        have hlt : (2 * baseIdx + 1) * 2 ^ k < (baseIdx + 1) * 2 ^ (k + 1) := by
          rw [pow_succ']; nlinarith
        omega
      obtain ⟨s2, hstPush, hs2_pc, hs2_22, hs2_t0, hs2_t8, hs2_t16, hregsPush, hmemPush⟩ :=
        hbtPushNext_spec lay height k baseIdx ((2 * baseIdx + 1) * 2 ^ k - 1) lRes.1
          hh1 hh2 hk_lt (by omega) hleafL_lt s1 hs1_pc
          (by rw [hregsL .x19 (by decide), hs3]) hs1_22 (by rw [hregsL .x23 (by decide), hs7])
          hs1_24 hs1_25 hs1_14 hs1_15 hs1_16
      have hmfPush : HbtMemFrame sp targetLeaf sigBase (sigBase + htL layer + height) s1 s2 :=
        HbtMemFrame.of_memEqOutside_single hmemPush ⟨(0x1600, 0x1740), by simp [htBuildTreeMem], by omega, by omega⟩ (by omega)
      have hmf_0_2 : HbtMemFrame sp targetLeaf sigBase (sigBase + htL layer + height) s s2 := hmfL.trans hmfPush
      have hstk_0_2 : StackSavedPreserved sp s s2 :=
        hstkL.trans (StackSavedPreserved.of_highMem (HighMemEqOutside.of_memEqOutside hmemPush) hsp_al hsp_lo hsp_hi
          (fun r hr => by simp at hr; rw [hr]; left; omega))
      have hts_1_2 : TStackPreservedFrom (k + 1) s1 s2 := fun j hkj hj => by
        have hgo : ∀ off : Nat, off < 24 →
            s2.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)) = s1.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)) := fun off hoff =>
          hmemPush _ (fun r hr => by
            simp at hr; rw [hr]; right
            simp only [ADDR_TSTACK, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        exact ⟨by simpa using hgo 0 (by omega), hgo 8 (by omega), hgo 16 (by omega)⟩
      have hslotPush : ∀ idx < TOTAL_NODES, SigSlotEq s1 s2 idx := fun idx hidx =>
        SigSlotEq.of_memEqOutside hmemPush (fun r hr => by simp at hr; rw [hr]; omega) hidx
      have hregs_0_2 : RegsPreserved hbtBodyClob s s2 := hregsL.trans hregsPush (by decide) (by decide)
      -- 3. Right subtree `(k, 2 * baseIdx + 1)`
      have hright := ih (2 * baseIdx + 1) s2 (by omega) hbi_boundR hs2_pc
        (by rw [hregs_0_2 .x2 (by decide), hsp]) (by rw [hregs_0_2 .x9 (by decide), hs1])
        (by rw [hregs_0_2 .x18 (by decide), hs2]) (by rw [hregs_0_2 .x19 (by decide), hs3])
        (by rw [hregs_0_2 .x20 (by decide), hs4]) (by rw [hregs_0_2 .x21 (by decide), hs5])
        (by rw [hs2_22, hleafL_next]) (by rw [hregs_0_2 .x23 (by decide), hs7])
        (by rw [hregs_0_2 .x26 (by decide), hs10]) (by rw [hregs_0_2 .x27 (by decide), hs11])
        (by rw [hmf_0_2.getMem_skSeed.1, hsk0]) (by rw [hmf_0_2.getMem_skSeed.2, hsk1])
        (fun tl htl => by
          obtain ⟨hsb, hhzIn, _, vf, hvf, hdigs⟩ := hsave tl htl
          refine ⟨hsb, fun hR => ?_, fun _ hL => ?_, vf, hvf, fun ci hci =>
            ⟨(hdigs ci hci).1, by rw [hmf_0_2.getByte_digits hsp_lo (lt_of_lt_of_le hci (htL_le_23 layer))]; exact (hdigs ci hci).2⟩⟩
          · -- `tl` is in RIGHT child (`tl / 2^k = 2*baseIdx + 1`): left child ONLY touched `sigBase + L + k`!
            have hP : tl / 2 ^ (k + 1) = baseIdx := by rw [hdiv_step, hR]; omega
            have hL_sib : tl / 2 ^ k = (2 * baseIdx) ^^^ 1 := by rw [two_mul_xor_one]; exact hR
            obtain ⟨_, hslotL'⟩ := hc2L tl htl hk_lt hL_sib
            intro idx h1 h2 h3
            exact ((hslotL' idx h3 (by omega)).trans (hslotPush idx h3)).hi_zero (hhzIn hP idx h1 (by omega) h3)
          · -- `tl` is in LEFT child (`tl / 2^k = 2*baseIdx`): left child did NOT touch `sigBase + L + k`!
            rw [two_mul_add_one_xor_one] at hL
            have hP : tl / 2 ^ (k + 1) = baseIdx := by rw [hdiv_step, hL]; omega
            obtain ⟨_, _, _, _, hslotL'⟩ := hc1L tl htl hL
            exact ((hslotL' (sigBase + htL layer + k) (by omega) (by omega)).trans
              (hslotPush (sigBase + htL layer + k) (by omega))).hi_zero
              (hhzIn hP (sigBase + htL layer + k) (by omega) (by omega) (by omega)))
      have hstepR := WidthLift.Mirror.steps_then hstPush hright
      refine (WidthLift.Run.bind (m₂ := 45 + 24)
        (P₂ := fun _ _ _ t (res : Node × List Node × List Node) c34 =>
          t.pc = base + BitVec.ofNat 64 (4 * 141) ∧
          t.getReg .x22 = BitVec.ofNat 64 ((baseIdx + 1) * 2 ^ (k + 1) - 1) ∧
          t.getReg .x24 = BitVec.ofNat 64 (k + 1) ∧
          t.getReg .x25 = BitVec.ofNat 64 baseIdx ∧
          t.getReg .x14 = nodeLo0 res.1 ∧
          t.getReg .x15 = nodeLo1 res.1 ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
          RegsPreserved hbtBodyClob s t ∧
          HbtMemFrame sp targetLeaf sigBase (sigBase + htL layer + height) s t ∧
          StackSavedPreserved sp s t ∧
          TStackPreservedFrom (k + 1) s t ∧
          (∀ tl, targetLeaf = some tl → tl / 2 ^ (k + 1) = baseIdx →
            res.2.1.length = k + 1 ∧ res.2.2.length = htL layer ∧
            (∀ ci < htL layer, SigNodeAt t (sigBase + ci) (res.2.2.getD ci 0)) ∧
            (∀ h < k + 1, SigNodeAt t (sigBase + htL layer + h) (res.2.1.getD h 0)) ∧
            (∀ idx < TOTAL_NODES, (idx < sigBase ∨ sigBase + htL layer + (k + 1) ≤ idx) → SigSlotEq s t idx)) ∧
          (∀ tl, targetLeaf = some tl → k + 1 < height → tl / 2 ^ (k + 1) = baseIdx ^^^ 1 →
            SigNodeAt t (sigBase + htL layer + (k + 1)) res.1 ∧
            (∀ idx < TOTAL_NODES, idx ≠ sigBase + htL layer + (k + 1) → SigSlotEq s t idx)) ∧
          (∀ tl, targetLeaf = some tl → tl / 2 ^ (k + 1) ≠ baseIdx → ¬ (k + 1 < height ∧ tl / 2 ^ (k + 1) = baseIdx ^^^ 1) →
            ∀ idx < TOTAL_NODES, SigSlotEq s t idx) ∧
          c34.steps ≤ 45 + 24 ∧ c34.cycles ≤ 174 + 24)
        hstepR
        (fun s3 rRes c2 ⟨c2', ⟨hs3_pc, hs3_22, hs3_24, hs3_25, hs3_14, hs3_15, hs3_16, hregsR, hmfR, hstkR, htsR, hc1R, hc2R, hc3R, hstR, hcyR⟩, _, hc2_eq⟩ _ => by
          -- 4. Merge `lRes.1` (from `TSTACK[k]`, preserved by `htsR`!) and `rRes.1` via `wireH`
          have hts_k := htsR k le_rfl (by omega)
          have hregs_0_3 : RegsPreserved hbtBodyClob s s3 := hregs_0_2.trans hregsR (by decide) (by decide)
          have hmf_0_3 : HbtMemFrame sp targetLeaf sigBase (sigBase + htL layer + height) s s3 := hmf_0_2.trans hmfR
          have hmerge := merge lay layer tree height k baseIdx lRes.1 rRes.1 hl hh1 hh2 hk_lt hbi2_lt
            s3 hs3_pc (by rw [hregs_0_3 .x9 (by decide), hs1]) (by rw [hregs_0_3 .x18 (by decide), hs2])
            (by rw [hregs_0_3 .x19 (by decide), hs3]) hs3_24 hs3_25 hs3_14 hs3_15 hs3_16
            (hts_k.1.trans hs2_t0) (hts_k.2.1.trans hs2_t8) (hts_k.2.2.trans hs2_t16)
          refine (WidthLift.Run.bind (m₂ := 24)
            (P₂ := fun _ _ _ t (res : Node × List Node × List Node) c4 =>
              t.pc = base + BitVec.ofNat 64 (4 * 141) ∧
              t.getReg .x22 = BitVec.ofNat 64 ((baseIdx + 1) * 2 ^ (k + 1) - 1) ∧
              t.getReg .x24 = BitVec.ofNat 64 (k + 1) ∧
              t.getReg .x25 = BitVec.ofNat 64 baseIdx ∧
              t.getReg .x14 = nodeLo0 res.1 ∧
              t.getReg .x15 = nodeLo1 res.1 ∧
              t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
              RegsPreserved hbtBodyClob s t ∧
              HbtMemFrame sp targetLeaf sigBase (sigBase + htL layer + height) s t ∧
              StackSavedPreserved sp s t ∧
              TStackPreservedFrom (k + 1) s t ∧
              (∀ tl, targetLeaf = some tl → tl / 2 ^ (k + 1) = baseIdx →
                res.2.1.length = k + 1 ∧ res.2.2.length = htL layer ∧
                (∀ ci < htL layer, SigNodeAt t (sigBase + ci) (res.2.2.getD ci 0)) ∧
                (∀ h < k + 1, SigNodeAt t (sigBase + htL layer + h) (res.2.1.getD h 0)) ∧
                (∀ idx < TOTAL_NODES, (idx < sigBase ∨ sigBase + htL layer + (k + 1) ≤ idx) → SigSlotEq s t idx)) ∧
              (∀ tl, targetLeaf = some tl → k + 1 < height → tl / 2 ^ (k + 1) = baseIdx ^^^ 1 →
                SigNodeAt t (sigBase + htL layer + (k + 1)) res.1 ∧
                (∀ idx < TOTAL_NODES, idx ≠ sigBase + htL layer + (k + 1) → SigSlotEq s t idx)) ∧
              (∀ tl, targetLeaf = some tl → tl / 2 ^ (k + 1) ≠ baseIdx → ¬ (k + 1 < height ∧ tl / 2 ^ (k + 1) = baseIdx ^^^ 1) →
                ∀ idx < TOTAL_NODES, SigSlotEq s t idx) ∧
              ∃ kA, kA ≤ 24 ∧ c4 = ⟨kA, kA, 0, 0⟩)
            hmerge (fun s4 mAns c3 ⟨hs4_pc, hs4_14, hs4_15, hs4_16, hs4_24, hs4_25, hregsM, hmemM, hc3⟩ _ => by
            -- 5. Auth-check at height `k + 1`, node `baseIdx`
            have hmfM : HbtMemFrame sp targetLeaf sigBase (sigBase + htL layer + height) s3 s4 :=
              HbtMemFrame.of_memEqOutside hmemM (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl
                · exact ⟨(0x1000, 0x1180), by simp [htBuildTreeMem], le_rfl, by omega⟩
                · exact ⟨(0x1200, 0x1220), by simp [htBuildTreeMem], le_rfl, le_rfl⟩)
                (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> decide)
            have hslotM : ∀ idx < TOTAL_NODES, SigSlotEq s3 s4 idx := fun idx hidx =>
              SigSlotEq.of_memEqOutside hmemM (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> decide) hidx
            have hregs_0_4 : RegsPreserved hbtBodyClob s s4 := hregs_0_3.trans hregsM (by decide) (by decide)
            have hnot_in_children : ∀ tl, tl / 2 ^ (k + 1) ≠ baseIdx →
                tl / 2 ^ k ≠ 2 * baseIdx ∧ tl / 2 ^ k ≠ 2 * baseIdx + 1 := fun tl hne =>
              ⟨fun h => hne (by rw [hdiv_step, h]; omega), fun h => hne (by rw [hdiv_step, h]; omega)⟩
            obtain ⟨kA, t, hstA, hkA, htpc, hregsA, hhighA, htsA, hnoneA, hsigA, hslotA, hauthA⟩ :=
              hbtAuthCheck_spec lay layer height (k + 1) baseIdx sigBase targetLeaf (ansNode mAns)
                hh1 hh2 hk_le (by omega) htl_lt s4 hs4_pc
                (by rw [hregs_0_4 .x19 (by decide), hs3]) (by rw [hregs_0_4 .x20 (by decide), hs4])
                (by rw [hregs_0_4 .x21 (by decide), hs5]) hs4_24 hs4_25 (by rw [hregs_0_4 .x26 (by decide), hs10])
                hs4_14 hs4_15 hs4_16
                (fun tl htl hk1_lt hmatch => by
                  obtain ⟨hsb, _, hhzSib, _⟩ := hsave tl htl
                  have hne_p : tl / 2 ^ (k + 1) ≠ baseIdx := by rw [nat_xor_one_symm hmatch]; exact nat_xor_one_ne baseIdx
                  obtain ⟨hneL, hneR⟩ := hnot_in_children tl hne_p
                  have hneL_xor : ¬ (k < height ∧ tl / 2 ^ k = (2 * baseIdx) ^^^ 1) := by
                    rw [two_mul_xor_one]; intro h; exact hneR h.2
                  have hneR_xor : ¬ (k < height ∧ tl / 2 ^ k = (2 * baseIdx + 1) ^^^ 1) := by
                    rw [two_mul_add_one_xor_one]; intro h; exact hneL h.2
                  have hidx : sigBase + htL layer + (k + 1) < TOTAL_NODES := by omega
                  have hslot_0_4 : SigSlotEq s s4 (sigBase + htL layer + (k + 1)) :=
                    ((hc3L tl htl hneL hneL_xor _ hidx).trans (hslotPush _ hidx)).trans
                      ((hc3R tl htl hneR hneR_xor _ hidx).trans (hslotM _ hidx))
                  exact ⟨hidx, hslot_0_4.hi_zero (hhzSib hk1_lt (nat_xor_one_symm hmatch))⟩)
            -- Target pure value matching `treehashM`
            set root := ansNode mAns
            set retVal := treehashMRet targetLeaf k baseIdx root lRes rRes
            change WidthLift.Run (WidthLift.physical image) s4 (match targetLeaf with
              | none => pure (root, [], [])
              | some tl =>
                  if tl / 2 ^ k = 2 * baseIdx then pure (root, lRes.2.1 ++ [rRes.1], lRes.2.2)
                  else if tl / 2 ^ k = 2 * baseIdx + 1 then pure (root, rRes.2.1 ++ [lRes.1], rRes.2.2)
                  else pure (root, [], [])) 24 _
            apply (fun {p q : OracleComp HashSpec (Node × List Node × List Node)} {P : _ → _ → _ → Prop}
                (e : p = q) (h : WidthLift.Run (WidthLift.physical image) s4 q 24 P) =>
                (e ▸ h : WidthLift.Run (WidthLift.physical image) s4 p 24 P))
              (q := pure retVal)
            · exact treehashM_ret_eq targetLeaf k baseIdx root lRes rRes
            refine (WidthLift.Mirror.of_steps_val retVal hstA).conseq (m₂ := 24) hkA ?_
            rintro t' res c4 ⟨ht', rfl, rfl⟩ _
            subst t'
            have hmfA : HbtMemFrame sp targetLeaf sigBase (sigBase + htL layer + height) s4 t :=
              ⟨fun a hal hge hle _ => hhighA a hal hge hle (by simp), hnoneA, hsigA⟩
            have hstkM : StackSavedPreserved sp s3 s4 :=
              StackSavedPreserved.of_highMem (HighMemEqOutside.of_memEqOutside hmemM) hsp_al hsp_lo hsp_hi
                (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (left; omega))
            have hstkA : StackSavedPreserved sp s4 t :=
              StackSavedPreserved.of_highMem hhighA hsp_al hsp_lo hsp_hi (by simp)
            have htsM : TStackPreservedFrom (k + 1) s3 s4 :=
              TStackPreservedFrom.of_memEqOutside hmemM (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> decide)
            have hts_all : TStackPreservedFrom (k + 1) s t :=
              (((htsL.mono (by omega)).trans hts_1_2).trans (htsR.mono (by omega))).trans (htsM.trans (htsA.mono (Nat.zero_le _)))
            have hret1 : retVal.1 = root := by
              cases targetLeaf with | none => rfl | some tl => dsimp only [retVal, treehashMRet]; split_ifs <;> rfl
            refine ⟨htpc,
              by rw [hregsA .x22 (by decide), hregsM .x22 (by decide), hs3_22]
                 congr 1; rw [pow_succ']; ring_nf,
              by rw [hregsA .x24 (by decide), hs4_24], by rw [hregsA .x25 (by decide), hs4_25],
              by rw [hregsA .x14 (by decide), hs4_14, hret1],
              by rw [hregsA .x15 (by decide), hs4_15, hret1],
              by rw [hregsA .x16 (by decide), hs4_16, hret1],
              hregs_0_4.trans hregsA (by decide) (by decide),
              (hmf_0_3.trans hmfM).trans hmfA,
              ((hstk_0_2.trans hstkR).trans hstkM).trans hstkA,
              hts_all, ?_, ?_, ?_, kA, hkA, rfl⟩
            · -- Case 1: `tl / 2^(k+1) = baseIdx`
              intro tl htl hP
              have hne_xor : baseIdx ≠ (tl / 2 ^ (k + 1)) ^^^ 1 := by rw [hP]; exact (nat_xor_one_ne baseIdx).symm
              have hslotA_all : ∀ idx < TOTAL_NODES, SigSlotEq s4 t idx := fun idx hidx =>
                hslotA idx hidx (fun tl' htl' _ hm => by rw [htl] at htl'; injection htl' with h'; subst h'; exact absurd hm hne_xor)
              have hsplit : tl / 2 ^ k = 2 * baseIdx ∨ tl / 2 ^ k = 2 * baseIdx + 1 := by
                rw [hdiv_step] at hP; omega
              obtain ⟨hsb, _, _⟩ := hsave tl htl
              rcases hsplit with hL | hR
              · -- `tl` in LEFT child, RIGHT child wrote auth `k`!
                have hret_eq : retVal = (root, lRes.2.1 ++ [rRes.1], lRes.2.2) := by
                  simp [retVal, treehashMRet, htl, hL]
                rw [hret_eq]
                obtain ⟨hlAuth, hlSv, hlCh, hlAu, hslotL'⟩ := hc1L tl htl hL
                obtain ⟨hrAu, hslotR'⟩ := hc2R tl htl hk_lt (by rw [two_mul_add_one_xor_one]; exact hL)
                refine ⟨by simp [hlAuth], hlSv, fun ci hci => ?_, fun h hh => ?_, fun idx hidx hout => ?_⟩
                · exact ((hslotPush _ (by omega)).trans ((hslotR' _ (by omega) (by omega)).trans
                    ((hslotM _ (by omega)).trans (hslotA_all _ (by omega))))).sigNodeAt (hlCh ci hci)
                · rw [getD_append_sing, hlAuth]
                  by_cases hhk : h < k
                  · simp only [hhk, ↓reduceIte]
                    exact ((hslotPush _ (by omega)).trans ((hslotR' _ (by omega) (by omega)).trans
                      ((hslotM _ (by omega)).trans (hslotA_all _ (by omega))))).sigNodeAt (hlAu h hhk)
                  · have heqk : h = k := by omega
                    subst heqk; simp only [lt_irrefl, ↓reduceIte]
                    exact ((hslotM _ (by omega)).trans (hslotA_all _ (by omega))).sigNodeAt hrAu
                · exact ((hslotL' idx hidx (by omega)).trans (hslotPush idx hidx)).trans
                    ((hslotR' idx hidx (by omega)).trans ((hslotM idx hidx).trans (hslotA_all idx hidx)))
              · -- `tl` in RIGHT child, LEFT child wrote auth `k`!
                have hneLR : tl / 2 ^ k ≠ 2 * baseIdx := by omega
                have hret_eq : retVal = (root, rRes.2.1 ++ [lRes.1], rRes.2.2) := by
                  simp [retVal, treehashMRet, htl, hneLR, hR]
                rw [hret_eq]
                obtain ⟨hlAu, hslotL'⟩ := hc2L tl htl hk_lt (by rw [two_mul_xor_one]; exact hR)
                obtain ⟨hrAuth, hrSv, hrCh, hrAu, hslotR'⟩ := hc1R tl htl hR
                refine ⟨by simp [hrAuth], hrSv, fun ci hci => ?_, fun h hh => ?_, fun idx hidx hout => ?_⟩
                · exact ((hslotM _ (by omega)).trans (hslotA_all _ (by omega))).sigNodeAt (hrCh ci hci)
                · rw [getD_append_sing, hrAuth]
                  by_cases hhk : h < k
                  · simp only [hhk, ↓reduceIte]
                    exact ((hslotM _ (by omega)).trans (hslotA_all _ (by omega))).sigNodeAt (hrAu h hhk)
                  · have heqk : h = k := by omega
                    subst heqk; simp only [lt_irrefl, ↓reduceIte]
                    exact ((hslotPush _ (by omega)).trans ((hslotR' _ (by omega) (by omega)).trans
                      ((hslotM _ (by omega)).trans (hslotA_all _ (by omega))))).sigNodeAt hlAu
                · exact ((hslotL' idx hidx (by omega)).trans (hslotPush idx hidx)).trans
                    ((hslotR' idx hidx (by omega)).trans ((hslotM idx hidx).trans (hslotA_all idx hidx)))
            · -- Case 2: `k + 1 < height ∧ tl / 2^(k+1) = baseIdx ^^^ 1`
              intro tl htl hk1_lt hSib
              have hne_p : tl / 2 ^ (k + 1) ≠ baseIdx := by rw [hSib]; exact nat_xor_one_ne baseIdx
              obtain ⟨hneL, hneR⟩ := hnot_in_children tl hne_p
              have hneL_xor : ¬ (k < height ∧ tl / 2 ^ k = (2 * baseIdx) ^^^ 1) := by
                rw [two_mul_xor_one]; intro h; exact hneR h.2
              have hneR_xor : ¬ (k < height ∧ tl / 2 ^ k = (2 * baseIdx + 1) ^^^ 1) := by
                rw [two_mul_add_one_xor_one]; intro h; exact hneL h.2
              refine ⟨by rw [hret1]; exact hauthA tl htl hk1_lt (nat_xor_one_symm hSib), fun idx hidx hne => ?_⟩
              exact ((hc3L tl htl hneL hneL_xor idx hidx).trans (hslotPush idx hidx)).trans
                ((hc3R tl htl hneR hneR_xor idx hidx).trans
                  ((hslotM idx hidx).trans (hslotA idx hidx (fun _ _ _ _ => hne))))
            · -- Case 3: Neither in subtree nor sibling
              intro tl htl hne_p hne_sib idx hidx
              obtain ⟨hneL, hneR⟩ := hnot_in_children tl hne_p
              have hneL_xor : ¬ (k < height ∧ tl / 2 ^ k = (2 * baseIdx) ^^^ 1) := by
                rw [two_mul_xor_one]; intro h; exact hneR h.2
              have hneR_xor : ¬ (k < height ∧ tl / 2 ^ k = (2 * baseIdx + 1) ^^^ 1) := by
                rw [two_mul_add_one_xor_one]; intro h; exact hneL h.2
              exact ((hc3L tl htl hneL hneL_xor idx hidx).trans (hslotPush idx hidx)).trans
                ((hc3R tl htl hneR hneR_xor idx hidx).trans
                  ((hslotM idx hidx).trans (hslotA idx hidx (fun tl' htl' hk1_lt hm => by
                    rw [htl] at htl'; injection htl' with h'; subst h'; exact absurd ⟨hk1_lt, nat_xor_one_symm hm⟩ hne_sib)))))).conseq (m₂ := 45 + 24) le_rfl ?_
          rintro t res c34 ⟨s4, mAns, c3, c4, ⟨_, _, _, _, _, _, _, _, hc3⟩, _,
            ⟨htpc, h22, h24, h25, h14, h15, h16, hr, hmf, hstk, hts, hc1, hc2, hc3', kA, hkA, rfl⟩, _, rfl⟩ _
          exact ⟨htpc, h22, h24, h25, h14, h15, h16, hr, hmf, hstk, hts, hc1, hc2, hc3',
            by rw [hc3]; simp only [ExecCost.add]; omega,
            by rw [hc3]; simp only [ExecCost.add]; omega⟩)).conseq (m₂ := 13 + subtreeMaxSteps k + (45 + 24)) le_rfl ?_
      rintro t res c234 ⟨s3, rRes, c2, c34, ⟨c2', ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hstR, hcyR⟩, _, rfl⟩, _,
        ⟨htpc, h22, h24, h25, h14, h15, h16, hr, hmf, hstk, hts, hc1, hc2, hc3', hst34, hcy34⟩, _, rfl⟩ _
      exact ⟨htpc, h22, h24, h25, h14, h15, h16, hr, hmf, hstk, hts, hc1, hc2, hc3',
        by simp only [ExecCost.add]; omega,
        by simp only [ExecCost.add]; omega⟩)).conseq
      (m₂ := subtreeMaxSteps (k + 1)) (by dsimp only [subtreeMaxSteps]; omega) ?_
    rintro t res c ⟨s1, lRes, c1, c234, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hstL, hcyL⟩, _,
      ⟨htpc, h22, h24, h25, h14, h15, h16, hr, hmf, hstk, hts, hc1, hc2, hc3', hst234, hcy234⟩, _, rfl⟩ _
    exact ⟨htpc, h22, h24, h25, h14, h15, h16, hr, hmf, hstk, hts, hc1, hc2, hc3',
      by simp only [ExecCost.add, subtreeMaxSteps]; omega,
      by simp only [ExecCost.add, subtreeMaxCycles]; omega⟩

/-! ============================================================================
    SECTION 5: Top-Level `tree` (`rel 0..202` ↔ `Scheme.treehashM`)
    ============================================================================ -/

#print axioms subtree
end ShrincsGolfCandidate.Bgs4.Machine.WidthBuild
