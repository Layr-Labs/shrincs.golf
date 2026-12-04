import ShrincsGolfCandidate.Bgs4.Machine.WidthLiftChain
import ShrincsGolfCandidate.Bgs4.Machine.WidthBuildFields
import ShrincsGolfCandidate.Bgs4.Machine.WidthBuildPrf
import ShrincsGolfCandidate.Bgs4.Machine.WidthBuildChainBody
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthBuild
open ShrincsGolf Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Wire Scheme Rv Base Images BuildTree
set_option linter.unusedSimpArgs false
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000
open private bv_ofNat_toNat_small nodeHi_seedNode hbtOddSeedStep_spec hbtChainDone_spec from ShrincsGolfCandidate.Bgs4.Machine.BuildTree

theorem pairLoop {image : Image} [WidthLift.Mirror image] {base rcBase wsnBase : Word} [WidthLift.Gate image (base+148#64)] [WidthLift.Gate image (base+496#64)] [WidthLift.Gate image (base+740#64)] [WidthLift.Gate image (rcBase+92#64)]
    (lay : HtBuildTreeLayout image base rcBase wsnBase)
    (skSeed : BitVec 128) (layer tree leaf L maxStep sigBase : Nat)
    (targetLeaf : Option Nat) (saveV : Option (Nat → Nat)) (sp : Word)
    (hl : layer < 16) (hlf : leaf < 4096) (hL1 : 1 ≤ L) (hL2 : L ≤ 23) (hms : maxStep ≤ 79)
    (htl_lt : ∀ x, targetLeaf = some x → x < 4096)
    (hsp_al : sp.toNat % 8 = 0) (hsp_lo : 0x2e00 ≤ sp.toNat - 48) (hsp_hi : sp.toNat ≤ MEMORY_BYTES) :
    ∀ (rem pair : Nat) (ends saved : List Node) (s : MachineState),
      pair + rem = (L + 1) / 2 →
      ends.length = (if rem = 0 then L else 2 * pair) →
      saved.length = (if targetLeaf = some leaf then ends.length else 0) →
      s.pc = (if rem = 0 then base + BitVec.ofNat 64 (4 * 93) else base + BitVec.ofNat 64 (4 * 11)) →
      s.getReg .x2 = sp - 48#64 →
      s.getReg .x9 = BitVec.ofNat 64 layer →
      s.getReg .x18 = BitVec.ofNat 64 tree →
      s.getReg .x20 = targetLeafWord targetLeaf →
      s.getReg .x21 = BitVec.ofNat 64 sigBase →
      s.getReg .x22 = BitVec.ofNat 64 leaf →
      s.getReg .x24 = BitVec.ofNat 64 ends.length →
      s.getReg .x25 = BitVec.ofNat 64 (hiMaskOf ends.reverse) →
      s.getReg .x26 = BitVec.ofNat 64 L →
      s.getReg .x27 = BitVec.ofNat 64 maxStep →
      s.getMem 16#64 = skSeed.extractLsb' 0 64 →
      s.getMem 24#64 = skSeed.extractLsb' 64 64 →
      (∀ i < ends.length,
        s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i)) = nodeLo0 (ends.reverse.getD i 0) ∧
        s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8)) = nodeLo1 (ends.reverse.getD i 0)) →
      (targetLeaf = some leaf →
        sigBase + L ≤ TOTAL_NODES ∧
        (∀ ci, ends.length ≤ ci → ci < L →
          (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + (sigBase + ci) / 8))).getLsbD ((sigBase + ci) % 8) = false) ∧
        (∀ ci < ends.length, SigNodeAt s (sigBase + ci) (saved.reverse.getD ci 0)) ∧
        ∃ vf, saveV = some vf ∧ ∀ ci < L, vf ci ≤ maxStep ∧ (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci) →
      WidthLift.Run (WidthLift.physical image) s
        (leafM.goPairs skSeed layer tree leaf (leafSaveV targetLeaf saveV leaf)
          L maxStep pair rem ends saved) (3100 * rem)
        (fun t res cost =>
          t.pc = base + BitVec.ofNat 64 (4 * 93) ∧
          res.1.length = L ∧
          res.2.length = (if targetLeaf = some leaf then L else 0) ∧
          t.getReg .x25 = BitVec.ofNat 64 (hiMaskOf res.1) ∧
          (∀ i < L,
            t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i)) = nodeLo0 (res.1.getD i 0) ∧
            t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8)) = nodeLo1 (res.1.getD i 0)) ∧
          RegsPreserved ([.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x24, .x25, .x28, .x29, .x30, .x31]) s t ∧
          HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2800, 0x2970), (0x2a00, 0x2a10), (sp.toNat - 8, sp.toNat)] s t ∧
          (targetLeaf = none → ∀ a : Word, a.toNat < 0x1000 → t.getMem a = s.getMem a) ∧
          SigPreservedOutside sigBase (sigBase + L) s t ∧
          (∀ idx < TOTAL_NODES, (targetLeaf = some leaf → idx < sigBase ∨ sigBase + L ≤ idx) → SigSlotEq s t idx) ∧
          (targetLeaf = some leaf → ∀ ci < L, SigNodeAt t (sigBase + ci) (res.2.getD ci 0)) ∧
          cost.steps ≤ 3100 * rem ∧ cost.cycles ≤ 23800 * rem) := by
  intro rem
  induction rem with
  | zero =>
    intro pair ends saved s hpr hends hsaved hpc _ _ _ _ _ _ _ hs9 _ _ _ _ hebuf hsave
    simp only [↓reduceIte] at hends hpc
    unfold leafM.goPairs
    refine (WidthLift.Mirror.of_steps_val (ends.reverse, saved.reverse) (Steps.refl s)).conseq (m₂ := 3100 * 0) (by omega) ?_
    rintro t res c ⟨ht, rfl, rfl⟩ _
    subst t
    refine ⟨hpc, by rw [List.length_reverse, hends], by rw [List.length_reverse, hsaved, hends],
      hs9, fun i hi => hebuf i (by omega), RegsPreserved.refl _ s, HighMemEqOutside.of_eq (fun _ => rfl),
      fun _ _ _ => rfl, SigPreservedOutside.refl _ _ s, fun _ _ _ => SigSlotEq.refl s _,
      fun h => by obtain ⟨_, _, hs, _⟩ := hsave h; intro ci hci; exact hs ci (by omega),
      by omega, by omega⟩
  | succ rem ih =>
    intro pair ends saved s hpr hends hsaved hpc hsp hs1 hs2 hs4 hs5 hs6 hs8 hs9 hs10 hs11 hsk0 hsk1 hebuf hsave
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte] at hends hpc
    have h0lt : 2 * pair < L := by omega
    have hp16 : pair < 16 := by omega
    -- 1. PRF step for even chain `2 * pair`
    have hprf := prf lay skSeed layer tree leaf pair hl hlf hp16 s hpc hs1 hs2 hs6
      (by rw [hs8, hends]) hsk0 hsk1
    unfold leafM.goPairs
    -- Helper: `getD` after `cons` + `reverse`
    have hgetD_rev : ∀ (xs : List Node) (x : Node) (i : Nat),
        (x :: xs).reverse.getD i 0 = if i < xs.length then xs.reverse.getD i 0 else if i = xs.length then x else 0 := by
      intro xs x i; rw [List.reverse_cons]
      by_cases h1 : i < xs.length
      · have h1' : i < xs.reverse.length := by rwa [List.length_reverse]
        simp only [h1, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_append_left h1']
      · by_cases h2 : i = xs.length
        · subst h2
          have hge : xs.reverse.length ≤ xs.length := by rw [List.length_reverse]
          simp only [lt_irrefl, ↓reduceIte, List.getD_eq_getElem?_getD,
            List.getElem?_append_right hge, List.length_reverse, Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]
        · have hge : xs.reverse.length ≤ i := by rw [List.length_reverse]; omega
          have hsub : i - xs.reverse.length = (i - xs.length - 1) + 1 := by rw [List.length_reverse]; omega
          simp only [h1, h2, ↓reduceIte, List.getD_eq_getElem?_getD,
            List.getElem?_append_right hge, hsub, List.getElem?_cons_succ, List.getElem?_nil,
            Option.getD_none]
    refine (WidthLift.Run.bind (m₂ := 1500 + (16 + 1500 + 10 + 3100 * rem)) hprf
      (fun s1 ans c1 ⟨hs1_pc, hs1_14, hs1_15, hs1_o0, hs1_o1, hregsPrf, hmemPrf, hc1⟩ _ => by
      have hlow_prf : ∀ a : Word, a.toNat < 0x1000 → s1.getMem a = s.getMem a := fun a ha =>
        hmemPrf a (fun r hr => by left; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> omega)
      have hdig_prf : ∀ ci < 23, s1.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := fun ci hci =>
        hmemPrf.getByte (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> decide)
          _ (fun r hr => by
            rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 from rfl, bv_ofNat_add, bv_ofNat_toNat_small (by omega)]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> omega)
      -- 2. Chain body for even chain `2 * pair`
      have hcb0 := chainBody lay layer tree leaf (2 * pair) maxStep sigBase targetLeaf saveV
        (seedNode (ans.extractLsb' 0 128)) sp hl hlf (by omega) hms htl_lt hsp_al hsp_lo hsp_hi
        (nodeHi_seedNode _) s1 hs1_pc
        (by rw [hregsPrf .x2 (by decide), hsp]) (by rw [hregsPrf .x9 (by decide), hs1])
        (by rw [hregsPrf .x18 (by decide), hs2]) (by rw [hregsPrf .x20 (by decide), hs4])
        (by rw [hregsPrf .x21 (by decide), hs5]) (by rw [hregsPrf .x22 (by decide), hs6])
        (by rw [hregsPrf .x24 (by decide), hs8, hends]) (by rw [hregsPrf .x27 (by decide), hs11])
        hs1_14 hs1_15
        (fun h => by
          obtain ⟨hsb, hhz, hsn, vf, hvf, hdigs⟩ := hsave h
          refine ⟨by omega, ?_, vf, hvf, (hdigs (2 * pair) h0lt).1, by rw [hdig_prf (2 * pair) (by omega)]; exact (hdigs (2 * pair) h0lt).2⟩
          have heq := (SigSlotEq.of_memEqOutside hmemPrf (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> decide) (by omega : sigBase + 2 * pair < TOTAL_NODES)).hi_zero
            (hhz (2 * pair) (by omega) h0lt)
          exact heq)
      refine WidthLift.Run.bind (m₂ := 16 + 1500 + 10 + 3100 * rem)
        (P₂ := fun _ _ _ t (res : List Node × List Node) c =>
          t.pc = base + BitVec.ofNat 64 (4 * 93) ∧
          res.1.length = L ∧
          res.2.length = (if targetLeaf = some leaf then L else 0) ∧
          t.getReg .x25 = BitVec.ofNat 64 (hiMaskOf res.1) ∧
          (∀ i < L, t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i)) = nodeLo0 (res.1.getD i 0) ∧
            t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8)) = nodeLo1 (res.1.getD i 0)) ∧
          RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x24, .x25, .x28, .x29, .x30, .x31] s t ∧
          HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2800, 0x2970), (0x2a00, 0x2a10), (sp.toNat - 8, sp.toNat)] s t ∧
          (targetLeaf = none → ∀ a : Word, a.toNat < 0x1000 → t.getMem a = s.getMem a) ∧
          SigPreservedOutside sigBase (sigBase + L) s t ∧
          (∀ idx < TOTAL_NODES, (targetLeaf = some leaf → idx < sigBase ∨ sigBase + L ≤ idx) → SigSlotEq s t idx) ∧
          (targetLeaf = some leaf → ∀ ci < L, SigNodeAt t (sigBase + ci) (res.2.getD ci 0)) ∧
          c.steps ≤ 16 + 1500 + 10 + 3100 * rem ∧
          c.cycles ≤ 16 + 11700 + 10 + 23800 * rem)
        hcb0 (fun s2 r0 c2 ⟨hs2_pc, hs2_14, hs2_15, hs2_16, hregs0, hhigh0, hnone0, hsig0, hslot0, hsv0, hnsv0, hst0, hcy0⟩ _ => by
        -- 3. ChainDone for even chain `2 * pair`
        obtain ⟨s3, hstD0, hs3_pc, hs3_8, hs3_9, hs3_e0, hs3_e1, hregsD0, hmemD0⟩ :=
          hbtChainDone_spec lay (2 * pair) L ends r0.1 h0lt hL2 hends s2 hs2_pc
            (by rw [hregs0 .x24 (by decide), hregsPrf .x24 (by decide), hs8, hends])
            (by rw [hregs0 .x25 (by decide), hregsPrf .x25 (by decide), hs9])
            (by rw [hregs0 .x26 (by decide), hregsPrf .x26 (by decide), hs10])
            hs2_14 hs2_15 hs2_16
        set ends1 := r0.1 :: ends
        set saved1 := match r0.2 with | some nd => nd :: saved | none => saved
        have hregs_s_s3 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x24, .x25, .x28, .x29, .x30, .x31] s s3 :=
          ((hregsPrf.mono (by decide)).trans (hregs0.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
            (hregsD0.mono (by decide)) (fun _ h => h) (fun _ h => h)
        have hhigh_s_s3 : HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2800, 0x2970), (0x2a00, 0x2a10), (sp.toNat - 8, sp.toNat)] s s3 :=
          ((HighMemEqOutside.of_memEqOutside hmemPrf).mono (fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl
              · exact ⟨(0x1000, 0x1040), by simp, le_rfl, le_rfl⟩
              · exact ⟨(0x1200, 0x1220), by simp, le_rfl, le_rfl⟩
              · exact ⟨(0x2a00, 0x2a10), by simp, le_rfl, le_rfl⟩)).trans
            ((hhigh0.mono (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl
                · exact ⟨(0x1000, 0x1040), by simp, le_rfl, le_rfl⟩
                · exact ⟨(0x1200, 0x1220), by simp, le_rfl, le_rfl⟩
                · exact ⟨(sp.toNat - 8, sp.toNat), by simp, le_rfl, le_rfl⟩)).trans
              ((HighMemEqOutside.of_memEqOutside hmemD0).mono (fun r hr => by
                simp at hr; rw [hr]; exact ⟨(0x2800, 0x2970), by simp, by omega, by omega⟩)))
        have hlow_d0 : ∀ a : Word, a.toNat < 0x1000 → s3.getMem a = s2.getMem a := fun a ha =>
          hmemD0 a (fun r hr => by simp at hr; rw [hr]; left; omega)
        have hnone_s_s3 : targetLeaf = none → ∀ a : Word, a.toNat < 0x1000 → s3.getMem a = s.getMem a := fun hn a ha => by
          rw [hlow_d0 a ha, hnone0 hn a ha, hlow_prf a ha]
        have hsig_s_s3 : SigPreservedOutside sigBase (sigBase + L) s s3 := by
          have h1 := SigPreservedOutside.of_low_eq (lo := sigBase) (hi := sigBase + L) hlow_prf
          have h2 : SigPreservedOutside sigBase (sigBase + L) s1 s2 :=
            ⟨hsig0.1, hsig0.2.1, fun idx hidx hout => hsig0.2.2 idx hidx (by omega)⟩
          exact (h1.trans h2).trans (SigPreservedOutside.of_low_eq hlow_d0)
        have hslot_s_s3 : ∀ idx < TOTAL_NODES, (targetLeaf = some leaf → idx ≠ sigBase + 2 * pair) → SigSlotEq s s3 idx := fun idx hidx hne =>
          ((SigSlotEq.of_memEqOutside hmemPrf (fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> decide) hidx).trans
            (hslot0 idx hidx hne)).trans
            (SigSlotEq.of_memEqOutside hmemD0 (fun r hr => by simp at hr; rw [hr]; omega) hidx)
        have hebuf_s3 : ∀ i < ends1.length,
            s3.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i)) = nodeLo0 (ends1.reverse.getD i 0) ∧
            s3.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8)) = nodeLo1 (ends1.reverse.getD i 0) := by
          intro i hi; simp only [ends1, List.length_cons, hends] at hi
          rw [hgetD_rev ends r0.1 i, hends]
          by_cases hlt : i < 2 * pair
          · simp only [hlt, ↓reduceIte]
            have hkeep : ∀ off : Nat, off < 16 → off % 8 = 0 →
                s3.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + off)) = s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + off)) := fun off hoff hal => by
              have ha : (ADDR_EBUF + BitVec.ofNat 64 (16 * i + off)).toNat = 0x2800 + 16 * i + off := by
                simp only [ADDR_EBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
              rw [hmemD0 _ (fun r hr => by simp at hr; rw [hr]; left; omega),
                hhigh0 _ (by omega) (by omega) (by unfold MEMORY_BYTES; omega) (fun r hr => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> omega),
                hmemPrf _ (fun r hr => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> omega)]
            have hprev := hebuf i (by omega)
            exact ⟨by simpa using (hkeep 0 (by omega) (by omega)).trans hprev.1,
              (hkeep 8 (by omega) (by omega)).trans hprev.2⟩
          · have heq : i = 2 * pair := by omega
            subst heq; simp only [lt_irrefl, ↓reduceIte]
            exact ⟨hs3_e0, hs3_e1⟩
        have hsaved1_len : saved1.length = (if targetLeaf = some leaf then ends1.length else 0) := by
          by_cases h : targetLeaf = some leaf
          · obtain ⟨mid, hmid, _⟩ := hsv0 h
            simp [saved1, hmid, ends1, h, hsaved]
          · simp [saved1, hnsv0 h, h, hsaved]
        have hsk_s3 : s3.getMem 16#64 = skSeed.extractLsb' 0 64 ∧ s3.getMem 24#64 = skSeed.extractLsb' 64 64 :=
          ⟨(hsig_s_s3.getMem_lt_96 16#64 (by decide) (by decide)).trans hsk0,
           (hsig_s_s3.getMem_lt_96 24#64 (by decide) (by decide)).trans hsk1⟩
        have hdig_s3 : ∀ ci < 23, s3.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := fun ci hci => by
          unfold MachineState.getByte
          set a := ADDR_DIGITS + BitVec.ofNat 64 ci
          have ha : a.toNat = 0x1300 + ci := by simp only [a, ADDR_DIGITS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          have hal : (alignToDword a).toNat = (0x1300 + ci) / 8 * 8 := by rw [alignToDword_toNat, ha]; omega
          rw [hhigh_s_s3 (alignToDword a) (by omega) (by omega) (by unfold MEMORY_BYTES; omega) (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)]
        have hsave_s3 : targetLeaf = some leaf →
            sigBase + L ≤ TOTAL_NODES ∧
            (∀ ci, ends1.length ≤ ci → ci < L →
              (s3.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + (sigBase + ci) / 8))).getLsbD ((sigBase + ci) % 8) = false) ∧
            (∀ ci < ends1.length, SigNodeAt s3 (sigBase + ci) (saved1.reverse.getD ci 0)) ∧
            ∃ vf, saveV = some vf ∧ ∀ ci < L, vf ci ≤ maxStep ∧ (s3.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci := by
          intro h
          obtain ⟨hsb, hhz, hsn, vf, hvf, hdigs⟩ := hsave h
          obtain ⟨mid, hmid, hmid_at⟩ := hsv0 h
          refine ⟨hsb, ?_, ?_, vf, hvf, fun ci hci => ⟨(hdigs ci hci).1, by rw [hdig_s3 ci (by omega)]; exact (hdigs ci hci).2⟩⟩
          · intro ci hge hlt
            simp only [ends1, List.length_cons, hends] at hge
            exact (hslot_s_s3 (sigBase + ci) (by omega) (fun _ => by omega)).hi_zero (hhz ci (by omega) hlt)
          · intro ci hci; simp only [ends1, List.length_cons, hends] at hci
            simp only [saved1, hmid]; rw [hgetD_rev saved mid ci, hsaved, if_pos h, hends]
            by_cases hlt : ci < 2 * pair
            · simp only [hlt, ↓reduceIte]
              exact (hslot_s_s3 (sigBase + ci) (by omega) (fun _ => by omega)).sigNodeAt (hsn ci (by omega))
            · have heq : ci = 2 * pair := by omega
              subst heq; simp only [lt_irrefl, ↓reduceIte]
              exact (SigSlotEq.of_memEqOutside hmemD0 (fun r hr => by simp at hr; rw [hr]; omega) (by omega)).sigNodeAt hmid_at
        by_cases h1lt : 2 * pair + 1 < L
        · -- EVEN + ODD CHAIN BOTH EXIST
          simp only [h1lt, ↓reduceIte] at hs3_pc ⊢
          -- 4. Odd seed load (`rel 11..12` + `49..52` → `53`)
          obtain ⟨s4, hstOdd, hs4_pc, hs4_14, hs4_15, hregsOdd, hmemOdd⟩ :=
            hbtOddSeedStep_spec lay pair hp16 s3 hs3_pc hs3_8
          have hs3_o0 : s3.getMem ADDR_ODD_SEED = nodeLo0 (seedNode (ans.extractLsb' 128 128)) := by
            rw [hmemD0 ADDR_ODD_SEED (fun r hr => by simp at hr; rw [hr]; right; simp [ADDR_ODD_SEED]; omega),
              hhigh0 ADDR_ODD_SEED (by decide) (by decide) (by decide) (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl
                · decide
                · decide
                · left; simp [ADDR_ODD_SEED]; omega), hs1_o0]
          have hs3_o1 : s3.getMem (ADDR_ODD_SEED + 8#64) = nodeLo1 (seedNode (ans.extractLsb' 128 128)) := by
            rw [hmemD0 (ADDR_ODD_SEED + 8#64) (fun r hr => by simp at hr; rw [hr]; right; simp [ADDR_ODD_SEED]; omega),
              hhigh0 (ADDR_ODD_SEED + 8#64) (by decide) (by decide) (by decide) (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl
                · decide
                · decide
                · left; simp [ADDR_ODD_SEED]; omega), hs1_o1]
          -- 5. Chain body for odd chain `2 * pair + 1`
          have hcb1 := chainBody lay layer tree leaf (2 * pair + 1) maxStep sigBase targetLeaf saveV
            (seedNode (ans.extractLsb' 128 128)) sp hl hlf (by omega) hms htl_lt hsp_al hsp_lo hsp_hi
            (nodeHi_seedNode _) s4 hs4_pc
            (by rw [hregsOdd .x2 (by decide), hregs_s_s3 .x2 (by decide), hsp])
            (by rw [hregsOdd .x9 (by decide), hregs_s_s3 .x9 (by decide), hs1])
            (by rw [hregsOdd .x18 (by decide), hregs_s_s3 .x18 (by decide), hs2])
            (by rw [hregsOdd .x20 (by decide), hregs_s_s3 .x20 (by decide), hs4])
            (by rw [hregsOdd .x21 (by decide), hregs_s_s3 .x21 (by decide), hs5])
            (by rw [hregsOdd .x22 (by decide), hregs_s_s3 .x22 (by decide), hs6])
            (by rw [hregsOdd .x24 (by decide), hs3_8])
            (by rw [hregsOdd .x27 (by decide), hregs_s_s3 .x27 (by decide), hs11])
            (by rw [hs4_14, hs3_o0]) (by rw [hs4_15, hs3_o1])
            (fun h => by
              obtain ⟨hsb, hhz, _, vf, hvf, hdigs⟩ := hsave_s3 h
              have hb : s4.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + (sigBase + (2 * pair + 1)) / 8)) =
                  s3.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + (sigBase + (2 * pair + 1)) / 8)) := by
                unfold MachineState.getByte; rw [hmemOdd]
              have hd : s4.getByte (ADDR_DIGITS + BitVec.ofNat 64 (2 * pair + 1)) =
                  s3.getByte (ADDR_DIGITS + BitVec.ofNat 64 (2 * pair + 1)) := by
                unfold MachineState.getByte; rw [hmemOdd]
              refine ⟨by omega, by rw [hb]; exact hhz (2 * pair + 1) (by simp [ends1, hends]) h1lt,
                vf, hvf, (hdigs (2 * pair + 1) h1lt).1, by rw [hd]; exact (hdigs (2 * pair + 1) h1lt).2⟩)
          have hst_s2_s4 : Steps image s2 16 16 s4 := Steps.of_eq (hstD0.trans hstOdd) rfl rfl
          refine (WidthLift.Run.bind (m₂ := 10 + 3100 * rem)
            (P₂ := fun _ _ _ t (res : List Node × List Node) c =>
              t.pc = base + BitVec.ofNat 64 (4 * 93) ∧
              res.1.length = L ∧
              res.2.length = (if targetLeaf = some leaf then L else 0) ∧
              t.getReg .x25 = BitVec.ofNat 64 (hiMaskOf res.1) ∧
              (∀ i < L, t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i)) = nodeLo0 (res.1.getD i 0) ∧
                t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8)) = nodeLo1 (res.1.getD i 0)) ∧
              RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x24, .x25, .x28, .x29, .x30, .x31] s t ∧
              HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2800, 0x2970), (0x2a00, 0x2a10), (sp.toNat - 8, sp.toNat)] s t ∧
              (targetLeaf = none → ∀ a : Word, a.toNat < 0x1000 → t.getMem a = s.getMem a) ∧
              SigPreservedOutside sigBase (sigBase + L) s t ∧
              (∀ idx < TOTAL_NODES, (targetLeaf = some leaf → idx < sigBase ∨ sigBase + L ≤ idx) → SigSlotEq s t idx) ∧
              (targetLeaf = some leaf → ∀ ci < L, SigNodeAt t (sigBase + ci) (res.2.getD ci 0)) ∧
              c.steps ≤ 10 + 3100 * rem ∧
              c.cycles ≤ 10 + 23800 * rem)
            (WidthLift.Mirror.steps_then hst_s2_s4 hcb1)
            (fun s5 r1 c3 ⟨c3', ⟨hs5_pc, hs5_14, hs5_15, hs5_16, hregs1, hhigh1, hnone1, hsig1, hslot1, hsv1, hnsv1, hst1, hcy1⟩, _, hc3_eq⟩ _ => by
              -- 6. ChainDone for odd chain `2 * pair + 1`
              obtain ⟨s6, hstD1, hs6_pc, hs6_8, hs6_9, hs6_e0, hs6_e1, hregsD1, hmemD1⟩ :=
                hbtChainDone_spec lay (2 * pair + 1) L ends1 r1.1 h1lt hL2 (by simp [ends1, hends]) s5 hs5_pc
                  (by rw [hregs1 .x24 (by decide), hregsOdd .x24 (by decide), hs3_8])
                  (by rw [hregs1 .x25 (by decide), hregsOdd .x25 (by decide), hs3_9])
                  (by rw [hregs1 .x26 (by decide), hregsOdd .x26 (by decide), hregs_s_s3 .x26 (by decide), hs10])
                  hs5_14 hs5_15 hs5_16
              set ends2 := r1.1 :: ends1
              set saved2 := match r1.2 with | some nd => nd :: saved1 | none => saved1
              have hregs_s_s6 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x24, .x25, .x28, .x29, .x30, .x31] s s6 :=
                ((hregs_s_s3.trans (hregsOdd.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
                  (hregs1.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
                  (hregsD1.mono (by decide)) (fun _ h => h) (fun _ h => h)
              have hhigh_s_s6 : HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2800, 0x2970), (0x2a00, 0x2a10), (sp.toNat - 8, sp.toNat)] s s6 :=
                hhigh_s_s3.trans ((HighMemEqOutside.of_eq hmemOdd).trans
                  ((hhigh1.mono (fun r hr => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                      rcases hr with rfl | rfl | rfl
                      · exact ⟨(0x1000, 0x1040), by simp, le_rfl, le_rfl⟩
                      · exact ⟨(0x1200, 0x1220), by simp, le_rfl, le_rfl⟩
                      · exact ⟨(sp.toNat - 8, sp.toNat), by simp, le_rfl, le_rfl⟩)).trans
                    ((HighMemEqOutside.of_memEqOutside hmemD1).mono (fun r hr => by
                      simp at hr; rw [hr]; exact ⟨(0x2800, 0x2970), by simp, by omega, by omega⟩))))
              have hlow_d1 : ∀ a : Word, a.toNat < 0x1000 → s6.getMem a = s5.getMem a := fun a ha =>
                hmemD1 a (fun r hr => by simp at hr; rw [hr]; left; omega)
              have hnone_s_s6 : targetLeaf = none → ∀ a : Word, a.toNat < 0x1000 → s6.getMem a = s.getMem a := fun hn a ha => by
                rw [hlow_d1 a ha, hnone1 hn a ha, hmemOdd a, hnone_s_s3 hn a ha]
              have hsig_s_s6 : SigPreservedOutside sigBase (sigBase + L) s s6 := by
                have h2 : SigPreservedOutside sigBase (sigBase + L) s4 s5 :=
                  ⟨hsig1.1, hsig1.2.1, fun idx hidx hout => hsig1.2.2 idx hidx (by omega)⟩
                exact ((hsig_s_s3.trans (SigPreservedOutside.of_low_eq (fun a _ => hmemOdd a))).trans h2).trans
                  (SigPreservedOutside.of_low_eq hlow_d1)
              have hslot_s3_s6 : ∀ idx < TOTAL_NODES, (targetLeaf = some leaf → idx ≠ sigBase + (2 * pair + 1)) → SigSlotEq s3 s6 idx := fun idx hidx hne =>
                ((SigSlotEq.of_eq hmemOdd idx).trans (hslot1 idx hidx hne)).trans
                  (SigSlotEq.of_memEqOutside hmemD1 (fun r hr => by simp at hr; rw [hr]; omega) hidx)
              have hslot_s_s6 : ∀ idx < TOTAL_NODES,
                  (targetLeaf = some leaf → idx < sigBase ∨ sigBase + L ≤ idx) → SigSlotEq s s6 idx := fun idx hidx hout =>
                (hslot_s_s3 idx hidx (fun h => by have := hout h; omega)).trans
                  (hslot_s3_s6 idx hidx (fun h => by have := hout h; omega))
              have hlen2 : ends2.length = (if rem = 0 then L else 2 * (pair + 1)) := by
                simp only [ends2, ends1, List.length_cons, hends]; split_ifs <;> omega
              have hpc_s6 : s6.pc = (if rem = 0 then base + BitVec.ofNat 64 (4 * 93) else base + BitVec.ofNat 64 (4 * 11)) := by
                rw [hs6_pc]; by_cases hrem0 : rem = 0
                · have : ¬ (2 * pair + 1 + 1 < L) := by omega
                  simp [hrem0, this]
                · have : 2 * pair + 1 + 1 < L := by omega
                  simp [hrem0, this]
              have hrec := ih (pair + 1) ends2 saved2 s6 (by omega) hlen2
                (by by_cases h : targetLeaf = some leaf
                    · obtain ⟨mid1, hmid1, _⟩ := hsv1 h
                      simp [saved2, hmid1, ends2, h, hsaved1_len]
                    · simp [saved2, hnsv1 h, h, hsaved1_len])
                hpc_s6
                (by rw [hregs_s_s6 .x2 (by decide), hsp]) (by rw [hregs_s_s6 .x9 (by decide), hs1])
                (by rw [hregs_s_s6 .x18 (by decide), hs2]) (by rw [hregs_s_s6 .x20 (by decide), hs4])
                (by rw [hregs_s_s6 .x21 (by decide), hs5]) (by rw [hregs_s_s6 .x22 (by decide), hs6])
                (by rw [hs6_8]; simp [ends2, ends1, hends])
                hs6_9 (by rw [hregs_s_s6 .x26 (by decide), hs10]) (by rw [hregs_s_s6 .x27 (by decide), hs11])
                (by rw [hsig_s_s6.getMem_lt_96 16#64 (by decide) (by decide), hsk0])
                (by rw [hsig_s_s6.getMem_lt_96 24#64 (by decide) (by decide), hsk1])
                (by intro i hi; simp only [ends2, List.length_cons] at hi
                    rw [hgetD_rev ends1 r1.1 i]; simp only [ends1, List.length_cons, hends] at hi ⊢
                    by_cases hlt : i < 2 * pair + 1
                    · simp only [hlt, ↓reduceIte]
                      have hkeep : ∀ off : Nat, off < 16 → off % 8 = 0 →
                          s6.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + off)) = s3.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + off)) := fun off hoff hal => by
                        have ha : (ADDR_EBUF + BitVec.ofNat 64 (16 * i + off)).toNat = 0x2800 + 16 * i + off := by
                          simp only [ADDR_EBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                        rw [hmemD1 _ (fun r hr => by simp at hr; rw [hr]; left; omega),
                          hhigh1 _ (by omega) (by omega) (by unfold MEMORY_BYTES; omega) (fun r hr => by
                            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> omega),
                          hmemOdd]
                      have hprev := hebuf_s3 i (by simp [ends1, hends]; omega)
                      have hk0 := hkeep 0 (by omega) (by omega)
                      rw [Nat.add_zero] at hk0
                      exact ⟨hk0.trans hprev.1, (hkeep 8 (by omega) (by omega)).trans hprev.2⟩
                    · have heq : i = 2 * pair + 1 := by omega
                      subst heq; simp only [lt_irrefl, ↓reduceIte]; exact ⟨hs6_e0, hs6_e1⟩)
                (by intro h
                    obtain ⟨hsb, hhz, hsn, vf, hvf, hdigs⟩ := hsave_s3 h
                    obtain ⟨mid1, hmid1, hmid1_at⟩ := hsv1 h
                    have hdig_s6 : ∀ ci < 23, s6.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := fun ci hci => by
                      unfold MachineState.getByte
                      set a := ADDR_DIGITS + BitVec.ofNat 64 ci
                      have ha : a.toNat = 0x1300 + ci := by simp only [a, ADDR_DIGITS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                      have hal : (alignToDword a).toNat = (0x1300 + ci) / 8 * 8 := by rw [alignToDword_toNat, ha]; omega
                      rw [hhigh_s_s6 (alignToDword a) (by omega) (by omega) (by unfold MEMORY_BYTES; omega) (fun r hr => by
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                        rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)]
                    refine ⟨hsb, ?_, ?_, vf, hvf, fun ci hci => ⟨(hdigs ci hci).1, by rw [hdig_s6 ci (by omega), ← hdig_s3 ci (by omega)]; exact (hdigs ci hci).2⟩⟩
                    · intro ci hge hlt; simp only [ends2, ends1, List.length_cons, hends] at hge
                      exact (hslot_s3_s6 (sigBase + ci) (by omega) (fun _ => by omega)).hi_zero
                        (hhz ci (by simp [ends1, hends]; omega) hlt)
                    · intro ci hci; simp only [ends2, ends1, List.length_cons, hends] at hci
                      simp only [saved2, hmid1]; rw [hgetD_rev saved1 mid1 ci, hsaved1_len, if_pos h]
                      simp only [ends1, List.length_cons, hends]
                      by_cases hlt : ci < 2 * pair + 1
                      · simp only [hlt, ↓reduceIte]
                        exact (hslot_s3_s6 (sigBase + ci) (by omega) (fun _ => by omega)).sigNodeAt
                          (hsn ci (by simp [ends1, hends]; omega))
                      · have heq : ci = 2 * pair + 1 := by omega
                        subst heq; simp only [lt_irrefl, ↓reduceIte]
                        exact (SigSlotEq.of_memEqOutside hmemD1 (fun r hr => by simp at hr; rw [hr]; omega) (by omega)).sigNodeAt hmid1_at)
              refine (WidthLift.Mirror.steps_then hstD1 hrec).conseq (m₂ := 10 + 3100 * rem) (by omega) ?_
              rintro t res c ⟨cR, ⟨htpc, hrl1, hrl2, ht25, htebuf, hrt, hht, hnt, hsigt, hslott, hsvt, hstr, hcyr⟩, _, rfl⟩ _
              exact ⟨htpc, hrl1, hrl2, ht25, htebuf,
                hregs_s_s6.trans hrt (by decide) (by decide),
                hhigh_s_s6.trans hht,
                fun hn a ha => (hnt hn a ha).trans (hnone_s_s6 hn a ha),
                hsig_s_s6.trans hsigt,
                fun idx hidx hout => (hslot_s_s6 idx hidx hout).trans (hslott idx hidx hout),
                hsvt,
                by simp only [ExecCost.add] at hc3_eq ⊢; omega,
                by simp only [ExecCost.add] at hc3_eq ⊢; omega⟩)).conseq (m₂ := 16 + 1500 + 10 + 3100 * rem) (by omega) ?_
          rintro t res c ⟨s5, r1, c3a, c3b, ⟨c3', ⟨_, _, _, _, _, _, _, _, _, _, _, hst1, hcy1⟩, _, rfl⟩, _,
            ⟨htpc, hrl1, hrl2, ht25, htebuf, hrt, hht, hnt, hsigt, hslott, hsvt, hstr, hcyr⟩, _, rfl⟩ _
          exact ⟨htpc, hrl1, hrl2, ht25, htebuf, hrt, hht, hnt, hsigt, hslott, hsvt,
            by simp only [ExecCost.add] at hstr ⊢; omega,
            by simp only [ExecCost.add] at hcyr ⊢; omega⟩
        · -- FINAL ODD-L PAIR (`2 * pair + 1 = L`, so `rem = 0`!)
          have hrem0 : rem = 0 := by omega
          subst hrem0
          simp only [h1lt, ↓reduceIte] at hs3_pc ⊢
          have hrec := ih (pair + 1) ends1 saved1 s3 (by omega) (by simp [ends1, hends]; omega) hsaved1_len
            hs3_pc
            (by rw [hregs_s_s3 .x2 (by decide), hsp]) (by rw [hregs_s_s3 .x9 (by decide), hs1])
            (by rw [hregs_s_s3 .x18 (by decide), hs2]) (by rw [hregs_s_s3 .x20 (by decide), hs4])
            (by rw [hregs_s_s3 .x21 (by decide), hs5]) (by rw [hregs_s_s3 .x22 (by decide), hs6])
            (by rw [hs3_8]; simp [ends1, hends])
            hs3_9 (by rw [hregs_s_s3 .x26 (by decide), hs10]) (by rw [hregs_s_s3 .x27 (by decide), hs11])
            hsk_s3.1 hsk_s3.2 hebuf_s3 hsave_s3
          refine (WidthLift.Mirror.steps_then hstD0 hrec).conseq (m₂ := 16 + 1500 + 10 + 3100 * 0) (by omega) ?_
          rintro t res c ⟨cR, ⟨htpc, hrl1, hrl2, ht25, htebuf, hrt, hht, hnt, hsigt, hslott, hsvt, hstr, hcyr⟩, _, rfl⟩ _
          exact ⟨htpc, hrl1, hrl2, ht25, htebuf,
            hregs_s_s3.trans hrt (by decide) (by decide),
            hhigh_s_s3.trans hht,
            fun hn a ha => (hnt hn a ha).trans (hnone_s_s3 hn a ha),
            hsig_s_s3.trans hsigt,
            fun idx hidx hout => (hslot_s_s3 idx hidx (fun h => by have := hout h; omega)).trans (hslott idx hidx hout),
            hsvt,
            by simp only [ExecCost.add]; omega,
            by simp only [ExecCost.add]; omega⟩))).conseq (m₂ := 3100 * (rem + 1)) (by omega) ?_
    rintro t res c ⟨s1, ans, c1, c23, ⟨_, _, _, _, _, _, _, hc1⟩, _,
      ⟨s2, r0, c2, c3, ⟨_, _, _, _, _, _, _, _, _, _, _, hst0, hcy0⟩, _,
        ⟨htpc, hrl1, hrl2, ht25, htebuf, hrt, hht, hnt, hsigt, hslott, hsvt, hstr, hcyr⟩, _, rfl⟩, _, rfl⟩ _
    exact ⟨htpc, hrl1, hrl2, ht25, htebuf, hrt, hht, hnt, hsigt, hslott, hsvt,
      by rw [hc1]; simp only [ExecCost.add]; omega,
      by rw [hc1]; simp only [ExecCost.add]; omega⟩

#print axioms pairLoop
end ShrincsGolfCandidate.Bgs4.Machine.WidthBuild
