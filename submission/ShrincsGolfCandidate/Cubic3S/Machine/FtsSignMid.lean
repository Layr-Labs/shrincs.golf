import ShrincsGolfCandidate.Cubic3S.Machine.FtsSignMidPairs

namespace ShrincsGolfCandidate.Cubic3S.Machine.FtsSignMid

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Lib.Rv
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Codebook
open ShrincsGolfCandidate.Cubic3S.Wire hiding mkQuery packWords unpackWord packWords_toNat unpackWord_packWords
open ShrincsGolfCandidate.Cubic3S.Machine.Images
open ShrincsGolfCandidate.Cubic3S.Machine.AutoLayout
open ShrincsGolfCandidate.Cubic3S.Machine.Base
open ShrincsGolfCandidate.Cubic3S.Machine.StepMem
open ShrincsGolfCandidate.Cubic3S.Machine.LeafOps
open ShrincsGolfCandidate.Cubic3S.Machine.RoDataOps
open ShrincsGolfCandidate.Cubic3S.Machine.RunChain
open ShrincsGolfCandidate.Cubic3S.Machine.RunChainInv
open ShrincsGolfCandidate.Cubic3S.Machine.FtsGuardOpt
open ShrincsGolfCandidate.Cubic3S.Machine.KeygenLeaf
open ShrincsGolfCandidate.Cubic3S.Machine.FtsSignTerm

/-! ============================================================================
    SECTION 4: Owner (`mdOwner_spec`), Row (`mdRow_spec`), and All 16 Rows (`ftsMidRows_spec`)
    ============================================================================ -/

private theorem mdJ2All_spec
    (pos rowS whoT leafT who narrBase : Nat) (srcUseRcur : Bool)
    (cw : Cw3) (src : List Node)
    (hpos : pos < 2 ^ 37) (hrow : rowS < 16) (hwhoT : whoT < 512) (hleafT : leafT < 8)
    (hwho : who < 512) (hnarr : narrBase + 3 ≤ 180)
    (hcw0 : cw 0 ≤ 7) (hcw1 : cw 1 ≤ 7) (hcw2 : cw 2 ≤ 7)
    (spM : Word) (hspLo : 0x10000 + 48 ≤ spM.toNat) (hspHi : spM.toNat + 48 ≤ RODATA_LO) (hspAl : spM.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = 0x1fcc#64) (hsp : s.getReg .x2 = spM)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 pos) (hx8 : s.getReg .x8 = BitVec.ofNat 64 leafT)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 whoT)
    (hx18 : s.getReg .x18 = (packCw3 cw).zeroExtend 64)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 who)
    (hx20 : s.getReg .x20 = 0#64)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 rowS)
    (hfr8 : s.getMem (spM + 8#64) = rowBuf srcUseRcur)
    (hfr32 : s.getMem (spM + 32#64) = BitVec.ofNat 64 narrBase)
    (hsrc : ∀ k < 8, BufSlotAt s (rowBuf srcUseRcur) ((who * 8 + k) % W_FULL) (src.getD ((who * 8 + k) % W_FULL) 0) ∧
      InChain (src.getD ((who * 8 + k) % W_FULL) 0)) :
    let c (k : Nat) : Node := src.getD ((who * 8 + k) % W_FULL) 0
    let save2 := if who = whoT then some (leafT ^^^ 1, cw 2) else none
    SimRun signImage s
      (do
        let (e0, s2a) ← ftsMergePairM pos rowS 2 who 0 PHYS_MID_2 false save2 (c 0) (c 1)
        let (e1, s2b) ← ftsMergePairM pos rowS 2 who 1 PHYS_MID_2 false save2 (c 2) (c 3)
        let (e2, s2c) ← ftsMergePairM pos rowS 2 who 2 PHYS_MID_2 false save2 (c 4) (c 5)
        let (e3, s2d) ← ftsMergePairM pos rowS 2 who 3 PHYS_MID_2 false save2 (c 6) (c 7)
        pure (((e0, e1), (e2, e3)), ((s2a.or s2b).or s2c).or s2d))
      2556
      (fun t res c =>
        (t.pc = 0x213c#64 ∧
         t.getReg .x2 = spM ∧ t.getReg .x4 = BitVec.ofNat 64 pos ∧
         t.getReg .x8 = BitVec.ofNat 64 leafT ∧ t.getReg .x9 = BitVec.ofNat 64 whoT ∧
         t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x19 = BitVec.ofNat 64 who ∧
         t.getReg .x22 = BitVec.ofNat 64 rowS ∧
         RegsPreserved tmPairClob s t ∧
         InChain res.1.1.1 ∧ InChain res.1.1.2 ∧ InChain res.1.2.1 ∧ InChain res.1.2.2 ∧
         EbufSlotAt t 0 res.1.1.1 ∧ EbufSlotAt t 1 res.1.1.2 ∧
         EbufSlotAt t 2 res.1.2.1 ∧ EbufSlotAt t 3 res.1.2.2 ∧
         (if who = whoT then ∃ n2, res.2 = some n2 ∧ InChain n2 ∧ NarrSlotAt t narrBase n2 else res.2 = none) ∧
         MemEqOutside
           (if who = whoT then
              [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1480),
               (0x2000 + 32 * narrBase, 0x2000 + 32 * narrBase + 32), (spM.toNat - 48, spM.toNat)]
            else [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1480)]) s t) ∧
        c.steps ≤ 2556 ∧ c.cycles ≤ 2676 + 60 * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = 60 ∧ c.calls = 60) := by
  have hleafXor : leafT ^^^ 1 < 8 := Nat.xor_lt_two_pow hleafT (by decide : 1 < 2 ^ 3)
  have hmemMono : ∀ (p : Nat) (hp : p < 4) (u v : MachineState),
      MemEqOutside
        (if who = whoT ∧ (leafT ^^^ 1 = 2 * p ∨ leafT ^^^ 1 = 2 * p + 1) then
           [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400 + 32 * p, 0x1400 + 32 * p + 32),
            (0x2000 + 32 * narrBase, 0x2000 + 32 * narrBase + 32), (spM.toNat - 48, spM.toNat)]
         else [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400 + 32 * p, 0x1400 + 32 * p + 32)]) u v →
      MemEqOutside
        (if who = whoT then
           [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1480),
            (0x2000 + 32 * narrBase, 0x2000 + 32 * narrBase + 32), (spM.toNat - 48, spM.toNat)]
         else [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1480)]) u v := by
    intro p hp u v hm
    by_cases hw : who = whoT
    · simp only [hw, ↓reduceIte] at hm ⊢
      split_ifs at hm
      · exact MemEqOutside.mono hm fun r hr => by
          rcases List.mem_cons.mp hr with rfl | h1; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
          rcases List.mem_cons.mp h1 with rfl | h2; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
          rcases List.mem_cons.mp h2 with rfl | h3; exact ⟨(0x1400, 0x1480), by simp, by omega, by omega⟩
          rcases List.mem_cons.mp h3 with rfl | h4; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
          rcases List.mem_singleton.mp h4 with rfl; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
      · exact MemEqOutside.mono hm fun r hr => by
          rcases List.mem_cons.mp hr with rfl | h1; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
          rcases List.mem_cons.mp h1 with rfl | h2; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
          rcases List.mem_singleton.mp h2 with rfl; exact ⟨(0x1400, 0x1480), by simp, by omega, by omega⟩
    · simp only [hw, false_and, ↓reduceIte] at hm ⊢
      exact MemEqOutside.mono hm fun r hr => by
        rcases List.mem_cons.mp hr with rfl | h1; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
        rcases List.mem_cons.mp h1 with rfl | h2; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
        rcases List.mem_singleton.mp h2 with rfl; exact ⟨(0x1400, 0x1480), by simp, by omega, by omega⟩
  have hkeepFr : ∀ (u : MachineState),
      MemEqOutside
        (if who = whoT then
           [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1480),
            (0x2000 + 32 * narrBase, 0x2000 + 32 * narrBase + 32), (spM.toNat - 48, spM.toNat)]
         else [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1480)]) s u →
      u.getMem (spM + 8#64) = rowBuf srcUseRcur ∧ u.getMem (spM + 32#64) = BitVec.ofNat 64 narrBase ∧
      (∀ k < 8, BufSlotAt u (rowBuf srcUseRcur) ((who * 8 + k) % W_FULL) (src.getD ((who * 8 + k) % W_FULL) 0)) := by
    intro u hm
    have hspOff : ∀ off ≤ 40, u.getMem (spM + BitVec.ofNat 64 off) = s.getMem (spM + BitVec.ofNat 64 off) := fun off hoff => by
      have ha : (spM + BitVec.ofNat 64 off).toNat = spM.toNat + off := by
        rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by unfold RODATA_LO at *; omega)]
      exact hm _ (by intro r hr; split_ifs at hr <;> (simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega))
    refine ⟨(hspOff 8 (by decide)).trans hfr8, (hspOff 32 (by decide)).trans hfr32, fun k hk => ?_⟩
    have hb := rowBuf_toNat srcUseRcur
    have hmod : (who * 8 + k) % W_FULL < 512 := Nat.mod_lt _ (by decide)
    refine bufSlotAt_of_frame (hsrc k hk).1 hm (fun r hr => ?_) hmod
    split_ifs at hr <;> (simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (cases srcUseRcur <;> simp only [↓reduceIte, Bool.false_eq_true] at hb <;> rw [hb] <;> omega))
  have hkeepE : ∀ (p q : Nat) (hp : p < 4) (hq : q < p) (x : Node) (u v : MachineState),
      EbufSlotAt u q x →
      MemEqOutside
        (if who = whoT ∧ (leafT ^^^ 1 = 2 * p ∨ leafT ^^^ 1 = 2 * p + 1) then
           [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400 + 32 * p, 0x1400 + 32 * p + 32),
            (0x2000 + 32 * narrBase, 0x2000 + 32 * narrBase + 32), (spM.toNat - 48, spM.toNat)]
         else [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400 + 32 * p, 0x1400 + 32 * p + 32)]) u v →
      EbufSlotAt v q x := fun p q hp hq x u v he hm =>
    ebufSlotAt_of_frame he hm (fun r hr => by
      split_ifs at hr <;> (simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)) (by omega)
  have hkeepN : ∀ (p : Nat) (hp : p < 4) (x : Node) (u v : MachineState),
      ¬(who = whoT ∧ (leafT ^^^ 1 = 2 * p ∨ leafT ^^^ 1 = 2 * p + 1)) →
      NarrSlotAt u narrBase x →
      MemEqOutside
        (if who = whoT ∧ (leafT ^^^ 1 = 2 * p ∨ leafT ^^^ 1 = 2 * p + 1) then
           [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400 + 32 * p, 0x1400 + 32 * p + 32),
            (0x2000 + 32 * narrBase, 0x2000 + 32 * narrBase + 32), (spM.toNat - 48, spM.toNat)]
         else [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400 + 32 * p, 0x1400 + 32 * p + 32)]) u v →
      NarrSlotAt v narrBase x := fun p hp x u v hno hn hm => by
    simp only [hno, ↓reduceIte] at hm
    exact narrSlotAt_of_frame hn hm (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> omega) (by omega)
  -- Pair 0
  have h0 := mdJ2Pair_spec pos rowS whoT leafT who 0 narrBase srcUseRcur cw
    (src.getD ((who * 8 + 0) % W_FULL) 0) (src.getD ((who * 8 + 1) % W_FULL) 0)
    hpos hrow hwhoT hleafT hwho (by decide) hnarr hcw0 hcw1 hcw2 (hsrc 0 (by decide)).2 (hsrc 1 (by decide)).2
    spM hspLo hspHi hspAl s hpc hsp hx4 hx8 hx9 hx18 hx19 hx20 hx22 hfr8 hfr32
    (hsrc 0 (by decide)).1 (hsrc 1 (by decide)).1
  refine (simRun_bind_cost h0 (m₂ := 1917) (y₂ := 2007 + 45 * ORACLE_QUERY_RISCV_CYCLES) (b₂ := 45) (k₂ := 45)
    (Q := fun t (res : ((Node × Node) × (Node × Node)) × Option Node) =>
      t.pc = 0x213c#64 ∧
      t.getReg .x2 = spM ∧ t.getReg .x4 = BitVec.ofNat 64 pos ∧
      t.getReg .x8 = BitVec.ofNat 64 leafT ∧ t.getReg .x9 = BitVec.ofNat 64 whoT ∧
      t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x19 = BitVec.ofNat 64 who ∧
      t.getReg .x22 = BitVec.ofNat 64 rowS ∧
      RegsPreserved tmPairClob s t ∧
      InChain res.1.1.1 ∧ InChain res.1.1.2 ∧ InChain res.1.2.1 ∧ InChain res.1.2.2 ∧
      EbufSlotAt t 0 res.1.1.1 ∧ EbufSlotAt t 1 res.1.1.2 ∧
      EbufSlotAt t 2 res.1.2.1 ∧ EbufSlotAt t 3 res.1.2.2 ∧
      (if who = whoT then ∃ n2, res.2 = some n2 ∧ InChain n2 ∧ NarrSlotAt t narrBase n2 else res.2 = none) ∧
      MemEqOutside
        (if who = whoT then
           [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1480),
            (0x2000 + 32 * narrBase, 0x2000 + 32 * narrBase + 32), (spM.toNat - 48, spM.toNat)]
         else [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1480)]) s t)
    fun u1 ⟨e0, s2a⟩ ⟨hu1pc, hu1_2, hu1_4, hu1_8, hu1_9, hu1_18, hu1_19, hu1_20, hu1_22, hreg01, he0Ch, he0, hs2a, hm01⟩ => by
    simp only [show (0 + 1 < 4) = True from eq_true (by decide), ↓reduceIte] at hu1pc
    have hm01c := hmemMono 0 (by decide) s u1 hm01
    obtain ⟨hu1f8, hu1f32, hu1src⟩ := hkeepFr u1 hm01c
    -- Pair 1
    have h1 := mdJ2Pair_spec pos rowS whoT leafT who 1 narrBase srcUseRcur cw
      (src.getD ((who * 8 + 2) % W_FULL) 0) (src.getD ((who * 8 + 3) % W_FULL) 0)
      hpos hrow hwhoT hleafT hwho (by decide) hnarr hcw0 hcw1 hcw2 (hsrc 2 (by decide)).2 (hsrc 3 (by decide)).2
      spM hspLo hspHi hspAl u1 hu1pc hu1_2 hu1_4 hu1_8 hu1_9 (hu1_18.trans hx18) hu1_19 hu1_20 hu1_22 hu1f8 hu1f32
      (hu1src 2 (by decide)) (hu1src 3 (by decide))
    refine (simRun_bind_cost h1 (m₂ := 1278) (y₂ := 1338 + 30 * ORACLE_QUERY_RISCV_CYCLES) (b₂ := 30) (k₂ := 30)
      (Q := fun t (res : ((Node × Node) × (Node × Node)) × Option Node) =>
      t.pc = 0x213c#64 ∧
      t.getReg .x2 = spM ∧ t.getReg .x4 = BitVec.ofNat 64 pos ∧
      t.getReg .x8 = BitVec.ofNat 64 leafT ∧ t.getReg .x9 = BitVec.ofNat 64 whoT ∧
      t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x19 = BitVec.ofNat 64 who ∧
      t.getReg .x22 = BitVec.ofNat 64 rowS ∧
      RegsPreserved tmPairClob s t ∧
      InChain res.1.1.1 ∧ InChain res.1.1.2 ∧ InChain res.1.2.1 ∧ InChain res.1.2.2 ∧
      EbufSlotAt t 0 res.1.1.1 ∧ EbufSlotAt t 1 res.1.1.2 ∧
      EbufSlotAt t 2 res.1.2.1 ∧ EbufSlotAt t 3 res.1.2.2 ∧
      (if who = whoT then ∃ n2, res.2 = some n2 ∧ InChain n2 ∧ NarrSlotAt t narrBase n2 else res.2 = none) ∧
      MemEqOutside
        (if who = whoT then
           [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1480),
            (0x2000 + 32 * narrBase, 0x2000 + 32 * narrBase + 32), (spM.toNat - 48, spM.toNat)]
         else [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1480)]) s t)
      fun u2 ⟨e1, s2b⟩ ⟨hu2pc, hu2_2, hu2_4, hu2_8, hu2_9, hu2_18, hu2_19, hu2_20, hu2_22, hreg12, he1Ch, he1, hs2b, hm12⟩ => by
      simp only [show (1 + 1 < 4) = True from eq_true (by decide), ↓reduceIte] at hu2pc
      have hm02c : MemEqOutside _ s u2 := fun a ha => (hmemMono 1 (by decide) u1 u2 hm12 a ha).trans (hm01c a ha)
      obtain ⟨hu2f8, hu2f32, hu2src⟩ := hkeepFr u2 hm02c
      have he0_2 : EbufSlotAt u2 0 e0 := hkeepE 1 0 (by decide) (by decide) e0 u1 u2 he0 hm12
      -- Pair 2
      have h2 := mdJ2Pair_spec pos rowS whoT leafT who 2 narrBase srcUseRcur cw
        (src.getD ((who * 8 + 4) % W_FULL) 0) (src.getD ((who * 8 + 5) % W_FULL) 0)
        hpos hrow hwhoT hleafT hwho (by decide) hnarr hcw0 hcw1 hcw2 (hsrc 4 (by decide)).2 (hsrc 5 (by decide)).2
        spM hspLo hspHi hspAl u2 hu2pc hu2_2 hu2_4 hu2_8 hu2_9 (hu2_18.trans (hu1_18.trans hx18)) hu2_19 hu2_20 hu2_22 hu2f8 hu2f32
        (hu2src 4 (by decide)) (hu2src 5 (by decide))
      refine (simRun_bind_cost h2 (m₂ := 639) (y₂ := 669 + 15 * ORACLE_QUERY_RISCV_CYCLES) (b₂ := 15) (k₂ := 15)
        (Q := fun t (res : ((Node × Node) × (Node × Node)) × Option Node) =>
      t.pc = 0x213c#64 ∧
      t.getReg .x2 = spM ∧ t.getReg .x4 = BitVec.ofNat 64 pos ∧
      t.getReg .x8 = BitVec.ofNat 64 leafT ∧ t.getReg .x9 = BitVec.ofNat 64 whoT ∧
      t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x19 = BitVec.ofNat 64 who ∧
      t.getReg .x22 = BitVec.ofNat 64 rowS ∧
      RegsPreserved tmPairClob s t ∧
      InChain res.1.1.1 ∧ InChain res.1.1.2 ∧ InChain res.1.2.1 ∧ InChain res.1.2.2 ∧
      EbufSlotAt t 0 res.1.1.1 ∧ EbufSlotAt t 1 res.1.1.2 ∧
      EbufSlotAt t 2 res.1.2.1 ∧ EbufSlotAt t 3 res.1.2.2 ∧
      (if who = whoT then ∃ n2, res.2 = some n2 ∧ InChain n2 ∧ NarrSlotAt t narrBase n2 else res.2 = none) ∧
      MemEqOutside
        (if who = whoT then
           [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1480),
            (0x2000 + 32 * narrBase, 0x2000 + 32 * narrBase + 32), (spM.toNat - 48, spM.toNat)]
         else [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1480)]) s t)
        fun u3 ⟨e2, s2c⟩ ⟨hu3pc, hu3_2, hu3_4, hu3_8, hu3_9, hu3_18, hu3_19, hu3_20, hu3_22, hreg23, he2Ch, he2, hs2c, hm23⟩ => by
        simp only [show (2 + 1 < 4) = True from eq_true (by decide), ↓reduceIte] at hu3pc
        have hm03c : MemEqOutside _ s u3 := fun a ha => (hmemMono 2 (by decide) u2 u3 hm23 a ha).trans (hm02c a ha)
        obtain ⟨hu3f8, hu3f32, hu3src⟩ := hkeepFr u3 hm03c
        have he0_3 : EbufSlotAt u3 0 e0 := hkeepE 2 0 (by decide) (by decide) e0 u2 u3 he0_2 hm23
        have he1_3 : EbufSlotAt u3 1 e1 := hkeepE 2 1 (by decide) (by decide) e1 u2 u3 he1 hm23
        -- Pair 3
        have h3 := mdJ2Pair_spec pos rowS whoT leafT who 3 narrBase srcUseRcur cw
          (src.getD ((who * 8 + 6) % W_FULL) 0) (src.getD ((who * 8 + 7) % W_FULL) 0)
          hpos hrow hwhoT hleafT hwho (by decide) hnarr hcw0 hcw1 hcw2 (hsrc 6 (by decide)).2 (hsrc 7 (by decide)).2
          spM hspLo hspHi hspAl u3 hu3pc hu3_2 hu3_4 hu3_8 hu3_9 (hu3_18.trans (hu2_18.trans (hu1_18.trans hx18))) hu3_19 hu3_20 hu3_22 hu3f8 hu3f32
          (hu3src 6 (by decide)) (hu3src 7 (by decide))
        refine simRun_map_cost (f := fun r => (((e0, e1), (e2, r.1)), ((s2a.or s2b).or s2c).or r.2)) h3 ?_
        exact fun t ⟨e3, s2d⟩ ⟨htpc, ht2, ht4, ht8, ht9, ht18, ht19, _, ht22, hreg3t, he3Ch, he3, hs2d, hm3t⟩ => by
          simp only [show (3 + 1 < 4) = False from eq_false (by decide), ↓reduceIte] at htpc
          have hm0t : MemEqOutside _ s t := fun a ha => (hmemMono 3 (by decide) u3 t hm3t a ha).trans (hm03c a ha)
          have hreg0t : RegsPreserved tmPairClob s t :=
            ((hreg01.trans hreg12 (fun _ h => h) (fun _ h => h)).trans hreg23 (fun _ h => h) (fun _ h => h)).trans hreg3t (fun _ h => h) (fun _ h => h)
          have hsaveAll : if who = whoT then ∃ n2, ((s2a.or s2b).or s2c).or s2d = some n2 ∧ InChain n2 ∧ NarrSlotAt t narrBase n2
            else ((s2a.or s2b).or s2c).or s2d = none := by
            by_cases hw : who = whoT
            · simp only [hw, ↓reduceIte]
              have hcases : (leafT ^^^ 1 = 0 ∨ leafT ^^^ 1 = 1) ∨ (leafT ^^^ 1 = 2 ∨ leafT ^^^ 1 = 3) ∨
                            (leafT ^^^ 1 = 4 ∨ leafT ^^^ 1 = 5) ∨ (leafT ^^^ 1 = 6 ∨ leafT ^^^ 1 = 7) := by omega
              rcases hcases with hc0 | hc1 | hc2 | hc3
              · have h0' : who = whoT ∧ (leafT ^^^ 1 = 2 * 0 ∨ leafT ^^^ 1 = 2 * 0 + 1) := ⟨hw, hc0⟩
                have h1' : ¬(who = whoT ∧ (leafT ^^^ 1 = 2 * 1 ∨ leafT ^^^ 1 = 2 * 1 + 1)) := by omega
                have h2' : ¬(who = whoT ∧ (leafT ^^^ 1 = 2 * 2 ∨ leafT ^^^ 1 = 2 * 2 + 1)) := by omega
                have h3' : ¬(who = whoT ∧ (leafT ^^^ 1 = 2 * 3 ∨ leafT ^^^ 1 = 2 * 3 + 1)) := by omega
                simp only [eq_true h0', eq_false h1', eq_false h2', eq_false h3', ↓reduceIte] at hs2a hs2b hs2c hs2d
                obtain ⟨n2, hn2, hch, hns1⟩ := hs2a
                exact ⟨n2, by simp [hn2, Option.or], hch, hkeepN 3 (by decide) n2 u3 t h3' (hkeepN 2 (by decide) n2 u2 u3 h2' (hkeepN 1 (by decide) n2 u1 u2 h1' hns1 hm12) hm23) hm3t⟩
              · have h0' : ¬(who = whoT ∧ (leafT ^^^ 1 = 2 * 0 ∨ leafT ^^^ 1 = 2 * 0 + 1)) := by omega
                have h1' : who = whoT ∧ (leafT ^^^ 1 = 2 * 1 ∨ leafT ^^^ 1 = 2 * 1 + 1) := ⟨hw, hc1⟩
                have h2' : ¬(who = whoT ∧ (leafT ^^^ 1 = 2 * 2 ∨ leafT ^^^ 1 = 2 * 2 + 1)) := by omega
                have h3' : ¬(who = whoT ∧ (leafT ^^^ 1 = 2 * 3 ∨ leafT ^^^ 1 = 2 * 3 + 1)) := by omega
                simp only [eq_false h0', eq_true h1', eq_false h2', eq_false h3', ↓reduceIte] at hs2a hs2b hs2c hs2d
                obtain ⟨n2, hn2, hch, hns2⟩ := hs2b
                exact ⟨n2, by simp [hs2a, hn2, Option.or], hch, hkeepN 3 (by decide) n2 u3 t h3' (hkeepN 2 (by decide) n2 u2 u3 h2' hns2 hm23) hm3t⟩
              · have h0' : ¬(who = whoT ∧ (leafT ^^^ 1 = 2 * 0 ∨ leafT ^^^ 1 = 2 * 0 + 1)) := by omega
                have h1' : ¬(who = whoT ∧ (leafT ^^^ 1 = 2 * 1 ∨ leafT ^^^ 1 = 2 * 1 + 1)) := by omega
                have h2' : who = whoT ∧ (leafT ^^^ 1 = 2 * 2 ∨ leafT ^^^ 1 = 2 * 2 + 1) := ⟨hw, hc2⟩
                have h3' : ¬(who = whoT ∧ (leafT ^^^ 1 = 2 * 3 ∨ leafT ^^^ 1 = 2 * 3 + 1)) := by omega
                simp only [eq_false h0', eq_false h1', eq_true h2', eq_false h3', ↓reduceIte] at hs2a hs2b hs2c hs2d
                obtain ⟨n2, hn2, hch, hns3⟩ := hs2c
                exact ⟨n2, by simp [hs2a, hs2b, hn2, Option.or], hch, hkeepN 3 (by decide) n2 u3 t h3' hns3 hm3t⟩
              · have h0' : ¬(who = whoT ∧ (leafT ^^^ 1 = 2 * 0 ∨ leafT ^^^ 1 = 2 * 0 + 1)) := by omega
                have h1' : ¬(who = whoT ∧ (leafT ^^^ 1 = 2 * 1 ∨ leafT ^^^ 1 = 2 * 1 + 1)) := by omega
                have h2' : ¬(who = whoT ∧ (leafT ^^^ 1 = 2 * 2 ∨ leafT ^^^ 1 = 2 * 2 + 1)) := by omega
                have h3' : who = whoT ∧ (leafT ^^^ 1 = 2 * 3 ∨ leafT ^^^ 1 = 2 * 3 + 1) := ⟨hw, hc3⟩
                simp only [eq_false h0', eq_false h1', eq_false h2', eq_true h3', ↓reduceIte] at hs2a hs2b hs2c hs2d
                obtain ⟨n2, hn2, hch, hnst⟩ := hs2d
                exact ⟨n2, by simp [hs2a, hs2b, hs2c, hn2, Option.or], hch, hnst⟩
            · simp only [hw, false_and, ↓reduceIte] at hs2a hs2b hs2c hs2d ⊢
              simp [hs2a, hs2b, hs2c, hs2d, Option.or]
          exact ⟨htpc, ht2, ht4, ht8, ht9, ht18.trans (hu3_18.trans (hu2_18.trans hu1_18)), ht19, ht22,
            hreg0t, he0Ch, he1Ch, he2Ch, he3Ch,
            hkeepE 3 0 (by decide) (by decide) e0 u3 t he0_3 hm3t,
            hkeepE 3 1 (by decide) (by decide) e1 u3 t he1_3 hm3t,
            hkeepE 3 2 (by decide) (by decide) e2 u3 t he2 hm3t,
            he3, hsaveAll, hm0t⟩).conseq (le_refl _)
        fun t res c ⟨hp, hst, hcyc, hblk, hcal⟩ _ => ⟨hp, by omega, by omega, by omega, by omega⟩).conseq (le_refl _)
      fun t res c ⟨hp, hst, hcyc, hblk, hcal⟩ _ => ⟨hp, by omega, by omega, by omega, by omega⟩).conseq (le_refl _)
    fun t res c ⟨hp, hst, hcyc, hblk, hcal⟩ _ => ⟨hp, by omega, by omega, by omega, by omega⟩

private theorem mdJ1All_spec
    (pos rowS whoT leafT who narrBase : Nat)
    (cw : Cw3) (e0 e1 e2 e3 : Node)
    (hpos : pos < 2 ^ 37) (hrow : rowS < 16) (hwhoT : whoT < 512) (hleafT : leafT < 8)
    (hwho : who < 512) (hnarr : narrBase + 3 ≤ 180)
    (hcw0 : cw 0 ≤ 7) (hcw1 : cw 1 ≤ 7) (hcw2 : cw 2 ≤ 7)
    (he0Ch : InChain e0) (he1Ch : InChain e1) (he2Ch : InChain e2) (he3Ch : InChain e3)
    (spM : Word) (hspLo : 0x10000 + 48 ≤ spM.toNat) (hspHi : spM.toNat + 48 ≤ RODATA_LO) (hspAl : spM.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = 0x213c#64) (hsp : s.getReg .x2 = spM)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 pos) (hx8 : s.getReg .x8 = BitVec.ofNat 64 leafT)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 whoT)
    (hx18 : s.getReg .x18 = (packCw3 cw).zeroExtend 64)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 who)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 rowS)
    (hfr32 : s.getMem (spM + 32#64) = BitVec.ofNat 64 narrBase)
    (he0 : EbufSlotAt s 0 e0) (he1 : EbufSlotAt s 1 e1) (he2 : EbufSlotAt s 2 e2) (he3 : EbufSlotAt s 3 e3) :
    let save1 := if who = whoT then some ((leafT / 2) ^^^ 1, cw 1) else none
    SimRun signImage s
      (do
        let (e4, s1a) ← ftsMergePairM pos rowS 1 who 0 PHYS_MID_1 false save1 e0 e1
        let (e5, s1b) ← ftsMergePairM pos rowS 1 who 1 PHYS_MID_1 false save1 e2 e3
        pure ((e4, e5), s1a.or s1b))
      1281
      (fun t res c =>
        (t.pc = 0x22b4#64 ∧
         t.getReg .x2 = spM ∧ t.getReg .x4 = BitVec.ofNat 64 pos ∧
         t.getReg .x8 = BitVec.ofNat 64 leafT ∧ t.getReg .x9 = BitVec.ofNat 64 whoT ∧
         t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x19 = BitVec.ofNat 64 who ∧
         t.getReg .x22 = BitVec.ofNat 64 rowS ∧
         RegsPreserved tmPairClob s t ∧
         InChain res.1.1 ∧ InChain res.1.2 ∧
         EbufSlotAt t 4 res.1.1 ∧ EbufSlotAt t 5 res.1.2 ∧
         (if who = whoT then ∃ n1, res.2 = some n1 ∧ InChain n1 ∧ NarrSlotAt t (narrBase + 1) n1 else res.2 = none) ∧
         MemEqOutside
           (if who = whoT then
              [(0x1000, 0x1040), (0x1200, 0x1220), (0x1480, 0x14C0),
               (0x2000 + 32 * (narrBase + 1), 0x2000 + 32 * (narrBase + 1) + 32), (spM.toNat - 48, spM.toNat)]
            else [(0x1000, 0x1040), (0x1200, 0x1220), (0x1480, 0x14C0)]) s t) ∧
        c.steps ≤ 1281 ∧ c.cycles ≤ 1341 + 30 * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = 30 ∧ c.calls = 30) := by
  have hleafXor : (leafT / 2) ^^^ 1 < 4 := Nat.xor_lt_two_pow (by omega : leafT / 2 < 4) (by decide : 1 < 2 ^ 2)
  have hsubI : CodeAt signImage 0x213c#64 mdBlkJ1Init := md_code_sub (lo := 123) (len := 1) (by decide)
  have hstI : Steps signImage s 1 1 (mdSymJ1Init.res.st.toState s (mdSymJ1Init.res.pc.eval s)) :=
    Steps.of_eq (symRun_sound mdSymJ1Init hsubI s hpc trivial) rfl rfl
  set u0 := mdSymJ1Init.res.st.toState s (mdSymJ1Init.res.pc.eval s) with hu0
  have hu0pc : u0.pc = 0x2140#64 := by simp only [hu0, SymState.toState_pc, mdSymJ1Init.res, E.eval]
  have hregI : RegsPreserved tmPairClob s u0 := SymState.regsPreserved mdPresJ1Init s _
  have hmemI : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil mdNilJ1Init s _
  have h0 := mdJ1Pair_spec pos rowS whoT leafT who 0 narrBase cw e0 e1
    hpos hrow hwhoT hleafT hwho (by decide) hnarr hcw0 hcw1 hcw2 he0Ch he1Ch
    spM hspLo hspHi hspAl u0 hu0pc
    ((hregI .x2 (by decide)).trans hsp) ((hregI .x4 (by decide)).trans hx4)
    ((hregI .x8 (by decide)).trans hx8) ((hregI .x9 (by decide)).trans hx9)
    ((hregI .x18 (by decide)).trans hx18) ((hregI .x19 (by decide)).trans hx19)
    (by simp only [hu0, SymState.toState_getReg, mdSymJ1Init.res, RegFile.get, E.eval])
    ((hregI .x22 (by decide)).trans hx22)
    (by rw [hmemI]; exact hfr32)
    (ebufSlotAt_of_frame (rs := []) he0 (fun a _ => hmemI a) (fun _ h => by cases h) (by decide))
    (ebufSlotAt_of_frame (rs := []) he1 (fun a _ => hmemI a) (fun _ h => by cases h) (by decide))
  have h0s := simRun_steps_then_cost hstI h0
  refine (simRun_bind_cost h0s (m₂ := 640) (y₂ := 670 + 15 * ORACLE_QUERY_RISCV_CYCLES) (b₂ := 15) (k₂ := 15)
    (Q := fun t (res : (Node × Node) × Option Node) =>
      t.pc = 0x22b4#64 ∧
      t.getReg .x2 = spM ∧ t.getReg .x4 = BitVec.ofNat 64 pos ∧
      t.getReg .x8 = BitVec.ofNat 64 leafT ∧ t.getReg .x9 = BitVec.ofNat 64 whoT ∧
      t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x19 = BitVec.ofNat 64 who ∧
      t.getReg .x22 = BitVec.ofNat 64 rowS ∧
      RegsPreserved tmPairClob s t ∧
      InChain res.1.1 ∧ InChain res.1.2 ∧
      EbufSlotAt t 4 res.1.1 ∧ EbufSlotAt t 5 res.1.2 ∧
      (if who = whoT then ∃ n1, res.2 = some n1 ∧ InChain n1 ∧ NarrSlotAt t (narrBase + 1) n1 else res.2 = none) ∧
      MemEqOutside
        (if who = whoT then
           [(0x1000, 0x1040), (0x1200, 0x1220), (0x1480, 0x14C0),
            (0x2000 + 32 * (narrBase + 1), 0x2000 + 32 * (narrBase + 1) + 32), (spM.toNat - 48, spM.toNat)]
         else [(0x1000, 0x1040), (0x1200, 0x1220), (0x1480, 0x14C0)]) s t)
    fun u1 ⟨e4, s1a⟩ ⟨hu1pc, hu1_2, hu1_4, hu1_8, hu1_9, hu1_18, hu1_19, hu1_20, hu1_22, hreg01, he4Ch, he4, hs1a, hm01⟩ => by
    simp only [show (0 + 1 < 2) = True from eq_true (by decide), ↓reduceIte] at hu1pc
    have hu1f32 : u1.getMem (spM + 32#64) = BitVec.ofNat 64 narrBase := by
      have ha : (spM + 32#64).toNat = spM.toNat + 32 := by
        rw [BitVec.toNat_add, show (32#64 : Word).toNat = 32 from rfl, Nat.mod_eq_of_lt (by unfold RODATA_LO at *; omega)]
      rw [hm01 _ (by intro r hr; split_ifs at hr <;> (simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)), hmemI, hfr32]
    have hu1e2 : EbufSlotAt u1 2 e2 := ebufSlotAt_of_frame (ebufSlotAt_of_frame (rs := []) he2 (fun a _ => hmemI a) (fun _ h => by cases h) (by decide)) hm01
      (fun r hr => by split_ifs at hr <;> (simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)) (by decide)
    have hu1e3 : EbufSlotAt u1 3 e3 := ebufSlotAt_of_frame (ebufSlotAt_of_frame (rs := []) he3 (fun a _ => hmemI a) (fun _ h => by cases h) (by decide)) hm01
      (fun r hr => by split_ifs at hr <;> (simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)) (by decide)
    have h1 := mdJ1Pair_spec pos rowS whoT leafT who 1 narrBase cw e2 e3
      hpos hrow hwhoT hleafT hwho (by decide) hnarr hcw0 hcw1 hcw2 he2Ch he3Ch
      spM hspLo hspHi hspAl u1 hu1pc hu1_2 hu1_4 hu1_8 hu1_9 (hu1_18.trans ((hregI .x18 (by decide)).trans hx18))
      hu1_19 hu1_20 hu1_22 hu1f32 hu1e2 hu1e3
    refine simRun_map_cost (f := fun r => ((e4, r.1), s1a.or r.2)) h1 ?_
    exact fun t ⟨e5, s1b⟩ ⟨htpc, ht2, ht4, ht8, ht9, ht18, ht19, _, ht22, hreg1t, he5Ch, he5, hs1b, hm1t⟩ => by
      simp only [show (1 + 1 < 2) = False from eq_false (by decide), ↓reduceIte] at htpc
      have he4_t : EbufSlotAt t 4 e4 := ebufSlotAt_of_frame he4 hm1t
        (fun r hr => by split_ifs at hr <;> (simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)) (by decide)
      have hm0t : MemEqOutside
          (if who = whoT then
             [(0x1000, 0x1040), (0x1200, 0x1220), (0x1480, 0x14C0),
              (0x2000 + 32 * (narrBase + 1), 0x2000 + 32 * (narrBase + 1) + 32), (spM.toNat - 48, spM.toNat)]
           else [(0x1000, 0x1040), (0x1200, 0x1220), (0x1480, 0x14C0)]) s t := by
        have hlift : ∀ (p : Nat) (hp : p < 2) (u v : MachineState),
            MemEqOutside
              (if who = whoT ∧ ((leafT / 2) ^^^ 1 = 2 * p ∨ (leafT / 2) ^^^ 1 = 2 * p + 1) then
                 [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400 + 32 * (4 + p), 0x1400 + 32 * (4 + p) + 32),
                  (0x2000 + 32 * (narrBase + 1), 0x2000 + 32 * (narrBase + 1) + 32), (spM.toNat - 48, spM.toNat)]
               else [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400 + 32 * (4 + p), 0x1400 + 32 * (4 + p) + 32)]) u v →
            MemEqOutside
              (if who = whoT then
                 [(0x1000, 0x1040), (0x1200, 0x1220), (0x1480, 0x14C0),
                  (0x2000 + 32 * (narrBase + 1), 0x2000 + 32 * (narrBase + 1) + 32), (spM.toNat - 48, spM.toNat)]
               else [(0x1000, 0x1040), (0x1200, 0x1220), (0x1480, 0x14C0)]) u v := by
          intro p hp u v hm
          by_cases hw : who = whoT
          · simp only [hw, ↓reduceIte] at hm ⊢
            split_ifs at hm
            · exact MemEqOutside.mono hm fun r hr => by
                rcases List.mem_cons.mp hr with rfl | h1; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
                rcases List.mem_cons.mp h1 with rfl | h2; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
                rcases List.mem_cons.mp h2 with rfl | h3; exact ⟨(0x1480, 0x14C0), by simp, by omega, by omega⟩
                rcases List.mem_cons.mp h3 with rfl | h4; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
                rcases List.mem_singleton.mp h4 with rfl; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
            · exact MemEqOutside.mono hm fun r hr => by
                rcases List.mem_cons.mp hr with rfl | h1; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
                rcases List.mem_cons.mp h1 with rfl | h2; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
                rcases List.mem_singleton.mp h2 with rfl; exact ⟨(0x1480, 0x14C0), by simp, by omega, by omega⟩
          · simp only [hw, false_and, ↓reduceIte] at hm ⊢
            exact MemEqOutside.mono hm fun r hr => by
              rcases List.mem_cons.mp hr with rfl | h1; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
              rcases List.mem_cons.mp h1 with rfl | h2; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
              rcases List.mem_singleton.mp h2 with rfl; exact ⟨(0x1480, 0x14C0), by simp, by omega, by omega⟩
        intro a ha
        rw [hlift 1 (by decide) u1 t hm1t a ha, hlift 0 (by decide) u0 u1 hm01 a ha, hmemI a]
      have hsave : if who = whoT then ∃ n1, s1a.or s1b = some n1 ∧ InChain n1 ∧ NarrSlotAt t (narrBase + 1) n1
          else s1a.or s1b = none := by
        by_cases hw : who = whoT
        · simp only [hw, ↓reduceIte]
          by_cases hc0 : (leafT / 2) ^^^ 1 = 0 ∨ (leafT / 2) ^^^ 1 = 1
          · have h0' : who = whoT ∧ ((leafT / 2) ^^^ 1 = 2 * 0 ∨ (leafT / 2) ^^^ 1 = 2 * 0 + 1) := ⟨hw, hc0⟩
            have h1' : ¬(who = whoT ∧ ((leafT / 2) ^^^ 1 = 2 * 1 ∨ (leafT / 2) ^^^ 1 = 2 * 1 + 1)) := by omega
            simp only [eq_true h0', eq_false h1', ↓reduceIte] at hs1a hs1b hm1t
            obtain ⟨n1, hn1, hch, hns1⟩ := hs1a
            have hnst : NarrSlotAt t (narrBase + 1) n1 := narrSlotAt_of_frame hns1 hm1t
              (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> omega) (by omega)
            exact ⟨n1, by simp [hn1, Option.or], hch, hnst⟩
          · have h0' : ¬(who = whoT ∧ ((leafT / 2) ^^^ 1 = 2 * 0 ∨ (leafT / 2) ^^^ 1 = 2 * 0 + 1)) := by omega
            have h1' : who = whoT ∧ ((leafT / 2) ^^^ 1 = 2 * 1 ∨ (leafT / 2) ^^^ 1 = 2 * 1 + 1) := ⟨hw, by omega⟩
            simp only [eq_false h0', eq_true h1', ↓reduceIte] at hs1a hs1b
            obtain ⟨n1, hn1, hch, hnst⟩ := hs1b
            exact ⟨n1, by simp [hs1a, hn1, Option.or], hch, hnst⟩
        · simp only [hw, false_and, ↓reduceIte] at hs1a hs1b ⊢
          simp [hs1a, hs1b, Option.or]
      exact ⟨htpc, ht2, ht4, ht8, ht9, ht18.trans (hu1_18.trans (hregI .x18 (by decide))), ht19, ht22,
        (hregI.trans hreg01 (fun _ h => h) (fun _ h => h)).trans hreg1t (fun _ h => h) (fun _ h => h),
        he4Ch, he5Ch, he4_t, he5, hsave, hm0t⟩).conseq (le_refl _)
    fun t res c ⟨hp, hst, hcyc, hblk, hcal⟩ _ => ⟨hp, by omega, by omega, by omega, by omega⟩

/-- Full single middle-row owner `(rowS, who)` (`0x1fc8#64` -> `0x1fc8#64` if `who + 1 < wS` else `0x23dc#64`). -/
private theorem mdOwner_spec
    (pos rowS wS whoT leafT who narrBase : Nat) (srcUseRcur : Bool)
    (cw : Cw3) (src : List Node)
    (hpos : pos < 2 ^ 37) (hrow : rowS < 16) (hwS : wS ≤ 512) (hwhoT : whoT < 512) (hleafT : leafT < 8)
    (hwho : who < wS) (hnarr : narrBase + 3 ≤ 180)
    (hcw0 : cw 0 ≤ 7) (hcw1 : cw 1 ≤ 7) (hcw2 : cw 2 ≤ 7)
    (spM : Word) (hspLo : 0x10000 + 48 ≤ spM.toNat) (hspHi : spM.toNat + 48 ≤ RODATA_LO) (hspAl : spM.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = 0x1fc8#64) (hsp : s.getReg .x2 = spM)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 pos) (hx8 : s.getReg .x8 = BitVec.ofNat 64 leafT)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 whoT)
    (hx18 : s.getReg .x18 = (packCw3 cw).zeroExtend 64)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 who)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 rowS)
    (hfr : MidFrameAt s spM rowS (rowBuf srcUseRcur) (rowBuf (!srcUseRcur)) wS narrBase)
    (hsrc : ∀ k < 8, BufSlotAt s (rowBuf srcUseRcur) ((who * 8 + k) % W_FULL) (src.getD ((who * 8 + k) % W_FULL) 0) ∧
      InChain (src.getD ((who * 8 + k) % W_FULL) 0)) :
    SimRun signImage s
      (ftsMidOwnerM pos rowS who src (if who = whoT then some leafT else none) cw) 4459
      (fun t res c =>
        (t.pc = (if who + 1 < wS then 0x1fc8#64 else 0x23dc#64) ∧
         t.getReg .x2 = spM ∧ t.getReg .x4 = BitVec.ofNat 64 pos ∧
         t.getReg .x8 = BitVec.ofNat 64 leafT ∧ t.getReg .x9 = BitVec.ofNat 64 whoT ∧
         t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x19 = BitVec.ofNat 64 (who + 1) ∧
         t.getReg .x22 = BitVec.ofNat 64 rowS ∧
         RegsPreserved tmClob s t ∧
         (if rowS = 0 then InMerkle res.1 else InChain res.1) ∧
         BufSlotAt t (rowBuf (!srcUseRcur)) who res.1 ∧
         (if who = whoT then
            ∃ n2 n1 n0, res.2 = some (n2, n1, n0) ∧ InChain n2 ∧ InChain n1 ∧ InChain n0 ∧
              NarrSlotAt t narrBase n2 ∧ NarrSlotAt t (narrBase + 1) n1 ∧ NarrSlotAt t (narrBase + 2) n0
          else res.2 = none) ∧
         MemEqOutside
           (if who = whoT then
              [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1600),
               (0x2000 + 32 * narrBase, 0x2000 + 32 * (narrBase + 3)),
               ((rowBuf (!srcUseRcur)).toNat + 32 * who, (rowBuf (!srcUseRcur)).toNat + 32 * who + 32),
               (spM.toNat - 48, spM.toNat)]
            else [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1600),
                  ((rowBuf (!srcUseRcur)).toNat + 32 * who, (rowBuf (!srcUseRcur)).toNat + 32 * who + 32)]) s t) ∧
        c.steps ≤ 4459 ∧ c.cycles ≤ 4669 + 105 * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = 105 ∧ c.calls = 105) := by
  have hmap2 : Option.map (fun tl => (tl ^^^ 1, cw 2)) (if who = whoT then some leafT else none) =
      (if who = whoT then some (leafT ^^^ 1, cw 2) else none) := by by_cases h : who = whoT <;> simp [h]
  have hmap1 : Option.map (fun tl => ((tl / 2) ^^^ 1, cw 1)) (if who = whoT then some leafT else none) =
      (if who = whoT then some ((leafT / 2) ^^^ 1, cw 1) else none) := by by_cases h : who = whoT <;> simp [h]
  have hmap0 : Option.map (fun tl => ((tl / 4) ^^^ 1, cw 0)) (if who = whoT then some leafT else none) =
      (if who = whoT then some ((leafT / 4) ^^^ 1, cw 0) else none) := by by_cases h : who = whoT <;> simp [h]
  have hflat : ftsMidOwnerM pos rowS who src (if who = whoT then some leafT else none) cw = (do
      let j2 ← (do
        let c (k : Nat) : Node := src.getD ((who * 8 + k) % W_FULL) 0
        let save2 := if who = whoT then some (leafT ^^^ 1, cw 2) else none
        let (e0, s2a) ← ftsMergePairM pos rowS 2 who 0 PHYS_MID_2 false save2 (c 0) (c 1)
        let (e1, s2b) ← ftsMergePairM pos rowS 2 who 1 PHYS_MID_2 false save2 (c 2) (c 3)
        let (e2, s2c) ← ftsMergePairM pos rowS 2 who 2 PHYS_MID_2 false save2 (c 4) (c 5)
        let (e3, s2d) ← ftsMergePairM pos rowS 2 who 3 PHYS_MID_2 false save2 (c 6) (c 7)
        pure (((e0, e1), (e2, e3)), ((s2a.or s2b).or s2c).or s2d))
      let j1 ← (do
        let save1 := if who = whoT then some ((leafT / 2) ^^^ 1, cw 1) else none
        let (e4, s1a) ← ftsMergePairM pos rowS 1 who 0 PHYS_MID_1 false save1 j2.1.1.1 j2.1.1.2
        let (e5, s1b) ← ftsMergePairM pos rowS 1 who 1 PHYS_MID_1 false save1 j2.1.2.1 j2.1.2.2
        pure ((e4, e5), s1a.or s1b))
      let (root, s0) ← ftsMergePairM pos rowS 0 who 0 PHYS_MID_0 (decide (rowS = 0))
        (if who = whoT then some ((leafT / 4) ^^^ 1, cw 0) else none) j1.1.1 j1.1.2
      pure (root, match j2.2, j1.2, s0 with
        | some n2, some n1, some n0 => some (n2, n1, n0)
        | _, _, _ => none)) := by
    unfold ftsMidOwnerM
    simp only [hmap2, hmap1, hmap0, bind_assoc, pure_bind]
    congr 1; funext ⟨e0, s2a⟩; congr 1; funext ⟨e1, s2b⟩; congr 1; funext ⟨e2, s2c⟩; congr 1; funext ⟨e3, s2d⟩
    congr 1; funext ⟨e4, s1a⟩; congr 1; funext ⟨e5, s1b⟩; congr 1; funext ⟨rt, s0⟩
    cases ((s2a.or s2b).or s2c).or s2d <;> cases s1a.or s1b <;> cases s0 <;> rfl
  rw [hflat]
  have hsubI : CodeAt signImage 0x1fc8#64 mdBlkWhoInit := md_code_sub (lo := 30) (len := 1) (by decide)
  have hstI : Steps signImage s 1 1 (mdSymWhoInit.res.st.toState s (mdSymWhoInit.res.pc.eval s)) :=
    Steps.of_eq (symRun_sound mdSymWhoInit hsubI s hpc trivial) rfl rfl
  set u0 := mdSymWhoInit.res.st.toState s (mdSymWhoInit.res.pc.eval s) with hu0
  have hu0pc : u0.pc = 0x1fcc#64 := by simp only [hu0, SymState.toState_pc, mdSymWhoInit.res, E.eval]
  have hregI : RegsPreserved tmPairClob s u0 := SymState.regsPreserved mdPresWhoInit s _
  have hmemI : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil mdNilWhoInit s _
  have hj2 := simRun_steps_then_cost hstI
    (mdJ2All_spec pos rowS whoT leafT who narrBase srcUseRcur cw src hpos hrow hwhoT hleafT (by omega) hnarr hcw0 hcw1 hcw2
      spM hspLo hspHi hspAl u0 hu0pc ((hregI .x2 (by decide)).trans hsp) ((hregI .x4 (by decide)).trans hx4)
      ((hregI .x8 (by decide)).trans hx8) ((hregI .x9 (by decide)).trans hx9)
      ((hregI .x18 (by decide)).trans hx18) ((hregI .x19 (by decide)).trans hx19)
      (by simp only [hu0, SymState.toState_getReg, mdSymWhoInit.res, RegFile.get, E.eval])
      ((hregI .x22 (by decide)).trans hx22) (by rw [hmemI]; exact hfr.2.1) (by rw [hmemI]; exact hfr.2.2.2.2)
      (fun k hk => ⟨bufSlotAt_of_frame (rs := []) (hsrc k hk).1 (fun a _ => hmemI a) (fun _ h => by cases h) (Nat.mod_lt _ (by decide)), (hsrc k hk).2⟩))
  refine (simRun_bind_cost hj2 (m₂ := 1902) (y₂ := 1992 + 45 * ORACLE_QUERY_RISCV_CYCLES) (b₂ := 45) (k₂ := 45)
    (Q := fun t (res : Node × Option (Node × Node × Node)) =>
      t.pc = (if who + 1 < wS then 0x1fc8#64 else 0x23dc#64) ∧
      t.getReg .x2 = spM ∧ t.getReg .x4 = BitVec.ofNat 64 pos ∧
      t.getReg .x8 = BitVec.ofNat 64 leafT ∧ t.getReg .x9 = BitVec.ofNat 64 whoT ∧
      t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x19 = BitVec.ofNat 64 (who + 1) ∧
      t.getReg .x22 = BitVec.ofNat 64 rowS ∧
      RegsPreserved tmClob s t ∧
      (if rowS = 0 then InMerkle res.1 else InChain res.1) ∧
      BufSlotAt t (rowBuf (!srcUseRcur)) who res.1 ∧
      (if who = whoT then
         ∃ n2 n1 n0, res.2 = some (n2, n1, n0) ∧
           InChain n2 ∧ InChain n1 ∧ InChain n0 ∧
           NarrSlotAt t narrBase n2 ∧ NarrSlotAt t (narrBase + 1) n1 ∧ NarrSlotAt t (narrBase + 2) n0
       else res.2 = none) ∧
      MemEqOutside
        (if who = whoT then
           [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1600),
            (0x2000 + 32 * narrBase, 0x2000 + 32 * (narrBase + 3)),
            ((rowBuf (!srcUseRcur)).toNat + 32 * who, (rowBuf (!srcUseRcur)).toNat + 32 * who + 32),
            (spM.toNat - 48, spM.toNat)]
         else [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1600),
               ((rowBuf (!srcUseRcur)).toNat + 32 * who, (rowBuf (!srcUseRcur)).toNat + 32 * who + 32)]) s t)
    fun u1 j2 ⟨hu1pc, hu1_2, hu1_4, hu1_8, hu1_9, hu1_18, hu1_19, hu1_22, hreg01,
        he0Ch, he1Ch, he2Ch, he3Ch, he0, he1, he2, he3, hsv2, hm01⟩ => by
    have hfr1 : MidFrameAt u1 spM rowS (rowBuf srcUseRcur) (rowBuf (!srcUseRcur)) wS narrBase :=
      midFrameAt_of_frame (midFrameAt_of_frame (rs := []) hfr (fun a _ => hmemI a) (by omega) (by unfold RODATA_LO at *; omega) (fun _ h => by cases h))
        hm01 (by omega) (by unfold RODATA_LO at *; omega)
        (fun r hr => by split_ifs at hr <;> (simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega))
    have hj1 := mdJ1All_spec pos rowS whoT leafT who narrBase cw j2.1.1.1 j2.1.1.2 j2.1.2.1 j2.1.2.2
      hpos hrow hwhoT hleafT (by omega) hnarr hcw0 hcw1 hcw2 he0Ch he1Ch he2Ch he3Ch
      spM hspLo hspHi hspAl u1 hu1pc hu1_2 hu1_4 hu1_8 hu1_9 (hu1_18.trans ((hregI .x18 (by decide)).trans hx18))
      hu1_19 hu1_22 hfr1.2.2.2.2 he0 he1 he2 he3
    refine (simRun_bind_cost hj1 (m₂ := 621) (y₂ := 651 + 15 * ORACLE_QUERY_RISCV_CYCLES) (b₂ := 15) (k₂ := 15)
      (Q := fun t (res : Node × Option (Node × Node × Node)) =>
        t.pc = (if who + 1 < wS then 0x1fc8#64 else 0x23dc#64) ∧
        t.getReg .x2 = spM ∧ t.getReg .x4 = BitVec.ofNat 64 pos ∧
        t.getReg .x8 = BitVec.ofNat 64 leafT ∧ t.getReg .x9 = BitVec.ofNat 64 whoT ∧
        t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x19 = BitVec.ofNat 64 (who + 1) ∧
        t.getReg .x22 = BitVec.ofNat 64 rowS ∧
        RegsPreserved tmClob s t ∧
        (if rowS = 0 then InMerkle res.1 else InChain res.1) ∧
        BufSlotAt t (rowBuf (!srcUseRcur)) who res.1 ∧
        (if who = whoT then
           ∃ n2 n1 n0, res.2 = some (n2, n1, n0) ∧
             InChain n2 ∧ InChain n1 ∧ InChain n0 ∧
             NarrSlotAt t narrBase n2 ∧ NarrSlotAt t (narrBase + 1) n1 ∧ NarrSlotAt t (narrBase + 2) n0
         else res.2 = none) ∧
        MemEqOutside
          (if who = whoT then
             [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1600),
              (0x2000 + 32 * narrBase, 0x2000 + 32 * (narrBase + 3)),
              ((rowBuf (!srcUseRcur)).toNat + 32 * who, (rowBuf (!srcUseRcur)).toNat + 32 * who + 32),
              (spM.toNat - 48, spM.toNat)]
           else [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1600),
                 ((rowBuf (!srcUseRcur)).toNat + 32 * who, (rowBuf (!srcUseRcur)).toNat + 32 * who + 32)]) s t)
      fun u2 j1 ⟨hu2pc, hu2_2, hu2_4, hu2_8, hu2_9, hu2_18, hu2_19, hu2_22, hreg12,
          he4Ch, he5Ch, he4, he5, hsv1, hm12⟩ => by
      have hfr2 : MidFrameAt u2 spM rowS (rowBuf srcUseRcur) (rowBuf (!srcUseRcur)) wS narrBase :=
        midFrameAt_of_frame hfr1 hm12 (by omega) (by unfold RODATA_LO at *; omega)
          (fun r hr => by split_ifs at hr <;> (simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega))
      have hj0 := mdJ0_spec pos rowS wS whoT leafT who narrBase (!srcUseRcur) cw j1.1.1 j1.1.2
        hpos hrow hwS hwhoT hleafT hwho hnarr hcw0 hcw1 hcw2 he4Ch he5Ch
        spM hspLo hspHi hspAl u2 hu2pc hu2_2 hu2_4 hu2_8 hu2_9
        (hu2_18.trans (hu1_18.trans ((hregI .x18 (by decide)).trans hx18))) hu2_19 hu2_22
        hfr2.2.2.1 hfr2.2.2.2.1 hfr2.2.2.2.2 he4 he5
      refine simRun_map_cost (f := fun r => (r.1, match j2.2, j1.2, r.2 with | some n2, some n1, some n0 => some (n2, n1, n0) | _, _, _ => none)) hj0 ?_
      exact fun t ⟨rt, s0⟩ ⟨htpc, ht2, ht4, ht8, ht9, ht18, ht19, ht22, hreg2t, hdom, hdst, hsv0, hm2t⟩ => by
        have hreg0t : RegsPreserved tmClob s t :=
          ((hregI.trans hreg01 (fun _ h => h) (fun _ h => h)).trans hreg12 (fun _ h => h) (fun _ h => h)).trans hreg2t
            (by unfold tmClob; decide) (fun _ h => h)
        have hsave : if who = whoT then
            ∃ n2 n1 n0, (match j2.2, j1.2, s0 with | some n2, some n1, some n0 => some (n2, n1, n0) | _, _, _ => none) = some (n2, n1, n0) ∧
              InChain n2 ∧ InChain n1 ∧ InChain n0 ∧
              NarrSlotAt t narrBase n2 ∧ NarrSlotAt t (narrBase + 1) n1 ∧ NarrSlotAt t (narrBase + 2) n0
          else (match j2.2, j1.2, s0 with | some n2, some n1, some n0 => some (n2, n1, n0) | _, _, _ => none) = none := by
          by_cases hw : who = whoT
          · simp only [hw, ↓reduceIte] at hsv2 hsv1 hsv0 hm12 hm2t ⊢
            obtain ⟨n2, hn2, hc2, hns2⟩ := hsv2
            obtain ⟨n1, hn1, hc1, hns1⟩ := hsv1
            obtain ⟨n0, hn0, hc0, hns0⟩ := hsv0
            have hns2' : NarrSlotAt u2 narrBase n2 := narrSlotAt_of_frame hns2 hm12
              (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega) (by omega)
            have hns2t : NarrSlotAt t narrBase n2 := narrSlotAt_of_frame hns2' hm2t
              (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl | rfl | rfl; right; omega; right; omega
                left; rw [rowBuf_toNat]; cases (!srcUseRcur) <;> simp <;> omega
                left; omega; left; omega) (by omega)
            have hns1t : NarrSlotAt t (narrBase + 1) n1 := narrSlotAt_of_frame hns1 hm2t
              (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl | rfl | rfl; right; omega; right; omega
                left; rw [rowBuf_toNat]; cases (!srcUseRcur) <;> simp <;> omega
                left; omega; left; omega) (by omega)
            exact ⟨n2, n1, n0, by simp [hn2, hn1, hn0], hc2, hc1, hc0, hns2t, hns1t, hns0⟩
          · simp only [hw, ↓reduceIte] at hsv2 hsv1 hsv0 ⊢
            simp [hsv2, hsv1, hsv0]
        have hm0t : MemEqOutside
            (if who = whoT then
               [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1600),
                (0x2000 + 32 * narrBase, 0x2000 + 32 * (narrBase + 3)),
                ((rowBuf (!srcUseRcur)).toNat + 32 * who, (rowBuf (!srcUseRcur)).toNat + 32 * who + 32),
                (spM.toNat - 48, spM.toNat)]
             else [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1600),
                   ((rowBuf (!srcUseRcur)).toNat + 32 * who, (rowBuf (!srcUseRcur)).toNat + 32 * who + 32)]) s t := by
          by_cases hw : who = whoT
          · simp only [eq_true hw, ↓reduceIte] at hm01 hm12 hm2t ⊢
            let R := [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1600),
              (0x2000 + 32 * narrBase, 0x2000 + 32 * (narrBase + 3)),
              ((rowBuf (!srcUseRcur)).toNat + 32 * who, (rowBuf (!srcUseRcur)).toNat + 32 * who + 32),
              (spM.toNat - 48, spM.toNat)]
            have m01 : MemEqOutside R u0 u1 := MemEqOutside.mono hm01 fun r hr => by
              rcases List.mem_cons.mp hr with rfl | h1; exact ⟨(0x1000, 0x1040), by simp [R], le_refl _, le_refl _⟩
              rcases List.mem_cons.mp h1 with rfl | h2; exact ⟨(0x1200, 0x1220), by simp [R], le_refl _, le_refl _⟩
              rcases List.mem_cons.mp h2 with rfl | h3; exact ⟨(0x1400, 0x1600), by simp [R], by omega, by omega⟩
              rcases List.mem_cons.mp h3 with rfl | h4; exact ⟨(0x2000 + 32 * narrBase, 0x2000 + 32 * (narrBase + 3)), by simp [R], by omega, by omega⟩
              rcases List.mem_singleton.mp h4 with rfl; exact ⟨(spM.toNat - 48, spM.toNat), by simp [R], le_refl _, le_refl _⟩
            have m12 : MemEqOutside R u1 u2 := MemEqOutside.mono hm12 fun r hr => by
              rcases List.mem_cons.mp hr with rfl | h1; exact ⟨(0x1000, 0x1040), by simp [R], le_refl _, le_refl _⟩
              rcases List.mem_cons.mp h1 with rfl | h2; exact ⟨(0x1200, 0x1220), by simp [R], le_refl _, le_refl _⟩
              rcases List.mem_cons.mp h2 with rfl | h3; exact ⟨(0x1400, 0x1600), by simp [R], by omega, by omega⟩
              rcases List.mem_cons.mp h3 with rfl | h4; exact ⟨(0x2000 + 32 * narrBase, 0x2000 + 32 * (narrBase + 3)), by simp [R], by omega, by omega⟩
              rcases List.mem_singleton.mp h4 with rfl; exact ⟨(spM.toNat - 48, spM.toNat), by simp [R], le_refl _, le_refl _⟩
            have m2t : MemEqOutside R u2 t := MemEqOutside.mono hm2t fun r hr => by
              rcases List.mem_cons.mp hr with rfl | h1; exact ⟨(0x1000, 0x1040), by simp [R], le_refl _, le_refl _⟩
              rcases List.mem_cons.mp h1 with rfl | h2; exact ⟨(0x1200, 0x1220), by simp [R], le_refl _, le_refl _⟩
              rcases List.mem_cons.mp h2 with rfl | h3; exact ⟨((rowBuf (!srcUseRcur)).toNat + 32 * who, (rowBuf (!srcUseRcur)).toNat + 32 * who + 32), by simp [R], le_refl _, le_refl _⟩
              rcases List.mem_cons.mp h3 with rfl | h4; exact ⟨(0x2000 + 32 * narrBase, 0x2000 + 32 * (narrBase + 3)), by simp [R], by omega, by omega⟩
              rcases List.mem_singleton.mp h4 with rfl; exact ⟨(spM.toNat - 48, spM.toNat), by simp [R], le_refl _, le_refl _⟩
            exact fun a ha => (m2t a ha).trans ((m12 a ha).trans ((m01 a ha).trans (hmemI a)))
          · simp only [eq_false hw, ↓reduceIte] at hm01 hm12 hm2t ⊢
            let R := [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1600),
              ((rowBuf (!srcUseRcur)).toNat + 32 * who, (rowBuf (!srcUseRcur)).toNat + 32 * who + 32)]
            have m01 : MemEqOutside R u0 u1 := MemEqOutside.mono hm01 fun r hr => by
              rcases List.mem_cons.mp hr with rfl | h1; exact ⟨(0x1000, 0x1040), by simp [R], le_refl _, le_refl _⟩
              rcases List.mem_cons.mp h1 with rfl | h2; exact ⟨(0x1200, 0x1220), by simp [R], le_refl _, le_refl _⟩
              rcases List.mem_singleton.mp h2 with rfl; exact ⟨(0x1400, 0x1600), by simp [R], by omega, by omega⟩
            have m12 : MemEqOutside R u1 u2 := MemEqOutside.mono hm12 fun r hr => by
              rcases List.mem_cons.mp hr with rfl | h1; exact ⟨(0x1000, 0x1040), by simp [R], le_refl _, le_refl _⟩
              rcases List.mem_cons.mp h1 with rfl | h2; exact ⟨(0x1200, 0x1220), by simp [R], le_refl _, le_refl _⟩
              rcases List.mem_singleton.mp h2 with rfl; exact ⟨(0x1400, 0x1600), by simp [R], by omega, by omega⟩
            have m2t : MemEqOutside R u2 t := MemEqOutside.mono hm2t fun r hr => by
              rcases List.mem_cons.mp hr with rfl | h1; exact ⟨(0x1000, 0x1040), by simp [R], le_refl _, le_refl _⟩
              rcases List.mem_cons.mp h1 with rfl | h2; exact ⟨(0x1200, 0x1220), by simp [R], le_refl _, le_refl _⟩
              rcases List.mem_singleton.mp h2 with rfl; exact ⟨((rowBuf (!srcUseRcur)).toNat + 32 * who, (rowBuf (!srcUseRcur)).toNat + 32 * who + 32), by simp [R], le_refl _, le_refl _⟩
            exact fun a ha => (m2t a ha).trans ((m12 a ha).trans ((m01 a ha).trans (hmemI a)))
        exact ⟨htpc, ht2, ht4, ht8, ht9, ht18.trans (hu2_18.trans (hu1_18.trans (hregI .x18 (by decide)))),
          ht19, ht22, hreg0t, hdom, hdst, hsave, hm0t⟩).conseq (le_refl _)
      fun t res c ⟨hp, hst, hcyc, hblk, hcal⟩ _ => ⟨hp, by omega, by omega, by omega, by omega⟩).conseq (le_refl _)
    fun t res c ⟨hp, hst, hcyc, hblk, hcal⟩ _ => ⟨hp, by omega, by omega, by omega, by omega⟩

/-- Full owner loop `who = 0 .. wS - 1` (`ftsMidRowGo`). -/
private theorem mdRowGo_spec
    (pos rowS wS whoT leafT narrBase : Nat) (srcUseRcur : Bool)
    (cw : Cw3) (src : List Node)
    (hpos : pos < 2 ^ 37) (hrow : rowS < 16) (hwS : wS ≤ 512) (hwhoT : whoT < wS) (hleafT : leafT < 8)
    (hnarr : narrBase + 3 ≤ 180) (hcw0 : cw 0 ≤ 7) (hcw1 : cw 1 ≤ 7) (hcw2 : cw 2 ≤ 7)
    (spM : Word) (hspLo : 0x10000 + 48 ≤ spM.toNat) (hspHi : spM.toNat + 48 ≤ RODATA_LO) (hspAl : spM.toNat % 8 = 0)
    (rem : Nat) (hrem : rem ≤ wS) (acc : List Node) (hlen : acc.length = wS - rem)
    (saved : Node × Node × Node) (s : MachineState)
    (hpc : s.pc = if rem = 0 then 0x23dc#64 else 0x1fc8#64)
    (hsp : s.getReg .x2 = spM) (hx4 : s.getReg .x4 = BitVec.ofNat 64 pos)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 leafT) (hx9 : s.getReg .x9 = BitVec.ofNat 64 whoT)
    (hx18 : s.getReg .x18 = (packCw3 cw).zeroExtend 64)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 (wS - rem))
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 rowS)
    (hfr : MidFrameAt s spM rowS (rowBuf srcUseRcur) (rowBuf (!srcUseRcur)) wS narrBase)
    (hsrc : ∀ i < 512, (∃ k < 8, ∃ who < wS, i = (who * 8 + k) % W_FULL) →
      BufSlotAt s (rowBuf srcUseRcur) i (src.getD i 0) ∧ InChain (src.getD i 0))
    (hacc : ∀ i < acc.length, BufSlotAt s (rowBuf (!srcUseRcur)) i (acc.reverse.getD i 0) ∧
      (if rowS = 0 then InMerkle (acc.reverse.getD i 0) else InChain (acc.reverse.getD i 0)))
    (hsav : whoT < wS - rem → InChain saved.1 ∧ InChain saved.2.1 ∧ InChain saved.2.2 ∧
      NarrSlotAt s narrBase saved.1 ∧ NarrSlotAt s (narrBase + 1) saved.2.1 ∧ NarrSlotAt s (narrBase + 2) saved.2.2) :
    SimRun signImage s (ftsMidRowGo pos rowS wS whoT leafT src cw rem acc saved) (rem * 4459)
      (fun t res c =>
        (t.pc = 0x23dc#64 ∧
         t.getReg .x2 = spM ∧ t.getReg .x4 = BitVec.ofNat 64 pos ∧ t.getReg .x22 = BitVec.ofNat 64 rowS ∧
         RegsPreserved tmClob s t ∧
         MidFrameAt t spM rowS (rowBuf srcUseRcur) (rowBuf (!srcUseRcur)) wS narrBase ∧
         res.1.length = wS ∧
         (∀ i < wS, BufSlotAt t (rowBuf (!srcUseRcur)) i (res.1.getD i 0) ∧
           (if rowS = 0 then InMerkle (res.1.getD i 0) else InChain (res.1.getD i 0))) ∧
         InChain res.2.1 ∧ InChain res.2.2.1 ∧ InChain res.2.2.2 ∧
         NarrSlotAt t narrBase res.2.1 ∧ NarrSlotAt t (narrBase + 1) res.2.2.1 ∧ NarrSlotAt t (narrBase + 2) res.2.2.2 ∧
         MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1600),
           (0x2000 + 32 * narrBase, 0x2000 + 32 * (narrBase + 3)),
           ((rowBuf (!srcUseRcur)).toNat, (rowBuf (!srcUseRcur)).toNat + 0x4000),
           (spM.toNat - 48, spM.toNat)] s t) ∧
        c.steps ≤ rem * 4459 ∧
        c.cycles ≤ rem * 4669 + (rem * 105) * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = rem * 105 ∧ c.calls = rem * 105) := by
  induction rem generalizing acc saved s with
  | zero =>
    simp only [↓reduceIte, Nat.sub_zero, Nat.zero_mul, Nat.add_zero] at hpc hlen hx19 hsav ⊢
    obtain ⟨hc2, hc1, hc0, hn2, hn1, hn0⟩ := hsav hwhoT
    refine (SimRun.of_steps_val (acc.reverse, saved) (Steps.refl s)).conseq (le_refl _) ?_
    rintro t res c ⟨rfl, rfl, rfl⟩ _
    exact ⟨⟨hpc, hsp, hx4, hx22, RegsPreserved.refl _ _, hfr, by simp [hlen],
      fun i hi => hacc i (by omega), hc2, hc1, hc0, hn2, hn1, hn0, fun _ _ => rfl⟩,
      le_refl _, le_refl _, rfl, rfl⟩
  | succ rem ih =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hpc
    set who := wS - (rem + 1) with hwhoDef
    have hwhoLt : who < wS := by omega
    have hwhoEq : wS - rem = who + 1 := by omega
    have howner := mdOwner_spec pos rowS wS whoT leafT who narrBase srcUseRcur cw src
      hpos hrow hwS (by omega) hleafT hwhoLt hnarr hcw0 hcw1 hcw2 spM hspLo hspHi hspAl
      s hpc hsp hx4 hx8 hx9 hx18 hx19 hx22 hfr
      (fun k hk => hsrc ((who * 8 + k) % W_FULL) (Nat.mod_lt _ (by decide)) ⟨k, hk, who, hwhoLt, rfl⟩)
    unfold ftsMidRowGo
    refine (simRun_bind_cost howner (m₂ := rem * 4459)
      (y₂ := rem * 4669 + (rem * 105) * ORACLE_QUERY_RISCV_CYCLES) (b₂ := rem * 105) (k₂ := rem * 105)
      (Q := fun t (res : List Node × (Node × Node × Node)) =>
        t.pc = 0x23dc#64 ∧ t.getReg .x2 = spM ∧ t.getReg .x4 = BitVec.ofNat 64 pos ∧
        t.getReg .x22 = BitVec.ofNat 64 rowS ∧ RegsPreserved tmClob s t ∧
        MidFrameAt t spM rowS (rowBuf srcUseRcur) (rowBuf (!srcUseRcur)) wS narrBase ∧
        res.1.length = wS ∧
        (∀ i < wS, BufSlotAt t (rowBuf (!srcUseRcur)) i (res.1.getD i 0) ∧
          (if rowS = 0 then InMerkle (res.1.getD i 0) else InChain (res.1.getD i 0))) ∧
        InChain res.2.1 ∧ InChain res.2.2.1 ∧ InChain res.2.2.2 ∧
        NarrSlotAt t narrBase res.2.1 ∧ NarrSlotAt t (narrBase + 1) res.2.2.1 ∧ NarrSlotAt t (narrBase + 2) res.2.2.2 ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1600),
          (0x2000 + 32 * narrBase, 0x2000 + 32 * (narrBase + 3)),
          ((rowBuf (!srcUseRcur)).toNat, (rowBuf (!srcUseRcur)).toNat + 0x4000),
          (spM.toNat - 48, spM.toNat)] s t)
      fun s' ⟨root, sv⟩ ⟨hs'pc, hs'2, hs'4, hs'8, hs'9, hs'18, hs'19, hs'22, hreg0, hdom, hdst, hsv, hmem0⟩ => by
        have hpc' : s'.pc = if rem = 0 then 0x23dc#64 else 0x1fc8#64 := by
          rw [hs'pc]; by_cases hr0 : rem = 0 <;> simp [hr0, show (who + 1 < wS) ↔ rem ≠ 0 by omega]
        have hm0coarse : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1600),
            (0x2000 + 32 * narrBase, 0x2000 + 32 * (narrBase + 3)),
            ((rowBuf (!srcUseRcur)).toNat, (rowBuf (!srcUseRcur)).toNat + 0x4000),
            (spM.toNat - 48, spM.toNat)] s s' := by
          by_cases hw : who = whoT
          · simp only [hw, ↓reduceIte] at hmem0
            exact MemEqOutside.mono hmem0 fun r hr => by
              rcases List.mem_cons.mp hr with rfl | h1; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
              rcases List.mem_cons.mp h1 with rfl | h2; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
              rcases List.mem_cons.mp h2 with rfl | h3; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
              rcases List.mem_cons.mp h3 with rfl | h4; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
              rcases List.mem_cons.mp h4 with rfl | h5; exact ⟨((rowBuf (!srcUseRcur)).toNat, (rowBuf (!srcUseRcur)).toNat + 0x4000), by simp, by omega, by omega⟩
              rcases List.mem_singleton.mp h5 with rfl; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
          · simp only [hw, ↓reduceIte] at hmem0
            exact MemEqOutside.mono hmem0 fun r hr => by
              rcases List.mem_cons.mp hr with rfl | h1; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
              rcases List.mem_cons.mp h1 with rfl | h2; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
              rcases List.mem_cons.mp h2 with rfl | h3; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
              rcases List.mem_singleton.mp h3 with rfl; exact ⟨((rowBuf (!srcUseRcur)).toNat, (rowBuf (!srcUseRcur)).toNat + 0x4000), by simp, by omega, by omega⟩
        have hfr' : MidFrameAt s' spM rowS (rowBuf srcUseRcur) (rowBuf (!srcUseRcur)) wS narrBase :=
          midFrameAt_of_frame hfr hm0coarse (by omega) (by unfold RODATA_LO at *; omega)
            (fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
              · right; omega
              · right; omega
              · right; omega
              · right; omega
              · right; rw [rowBuf_toNat]; cases (!srcUseRcur) <;> simp <;> omega
              · right; omega)
        have hsrc' : ∀ i < 512, (∃ k < 8, ∃ w < wS, i = (w * 8 + k) % W_FULL) →
            BufSlotAt s' (rowBuf srcUseRcur) i (src.getD i 0) ∧ InChain (src.getD i 0) := fun i hi hex => by
          refine ⟨bufSlotAt_of_frame (hsrc i hi hex).1 hm0coarse (fun r hr => ?_) hi, (hsrc i hi hex).2⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
          · right; rw [rowBuf_toNat]; cases srcUseRcur <;> simp <;> omega
          · right; rw [rowBuf_toNat]; cases srcUseRcur <;> simp <;> omega
          · right; rw [rowBuf_toNat]; cases srcUseRcur <;> simp <;> omega
          · right; rw [rowBuf_toNat]; cases srcUseRcur <;> simp <;> omega
          · rw [rowBuf_toNat, rowBuf_toNat]; cases srcUseRcur <;> simp <;> omega
          · left; rw [rowBuf_toNat]; cases srcUseRcur <;> simp <;> omega
        have hacc' : ∀ i < (root :: acc).length,
            BufSlotAt s' (rowBuf (!srcUseRcur)) i ((root :: acc).reverse.getD i 0) ∧
            (if rowS = 0 then InMerkle ((root :: acc).reverse.getD i 0) else InChain ((root :: acc).reverse.getD i 0)) := by
          intro i hi
          simp only [List.length_cons, List.reverse_cons] at hi ⊢
          by_cases hlt : i < acc.length
          · have hget : (acc.reverse ++ [root]).getD i 0 = acc.reverse.getD i 0 := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hlt])]
            rw [hget]
            refine ⟨bufSlotAt_of_frame (hacc i hlt).1 hmem0 (fun r hr => ?_) (by omega), (hacc i hlt).2⟩
            by_cases hw : who = whoT
            · simp only [hw, ↓reduceIte] at hr
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
              · right; rw [rowBuf_toNat]; cases (!srcUseRcur) <;> simp <;> omega
              · right; rw [rowBuf_toNat]; cases (!srcUseRcur) <;> simp <;> omega
              · right; rw [rowBuf_toNat]; cases (!srcUseRcur) <;> simp <;> omega
              · right; rw [rowBuf_toNat]; cases (!srcUseRcur) <;> simp <;> omega
              · left; omega
              · left; rw [rowBuf_toNat]; cases (!srcUseRcur) <;> simp <;> omega
            · simp only [hw, ↓reduceIte] at hr
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl
              · right; rw [rowBuf_toNat]; cases (!srcUseRcur) <;> simp <;> omega
              · right; rw [rowBuf_toNat]; cases (!srcUseRcur) <;> simp <;> omega
              · right; rw [rowBuf_toNat]; cases (!srcUseRcur) <;> simp <;> omega
              · left; omega
          · have hieq : i = who := by omega
            have hget : (acc.reverse ++ [root]).getD i 0 = root := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega),
                show i - acc.reverse.length = 0 by simp; omega]; rfl
            rw [hget, hieq]; exact ⟨hdst, hdom⟩
        set saved' := match sv with | some t => t | none => saved
        have hsav' : whoT < wS - rem → InChain saved'.1 ∧ InChain saved'.2.1 ∧ InChain saved'.2.2 ∧
            NarrSlotAt s' narrBase saved'.1 ∧ NarrSlotAt s' (narrBase + 1) saved'.2.1 ∧ NarrSlotAt s' (narrBase + 2) saved'.2.2 := by
          intro hlt'
          by_cases hw : who = whoT
          · simp only [hw, ↓reduceIte] at hsv
            obtain ⟨n2, n1, n0, hsvEq, hc2, hc1, hc0, hn2, hn1, hn0⟩ := hsv
            simp only [saved', hsvEq]; exact ⟨hc2, hc1, hc0, hn2, hn1, hn0⟩
          · simp only [hw, ↓reduceIte] at hsv hmem0
            simp only [saved', hsv]
            obtain ⟨hc2, hc1, hc0, hn2, hn1, hn0⟩ := hsav (by omega)
            have hnoN : ∀ sl, (sl = narrBase ∨ sl = narrBase + 1 ∨ sl = narrBase + 2) →
                ∀ r ∈ [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1600),
                  ((rowBuf (!srcUseRcur)).toNat + 32 * who, (rowBuf (!srcUseRcur)).toNat + 32 * who + 32)],
                0x2000 + 32 * sl + 32 ≤ r.1 ∨ r.2 ≤ 0x2000 + 32 * sl := by
              intro sl hsl r hr
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl
              · right; omega
              · right; omega
              · right; omega
              · left; rw [rowBuf_toNat]; cases (!srcUseRcur) <;> simp <;> omega
            exact ⟨hc2, hc1, hc0,
              narrSlotAt_of_frame hn2 hmem0 (hnoN narrBase (Or.inl rfl)) (by omega),
              narrSlotAt_of_frame hn1 hmem0 (hnoN (narrBase + 1) (Or.inr (Or.inl rfl))) (by omega),
              narrSlotAt_of_frame hn0 hmem0 (hnoN (narrBase + 2) (Or.inr (Or.inr rfl))) (by omega)⟩
        have htail := ih (by omega) (root :: acc) (by simp [hlen]; omega) saved' s' hpc' hs'2 hs'4 hs'8 hs'9
          (hs'18.trans hx18) (by rw [hwhoEq]; exact hs'19) hs'22 hfr' hsrc' hacc' hsav'
        exact htail.conseq (le_refl _) fun t res c ⟨⟨hpcT, h2T, h4T, h22T, hregT, hfrT, hlenT, hdstT,
            hc2T, hc1T, hc0T, hn2T, hn1T, hn0T, hmemT⟩, hstT, hcycT, hblkT, hcalT⟩ _ =>
          ⟨⟨hpcT, h2T, h4T, h22T, hreg0.trans hregT (fun _ h => h) (fun _ h => h), hfrT, hlenT, hdstT,
            hc2T, hc1T, hc0T, hn2T, hn1T, hn0T, fun a ha => (hmemT a ha).trans (hm0coarse a ha)⟩,
           hstT, hcycT, hblkT, hcalT⟩).conseq
      (by omega) fun t res c ⟨hp, hst, hcyc, hblk, hcal⟩ _ => by
        have h0 : (rem + 1) * 4459 = 4459 + rem * 4459 := by rw [Nat.add_mul, Nat.one_mul]; omega
        have h1 : (rem + 1) * 4669 = 4669 + rem * 4669 := by rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : ((rem + 1) * 105) * ORACLE_QUERY_RISCV_CYCLES =
            105 * ORACLE_QUERY_RISCV_CYCLES + (rem * 105) * ORACLE_QUERY_RISCV_CYCLES := by
          rw [Nat.add_mul rem 1 105, Nat.one_mul, Nat.add_mul]; omega
        have h3 : (rem + 1) * 105 = 105 + rem * 105 := by rw [Nat.add_mul, Nat.one_mul]; omega
        exact ⟨hp, by omega, by omega, by omega, by omega⟩

def mdRemOwners : Nat → Nat
  | 0 => 0
  | rem + 1 => ftsRowWidth rem + mdRemOwners rem

private theorem mdRemOwners_16 : mdRemOwners 16 = 7240 := rfl

private theorem bv_slt_ofNat_zero_false {n : Nat} (hn : n < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 n) 0#64 = false := by
  simp only [BitVec.slt, BitVec.toInt_zero, decide_eq_false_iff_not, not_lt]
  rw [BitVec.toInt, bv_ofNat_toNat_of_lt (by omega)]
  split_ifs <;> omega

/-- Inductive spec over `rem` remaining middle rows (`s = rem - 1` down to `0`). -/
private theorem mdRowsGo_spec
    (pos path53 : Nat) (midRanks : Fin R_MID → Fin N_MID)
    (hpos : pos < 2 ^ 37) (hpath : path53 < 2 ^ 53)
    (spM : Word) (hspLo : 0x10000 + 48 ≤ spM.toNat) (hspHi : spM.toNat + 48 ≤ RODATA_LO) (hspAl : spM.toNat % 8 = 0)
    (rem : Nat) (hrem : rem ≤ R_MID)
    (src saved : List Node)
    (hsrcLen : src.length = if rem = 0 then 8 else if rem = 1 then 64 else W_FULL)
    (hsavLen : saved.length = 3 * (R_MID - rem))
    (s : MachineState)
    (hpc : s.pc = if rem = 0 then 0x2404#64 else 0x1f74#64)
    (hsp : s.getReg .x2 = spM) (hx4 : s.getReg .x4 = BitVec.ofNat 64 pos)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 (path53 / 2 ^ (2 + 3 * (R_MID - rem))))
    (hro : RoDataAt s)
    (hmidRk : ∀ r : Fin R_MID, s.getByte (ADDR_RANKS + BitVec.ofNat 64 r.val) = BitVec.ofNat 8 (midRanks r).val)
    (hfr0 : rem > 0 → s.getMem spM = BitVec.ofNat 64 (rem - 1))
    (hfr8 : s.getMem (spM + 8#64) = rowBuf (decide (rem % 2 = 0)))
    (hfr16 : s.getMem (spM + 16#64) = rowBuf (decide (rem % 2 = 1)))
    (hfr32 : s.getMem (spM + 32#64) = BitVec.ofNat 64 (7 + 3 * (R_MID - rem)))
    (hsrc : ∀ i < src.length, BufSlotAt s (rowBuf (decide (rem % 2 = 0))) i (src.getD i 0) ∧
      (if rem = 0 then InMerkle (src.getD i 0) else InChain (src.getD i 0)))
    (hsav : ∀ i < saved.length, NarrSlotAt s (7 + i) (saved.getD i 0) ∧ InChain (saved.getD i 0)) :
    SimRun signImage s (ftsMidRowsLocalGo pos path53 midRanks rem src saved)
      (mdRemOwners rem * 4459 + rem * 31)
      (fun t res c =>
        (t.pc = 0x2404#64 ∧
         t.getReg .x2 = spM ∧ t.getReg .x4 = BitVec.ofNat 64 pos ∧
         t.getReg .x23 = BitVec.ofNat 64 (path53 / 2 ^ 50) ∧
         RegsPreserved mdRowClob s t ∧
         res.1.length = 8 ∧
         (∀ i < 8, RcurSlotAt t i (res.1.getD i 0) ∧ InMerkle (res.1.getD i 0)) ∧
         res.2.length = 48 ∧
         (∀ i < 48, NarrSlotAt t (7 + i) (res.2.getD i 0) ∧ InChain (res.2.getD i 0)) ∧
         MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1600),
           (0x20E0, 0x26E0), (0x8000, 0x10000), (spM.toNat - 48, spM.toNat + 48)] s t) ∧
        c.steps ≤ mdRemOwners rem * 4459 + rem * 31 ∧
        c.cycles ≤ mdRemOwners rem * 4669 + rem * 31 + (mdRemOwners rem * 105) * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = mdRemOwners rem * 105 ∧ c.calls = mdRemOwners rem * 105) := by
  induction rem generalizing src saved s with
  | zero =>
    simp only [↓reduceIte, Nat.sub_zero, mdRemOwners, Nat.zero_mul, Nat.add_zero] at hpc hsrcLen hsavLen hx23 hsrc hsav ⊢
    refine (SimRun.of_steps_val (src, saved) (Steps.refl s)).conseq (le_refl _) ?_
    rintro t res c ⟨rfl, rfl, rfl⟩ _
    refine ⟨⟨hpc, hsp, hx4, by simpa [R_MID] using hx23, RegsPreserved.refl _ _, hsrcLen,
      fun i hi => by
        have h := hsrc i (by omega)
        simp only [show (0 % 2 = 0) = True from eq_true (by decide), decide_true] at h
        simpa [RcurSlotAt, BufSlotAt, bufAddr_rcur i (by omega)] using h,
      by simpa [R_MID] using hsavLen, fun i hi => hsav i (by unfold R_MID at hsavLen; omega), fun _ _ => rfl⟩,
      le_refl _, le_refl _, rfl, rfl⟩
  | succ rem ih =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hpc hsrcLen hsrc
    set rowS := rem with hrowSDef
    have hrowLt : rowS < R_MID := by omega
    have hrow16 : rowS < 16 := hrowLt
    have hwS : ftsRowWidth rowS ≤ 512 := by
      rcases rem with _ | _ | k
      · decide
      · decide
      · exact le_refl 512
    have hcurPLt : path53 / 2 ^ (2 + 3 * (15 - rowS)) < 2 ^ (51 - 3 * (15 - rowS)) := by
      have hpow : 2 ^ 53 = 2 ^ (51 - 3 * (15 - rowS)) * 2 ^ (2 + 3 * (15 - rowS)) := by
        rw [← Nat.pow_add]; congr 1; unfold R_MID at hrowLt; omega
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]; omega
    have hcurP64 : path53 / 2 ^ (2 + 3 * (15 - rowS)) < 2 ^ 64 := lt_trans hcurPLt (Nat.pow_lt_pow_right (by decide) (by omega))
    have hwhoTLt : (ftsMidStep path53 rowS).2 < ftsRowWidth rowS := by
      unfold ftsMidStep
      rcases rowS with _ | _ | k
      · simp only [ftsRowWidth, W_FULL]
        have : path53 / 2 ^ (2 + 3 * 15) < 64 := by
          have : 2 ^ 53 = 64 * 2 ^ (2 + 3 * 15) := by decide
          rw [Nat.div_lt_iff_lt_mul (by decide)]; omega
        omega
      · simp only [ftsRowWidth, W_FULL]
        have : path53 / 2 ^ (2 + 3 * 14) < 512 := by
          have : 2 ^ 53 = 512 * 2 ^ (2 + 3 * 14) := by decide
          rw [Nat.div_lt_iff_lt_mul (by decide)]; omega
        omega
      · simp only [ftsRowWidth, W_FULL]; exact Nat.mod_lt _ (by decide)
    set srcB := decide ((rem + 1) % 2 = 0) with hsrcBDef
    have hdstB : decide ((rem + 1) % 2 = 1) = !srcB := by
      rcases show rem % 2 = 0 ∨ rem % 2 = 1 by omega with h | h <;> simp [srcB, Nat.add_mod, h]
    have hnextSrcB : decide (rem % 2 = 0) = !srcB := by
      rcases show rem % 2 = 0 ∨ rem % 2 = 1 by omega with h | h <;> simp [srcB, Nat.add_mod, h]
    have hnextDstB : decide (rem % 2 = 1) = srcB := by
      rcases show rem % 2 = 0 ∨ rem % 2 = 1 by omega with h | h <;> simp [srcB, Nat.add_mod, h]
    set narrBase := 7 + 3 * (15 - rowS) with hnarrDef
    have hnarrEq : 7 + 3 * (R_MID - (rem + 1)) = narrBase := by unfold R_MID; omega
    have hnarrBd : narrBase + 3 ≤ 180 := by unfold R_MID at hrowLt; omega
    -- Step A: Row prologue (`mdSymRowLd` + optional S1/S0 + `mdSymRowSetup1` + `mdSymRowSetup2`)
    have hfr0' : s.getMem spM = BitVec.ofNat 64 rowS := by simpa using hfr0 (by omega)
    have hsubLd : CodeAt signImage 0x1f74#64 mdBlkRowLd := md_code_sub (lo := 9) (len := 4) (by decide)
    have hoblLd : mdSymRowLd.res.obligs s := by
      have hv0 := bv_spM_off_valid spM 0 hspHi hspAl (by decide) (by decide)
      simp only [Result.obligs, mdSymRowLd.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp, BitVec.add_zero]
      simpa [BitVec.add_zero] using hv0
    have hstLd : Steps signImage s 4 4 (mdSymRowLd.res.st.toState s (mdSymRowLd.res.pc.eval s)) :=
      Steps.of_eq (symRun_sound mdSymRowLd hsubLd s hpc hoblLd) rfl rfl
    set uA := mdSymRowLd.res.st.toState s (mdSymRowLd.res.pc.eval s) with huA
    have hregLd : RegsPreserved [.x5, .x6, .x22] s uA := SymState.regsPreserved mdPresRowLd s _
    have hmemLd : ∀ a, uA.getMem a = s.getMem a := SymState.memEq_of_nil mdNilRowLd s _
    have huA22 : uA.getReg .x22 = BitVec.ofNat 64 rowS := by
      simp only [huA, SymState.toState_getReg, mdSymRowLd.res, RegFile.get, E.eval, hsp, hfr0']
    have hWS : ∃ uB : MachineState, ∃ kW : Nat, kW ≤ 7 ∧ Steps signImage s kW kW uB ∧
        uB.pc = 0x1f90#64 ∧ uB.getReg .x5 = BitVec.ofNat 64 (ftsRowWidth rowS) ∧
        uB.getReg .x22 = BitVec.ofNat 64 rowS ∧ RegsPreserved [.x5, .x6, .x22] s uB ∧ ∀ a, uB.getMem a = s.getMem a := by
      by_cases hgt1 : 1 < rowS
      · have huApc : uA.pc = 0x1f90#64 := by
          simp only [huA, SymState.toState_pc, mdSymRowLd.res, E.eval, CmpOp.eval, hsp, hfr0',
            show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ult_nat_iff (a := 1) (b := rowS) (by decide) (by omega),
            decide_eq_true_eq, hgt1, ↓reduceIte]
        have huA5 : uA.getReg .x5 = BitVec.ofNat 64 (ftsRowWidth rowS) := by
          have hfw : ftsRowWidth rowS = 512 := by
            rcases rem with _ | _ | k; · simp [rowS] at hgt1
            · simp [rowS] at hgt1
            · rfl
          rw [hfw]; simp only [huA, SymState.toState_getReg, mdSymRowLd.res, RegFile.get, E.eval]
        exact ⟨uA, 4, by decide, hstLd, huApc, huA5, huA22, hregLd, hmemLd⟩
      · have huApc : uA.pc = 0x1f84#64 := by
          simp only [huA, SymState.toState_pc, mdSymRowLd.res, E.eval, CmpOp.eval, hsp, hfr0',
            show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ult_nat_iff (a := 1) (b := rowS) (by decide) (by omega),
            decide_eq_true_eq, hgt1, ↓reduceIte]
        have hsubS1 : CodeAt signImage 0x1f84#64 mdBlkRowS1 := md_code_sub (lo := 13) (len := 2) (by decide)
        have hstS1 : Steps signImage uA 2 2 (mdSymRowS1.res.st.toState uA (mdSymRowS1.res.pc.eval uA)) :=
          Steps.of_eq (symRun_sound mdSymRowS1 hsubS1 uA huApc trivial) rfl rfl
        set uS1 := mdSymRowS1.res.st.toState uA (mdSymRowS1.res.pc.eval uA) with huS1
        have hregS1 : RegsPreserved [.x5, .x6, .x22] uA uS1 := SymState.regsPreserved mdPresRowS1 uA _
        have hmemS1 : ∀ a, uS1.getMem a = uA.getMem a := SymState.memEq_of_nil mdNilRowS1 uA _
        by_cases hr1 : rowS = 1
        · subst hr1
          have huS1pc : uS1.pc = 0x1f90#64 := by
            simp only [huS1, SymState.toState_pc, mdSymRowS1.res, E.eval, CmpOp.eval, huA22]; decide
          exact ⟨uS1, 6, by decide, Steps.of_eq (hstLd.trans hstS1) rfl rfl, huS1pc,
            by simp only [huS1, SymState.toState_getReg, mdSymRowS1.res, RegFile.get, E.eval, ftsRowWidth]; rfl,
            by simp only [huS1, SymState.toState_getReg, mdSymRowS1.res, RegFile.get, E.eval, huA22],
            hregLd.trans hregS1 (fun _ h => h) (fun _ h => h), fun a => (hmemS1 a).trans (hmemLd a)⟩
        · have hr0 : rowS = 0 := by omega
          subst hr0
          have huS1pc : uS1.pc = 0x1f8c#64 := by
            simp only [huS1, SymState.toState_pc, mdSymRowS1.res, E.eval, CmpOp.eval, huA22]; decide
          have hsubS0 : CodeAt signImage 0x1f8c#64 mdBlkRowS0 := md_code_sub (lo := 15) (len := 1) (by decide)
          have hstS0 : Steps signImage uS1 1 1 (mdSymRowS0.res.st.toState uS1 (mdSymRowS0.res.pc.eval uS1)) :=
            Steps.of_eq (symRun_sound mdSymRowS0 hsubS0 uS1 huS1pc trivial) rfl rfl
          set uS0 := mdSymRowS0.res.st.toState uS1 (mdSymRowS0.res.pc.eval uS1) with huS0
          exact ⟨uS0, 7, by decide, Steps.of_eq ((hstLd.trans hstS1).trans hstS0) rfl rfl,
            by simp only [huS0, SymState.toState_pc, mdSymRowS0.res, E.eval],
            by simp only [huS0, SymState.toState_getReg, mdSymRowS0.res, RegFile.get, E.eval, ftsRowWidth]; rfl,
            by simp only [huS0, SymState.toState_getReg, mdSymRowS0.res, RegFile.get, E.eval,
                 huS1, mdSymRowS1.res, huA22],
            (hregLd.trans hregS1 (fun _ h => h) (fun _ h => h)).trans (SymState.regsPreserved mdPresRowS0 uS1 _) (fun _ h => h) (fun _ h => h),
            fun a => (SymState.memEq_of_nil mdNilRowS0 uS1 _ a).trans ((hmemS1 a).trans (hmemLd a))⟩
    obtain ⟨uB, kW, hkW, hstB, huBpc, huB5, huB22, hregB, hmemB⟩ := hWS
    -- `mdSymRowSetup1`: store `wS` at `24(spM)`, extract `leafT`, `whoT`, `x23'`, load rank byte
    have huB2 : uB.getReg .x2 = spM := (hregB .x2 (by decide)).trans hsp
    have huB23 : uB.getReg .x23 = BitVec.ofNat 64 (path53 / 2 ^ (2 + 3 * (15 - rowS))) := by
      have := (hregB .x23 (by decide)).trans hx23
      rwa [show R_MID - (rem + 1) = 15 - rowS by unfold R_MID; omega] at this
    have hrkAddr : (0x1280#64 : Word) + BitVec.ofNat 64 rowS = ADDR_RANKS + BitVec.ofNat 64 rowS := rfl
    have hrkVal : accessValid (ADDR_RANKS + BitVec.ofNat 64 rowS) 1 = true := by
      refine accessValid_of_nat _ 1 ?_ (by omega)
      rw [BitVec.toNat_add, show ADDR_RANKS.toNat = 0x1280 from rfl, bv_ofNat_toNat_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    have hsubS1a : CodeAt signImage 0x1f90#64 mdBlkRowSetup1a := md_code_sub (lo := 16) (len := 1) (by decide)
    have hoblS1a : mdSymRowSetup1a.res.obligs uB := by
      have hv24 := bv_spM_off_valid spM 24 hspHi hspAl (by decide) (by decide)
      simp only [Result.obligs, mdSymRowSetup1a.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, huB2, hv24]
    have hstSetup1a : Steps signImage uB 1 1 (mdSymRowSetup1a.res.st.toState uB (mdSymRowSetup1a.res.pc.eval uB)) :=
      Steps.of_eq (symRun_sound mdSymRowSetup1a hsubS1a uB huBpc hoblS1a) rfl rfl
    set uBa := mdSymRowSetup1a.res.st.toState uB (mdSymRowSetup1a.res.pc.eval uB) with huBa
    have huBapc : uBa.pc = 0x1f94#64 := by simp only [huBa, SymState.toState_pc, mdSymRowSetup1a.res, E.eval]
    have hregBBa : RegsPreserved [] uB uBa := SymState.regsPreserved mdPresRowSetup1a uB _
    have hmemBBa : MemEqOutside [(spM.toNat + 24, spM.toNat + 32)] uB uBa :=
      SymState.memEqOutside _ _ (by
        intro kv hkv addr had
        have hdisj := had (spM.toNat + 24, spM.toNat + 32) List.mem_cons_self
        simp only [mdSymRowSetup1a.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; simp only [Addr.eval, E.eval, huB2]; intro heq
        have h := congrArg BitVec.toNat heq
        rw [BitVec.toNat_add, show (24#64 : Word).toNat = 24 from rfl, Nat.mod_eq_of_lt (by unfold RODATA_LO at *; omega)] at h; omega)
    have huBa22 : uBa.getReg .x22 = BitVec.ofNat 64 rowS := (hregBBa .x22 (by decide)).trans huB22
    have huBa23 : uBa.getReg .x23 = BitVec.ofNat 64 (path53 / 2 ^ (2 + 3 * (15 - rowS))) := (hregBBa .x23 (by decide)).trans huB23
    have hsubS1b : CodeAt signImage 0x1f94#64 mdBlkRowSetup1b := md_code_sub (lo := 17) (len := 6) (by decide)
    have hstSetup1b : Steps signImage uBa 6 6 (mdSymRowSetup1b.res.st.toState uBa (mdSymRowSetup1b.res.pc.eval uBa)) :=
      Steps.of_eq (symRun_sound mdSymRowSetup1b hsubS1b uBa huBapc trivial) rfl rfl
    set uBb := mdSymRowSetup1b.res.st.toState uBa (mdSymRowSetup1b.res.pc.eval uBa) with huBb
    have huBbpc : uBb.pc = 0x1fac#64 := by simp only [huBb, SymState.toState_pc, mdSymRowSetup1b.res, E.eval]
    have hregBaBb : RegsPreserved mdRowClob uBa uBb := SymState.regsPreserved mdPresRowSetup1b uBa _
    have hmemBaBb : ∀ a, uBb.getMem a = uBa.getMem a := SymState.memEq_of_nil mdNilRowSetup1b uBa _
    have huBb5 : uBb.getReg .x5 = ADDR_RANKS + BitVec.ofNat 64 rowS := by
      simp only [huBb, SymState.toState_getReg, mdSymRowSetup1b.res, RegFile.get, E.eval, BinOp.eval, huBa22, show (0x1280#64 : Word) = ADDR_RANKS from rfl]
      exact BitVec.add_comm _ _
    -- Step 23 (`0x1fac`): `lbu x5, 0(x5)` directly via `Steps.of_lbu` (no `align8` obligation!)
    have hfLbu : fetch signImage uBb = some (.base (.LBU .x5 .x5 0#12)) := by
      have hsub := md_code_sub (lo := 23) (len := 1) (by decide)
      rw [CodeAt.fetch_at hsub 0 0x0002c283#32 rfl uBb (by simpa [BitVec.add_zero] using huBbpc)]; rfl
    have hvLbu : accessValid (uBb.getReg .x5 + signExtend12 0#12) 1 = true := by
      rw [huBb5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]; exact hrkVal
    set uC := (uBb.setReg .x5 ((uBb.getByte (uBb.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (uBb.pc + 4#64) with huC
    have hstLbu : Steps signImage uBb 1 1 uC := Steps.of_lbu hfLbu hvLbu
    have hstSetup1 : Steps signImage uB 8 8 uC := Steps.of_eq ((hstSetup1a.trans hstSetup1b).trans hstLbu) rfl rfl
    have huCpc : uC.pc = 0x1fb0#64 := by rw [huC]; change uBb.pc + 4#64 = 0x1fb0#64; rw [huBbpc]; decide
    have hregBbC : RegsPreserved [.x5] uBb uC := fun r hr => by
      rw [huC, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro h; exact hr (by simp [h]))]
    have hmemBbC : ∀ a, uC.getMem a = uBb.getMem a := fun a => by
      rw [huC, MachineState.getMem_setPC, MachineState.getMem_setReg]
    have hmemBaC : ∀ a, uC.getMem a = uBa.getMem a := fun a => (hmemBbC a).trans (hmemBaBb a)
    have hregBC : RegsPreserved mdRowClob uB uC :=
      ((hregBBa.mono (fun _ h => by cases h)).trans hregBaBb (fun _ h => h) (fun _ h => h)).trans
        (hregBbC.mono (by unfold mdRowClob; decide)) (fun _ h => h) (fun _ h => h)
    have hmemBC : MemEqOutside [(spM.toNat + 24, spM.toNat + 32)] uB uC :=
      fun a ha => (hmemBaC a).trans (hmemBBa a ha)
    set rk := midRanks ⟨rowS, hrowLt⟩ with hrkDef
    have huC5 : uC.getReg .x5 = BitVec.ofNat 64 rk.val := by
      have hgb : uBb.getByte (ADDR_RANKS + BitVec.ofNat 64 rowS) = BitVec.ofNat 8 rk.val := by
        unfold MachineState.getByte
        have h1 : (alignToDword (ADDR_RANKS + BitVec.ofNat 64 rowS)).toNat ≤ 0x1280 + rowS := by
          have ha : (ADDR_RANKS + BitVec.ofNat 64 rowS).toNat = 0x1280 + rowS := by
            rw [BitVec.toNat_add, show ADDR_RANKS.toNat = 0x1280 from rfl, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [alignToDword_toNat, ha]; omega
        rw [hmemBaBb, hmemBBa _ (fun r hr => by simp at hr; subst hr; left; omega), hmemB]
        exact hmidRk ⟨rowS, hrowLt⟩
      rw [huC, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
        huBb5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, hgb]
      apply BitVec.eq_of_toNat_eq
      change (BitVec.setWidth 64 (BitVec.ofNat 8 rk.val)).toNat = (BitVec.ofNat 64 rk.val).toNat
      have hrkLt : rk.val < N_MID := rk.isLt
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold N_MID at hrkLt; omega), Nat.mod_eq_of_lt (by unfold N_MID at hrkLt; omega),
        Nat.mod_eq_of_lt (by unfold N_MID at hrkLt; omega)]
    -- `mdSymRowSetup2a` (4) + `Steps.of_lwu` (1) + `mdSymRowSetup2b` (1)
    have hroC : RoDataAt uC := fun off hoff => by
      unfold MachineState.getByte
      have h1 : (alignToDword (RODATA_BASE + BitVec.ofNat 64 off)).toNat ≥ RODATA_LO := by
        rw [alignToDword_toNat, roData_addr_toNat off hoff]; unfold RODATA_LO; omega
      rw [hmemBC _ (fun r hr => by simp at hr; subst hr; right; omega), hmemB]; exact hro off hoff
    have hcbAddr : (BitVec.ofNat 64 rk.val <<< 2) + 0xfffd70#64 = RODATA_BASE + BitVec.ofNat 64 (4 * rk.val) := by
      have hrkLt : rk.val < N_MID := rk.isLt
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by unfold N_MID at hrkLt; omega),
        show (0xfffd70#64 : Word).toNat = RODATA_LO from rfl, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by unfold N_MID at hrkLt; omega : rk.val * 2 ^ 2 < 2 ^ 64),
        Nat.mod_eq_of_lt (by unfold RODATA_LO N_MID at *; omega),
        roData_addr_toNat (4 * rk.val) (by unfold RODATA_LEN N_MID at *; omega)]; unfold RODATA_LO at *; omega
    have hsubS2a : CodeAt signImage 0x1fb0#64 mdBlkRowSetup2a := md_code_sub (lo := 24) (len := 4) (by decide)
    have hstSetup2a : Steps signImage uC 4 4 (mdSymRowSetup2a.res.st.toState uC (mdSymRowSetup2a.res.pc.eval uC)) :=
      Steps.of_eq (symRun_sound mdSymRowSetup2a hsubS2a uC huCpc trivial) rfl rfl
    set uCa := mdSymRowSetup2a.res.st.toState uC (mdSymRowSetup2a.res.pc.eval uC) with huCa
    have huCapc : uCa.pc = 0x1fc0#64 := by simp only [huCa, SymState.toState_pc, mdSymRowSetup2a.res, E.eval]
    have hregCCa : RegsPreserved [.x5, .x6] uC uCa := SymState.regsPreserved mdPresRowSetup2a uC _
    have hmemCCa : ∀ a, uCa.getMem a = uC.getMem a := SymState.memEq_of_nil mdNilRowSetup2a uC _
    have huCa5 : uCa.getReg .x5 = RODATA_BASE + BitVec.ofNat 64 (4 * rk.val) := by
      simp only [huCa, SymState.toState_getReg, mdSymRowSetup2a.res, RegFile.get, E.eval, BinOp.eval,
        huC5, show (2#64 : Word).toNat % 64 = 2 from rfl, hcbAddr]
    have hfLwu : fetch signImage uCa = some (.base (.LWU .x18 .x5 0#12)) := by
      have hsub := md_code_sub (lo := 28) (len := 1) (by decide)
      rw [CodeAt.fetch_at hsub 0 0x0002e903#32 rfl uCa (by simpa [BitVec.add_zero] using huCapc)]; rfl
    have hvLwu : accessValid (uCa.getReg .x5 + signExtend12 0#12) 4 = true := by
      have hrkLt : rk.val < N_MID := rk.isLt
      rw [huCa5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      have hto := roData_addr_toNat (4 * rk.val) (by unfold RODATA_LEN N_MID at *; omega)
      exact accessValid_of_nat _ 4 (by rw [hto]; unfold RODATA_LO N_MID MEMORY_BYTES at *; omega) (by rw [hto]; unfold RODATA_LO; omega)
    set uCb := (uCa.setReg .x18 ((uCa.getWord32 (uCa.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (uCa.pc + 4#64) with huCb
    have hstLwu : Steps signImage uCa 1 1 uCb := Steps.of_lwu hfLwu hvLwu
    have huCbpc : uCb.pc = 0x1fc4#64 := by rw [huCb]; change uCa.pc + 4#64 = 0x1fc4#64; rw [huCapc]; decide
    have hregCaCb : RegsPreserved [.x18] uCa uCb := fun r hr => by
      rw [huCb, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro h; exact hr (by simp [h]))]
    have hmemCaCb : ∀ a, uCb.getMem a = uCa.getMem a := fun a => by
      rw [huCb, MachineState.getMem_setPC, MachineState.getMem_setReg]
    have hsubS2b : CodeAt signImage 0x1fc4#64 mdBlkRowSetup2b := md_code_sub (lo := 29) (len := 1) (by decide)
    have hstSetup2b : Steps signImage uCb 1 1 (mdSymRowSetup2b.res.st.toState uCb (mdSymRowSetup2b.res.pc.eval uCb)) :=
      Steps.of_eq (symRun_sound mdSymRowSetup2b hsubS2b uCb huCbpc trivial) rfl rfl
    have hstSetup2 : Steps signImage uC 6 6 (mdSymRowSetup2b.res.st.toState uCb (mdSymRowSetup2b.res.pc.eval uCb)) :=
      Steps.of_eq ((hstSetup2a.trans hstLwu).trans hstSetup2b) rfl rfl
    set uD := mdSymRowSetup2b.res.st.toState uCb (mdSymRowSetup2b.res.pc.eval uCb) with huD
    have huDpc : uD.pc = 0x1fc8#64 := by simp only [huD, SymState.toState_pc, mdSymRowSetup2b.res, E.eval]
    have hregCbD : RegsPreserved [.x19] uCb uD := SymState.regsPreserved mdPresRowSetup2b uCb _
    have hmemCbD : ∀ a, uD.getMem a = uCb.getMem a := SymState.memEq_of_nil mdNilRowSetup2b uCb _
    have hregCD : RegsPreserved mdRowClob uC uD :=
      ((hregCCa.mono (by unfold mdRowClob; decide)).trans (hregCaCb.mono (by unfold mdRowClob; decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregCbD.mono (by unfold mdRowClob; decide)) (fun _ h => h) (fun _ h => h)
    have hmemCD : ∀ a, uD.getMem a = uC.getMem a := fun a => (hmemCbD a).trans ((hmemCaCb a).trans (hmemCCa a))
    have hreg0D : RegsPreserved mdRowClob s uD :=
      ((hregB.mono (by unfold mdRowClob; decide)).trans hregBC (fun _ h => h) (fun _ h => h)).trans hregCD (fun _ h => h) (fun _ h => h)
    have hmem0D : MemEqOutside [(spM.toNat + 24, spM.toNat + 32)] s uD :=
      fun a ha => by rw [hmemCD a, hmemBC a ha, hmemB a]
    have hst0D : Steps signImage s (kW + 14) (kW + 14) uD :=
      Steps.of_eq ((hstB.trans hstSetup1).trans hstSetup2) (by omega) (by omega)
    have hkeepBbD : ∀ r, r ∉ ([.x5, .x6, .x18, .x19] : List Reg) → uD.getReg r = uBb.getReg r := fun r hr => by
      have h1 : r ∉ ([.x19] : List Reg) := fun h => hr (by revert h; cases r <;> decide)
      have h2 : r ∉ ([.x18] : List Reg) := fun h => hr (by revert h; cases r <;> decide)
      have h3 : r ∉ ([.x5, .x6] : List Reg) := fun h => hr (by revert h; cases r <;> decide)
      have h4 : r ∉ ([.x5] : List Reg) := fun h => hr (by revert h; cases r <;> decide)
      rw [hregCbD r h1, hregCaCb r h2, hregCCa r h3, hregBbC r h4]
    -- Extract registers & frame at `uD`
    have hcwValid := decodeMidCw_valid rk
    have hcw0 : decodeMidCw rk 0 ≤ 7 := hcwValid.1
    have hcw1 : decodeMidCw rk 1 ≤ 7 := hcwValid.2.1
    have hcw2 : decodeMidCw rk 2 ≤ 7 := by have := hcwValid.2.2.1; unfold CAPS_MID_2 at this; omega
    have huD18 : uD.getReg .x18 = (packCw3 (decodeMidCw rk)).zeroExtend 64 := by
      have hrkLt : rk.val < N_MID := rk.isLt
      have hroCa : RoDataAt uCa := fun off hoff => by unfold MachineState.getByte; rw [hmemCCa]; exact hroC off hoff
      have hroW := roData_getWord32 hroCa (4 * rk.val) (by omega) (by unfold RODATA_LEN N_MID at *; omega)
      rw [roU32_cbMid rk] at hroW
      rw [hregCbD .x18 (by decide), huCb, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
        huCa5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, hroW]
    have huD8 : uD.getReg .x8 = BitVec.ofNat 64 (ftsMidStep path53 rowS).1 := by
      have h := bv_and_mask_ofNat hcurP64 (k := 3) (mask := 7#64) (by decide) (by decide)
      rw [hkeepBbD .x8 (by decide)]
      simp only [huBb, SymState.toState_getReg, mdSymRowSetup1b.res, RegFile.get, E.eval, BinOp.eval, huBa23]
      simpa [ftsMidStep] using h
    have huD23 : uD.getReg .x23 = BitVec.ofNat 64 (path53 / 2 ^ (2 + 3 * (R_MID - rem))) := by
      have hshr := bv_shr_ofNat hcurP64 (k := 3)
      have hdiv : (path53 / 2 ^ (2 + 3 * (15 - rowS))) / 2 ^ 3 = path53 / 2 ^ (2 + 3 * (R_MID - rem)) := by
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; exact congrArg (fun k => path53 / 2 ^ k) (by unfold R_MID; omega)
      rw [hkeepBbD .x23 (by decide)]
      simp only [huBb, SymState.toState_getReg, mdSymRowSetup1b.res, RegFile.get, E.eval, BinOp.eval, huBa23,
        show (3#64 : Word).toNat % 64 = 3 from rfl, hshr, hdiv]
    have huD9 : uD.getReg .x9 = BitVec.ofNat 64 (ftsMidStep path53 rowS).2 := by
      have hshr := bv_shr_ofNat hcurP64 (k := 3)
      have hdiv64 : (path53 / 2 ^ (2 + 3 * (15 - rowS))) / 8 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hcurP64
      have hand := bv_and_mask_ofNat hdiv64 (k := 9) (mask := 0x1ff#64) (by decide) (by decide)
      rw [hkeepBbD .x9 (by decide)]
      simp only [huBb, SymState.toState_getReg, mdSymRowSetup1b.res, RegFile.get, E.eval, BinOp.eval, huBa23,
        show (3#64 : Word).toNat % 64 = 3 from rfl, hshr]
      simpa [ftsMidStep, W_FULL] using hand
    have huD19 : uD.getReg .x19 = 0#64 := by
      simp only [huD, SymState.toState_getReg, mdSymRowSetup2b.res, RegFile.get, E.eval]
    have huD22 : uD.getReg .x22 = BitVec.ofNat 64 rowS := by
      rw [hkeepBbD .x22 (by decide)]
      simp only [huBb, SymState.toState_getReg, mdSymRowSetup1b.res, RegFile.get, E.eval, huBa22]
    have hfrD : MidFrameAt uD spM rowS (rowBuf srcB) (rowBuf (!srcB)) (ftsRowWidth rowS) narrBase := by
      have hno24 : ∀ off, (off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 32) →
          uD.getMem (spM + BitVec.ofNat 64 off) = s.getMem (spM + BitVec.ofNat 64 off) := fun off hoff => by
        have ha : (spM + BitVec.ofNat 64 off).toNat = spM.toNat + off := by
          rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by rcases hoff with rfl | rfl | rfl | rfl <;> decide),
            Nat.mod_eq_of_lt (by unfold RODATA_LO at *; rcases hoff with rfl | rfl | rfl | rfl <;> omega)]
        exact hmem0D _ (fun r hr => by simp at hr; subst hr; rcases hoff with rfl | rfl | rfl | rfl <;> omega)
      have h0D : uD.getMem spM = s.getMem spM := by simpa [BitVec.add_zero] using hno24 0 (Or.inl rfl)
      refine ⟨h0D.trans hfr0',
        (hno24 8 (Or.inr (Or.inl rfl))).trans hfr8,
        (hno24 16 (Or.inr (Or.inr (Or.inl rfl)))).trans (by rw [← hdstB]; exact hfr16),
        by rw [hmemCD, hmemBaC]; simp only [huBa, SymState.toState_getMem, mdSymRowSetup1a.res, memEval, Addr.eval, E.eval, huB2, ite_true, huB5],
        (hno24 32 (Or.inr (Or.inr (Or.inr rfl)))).trans (by rw [← hnarrEq]; exact hfr32)⟩
    have hsrcD : ∀ i < 512, (∃ k < 8, ∃ w < ftsRowWidth rowS, i = (w * 8 + k) % W_FULL) →
        BufSlotAt uD (rowBuf srcB) i (src.getD i 0) ∧ InChain (src.getD i 0) := by
      intro i hi ⟨k, hk, w, hw, hiEq⟩
      have hilt : i < src.length := by
        rw [hsrcLen]
        split_ifs with h1
        · have hr0 : rowS = 0 := by omega
          have : w < 8 := by rw [hr0] at hw; exact hw
          have : (w * 8 + k) % W_FULL = w * 8 + k := Nat.mod_eq_of_lt (by unfold W_FULL; omega)
          omega
        · unfold W_FULL; omega
      have hs0 := hsrc i hilt
      refine ⟨bufSlotAt_of_frame hs0.1 hmem0D (fun r hr => ?_) hi, hs0.2⟩
      simp at hr; subst hr; left; rw [rowBuf_toNat]; cases srcB <;> simp <;> omega
    -- Step B: Run `mdRowGo_spec` (`ftsMidRowM`)
    have hrowRun := mdRowGo_spec pos rowS (ftsRowWidth rowS) (ftsMidStep path53 rowS).2 (ftsMidStep path53 rowS).1
      narrBase srcB (decodeMidCw rk) src hpos (by unfold R_MID at hrowLt; omega) hwS hwhoTLt
      (by unfold ftsMidStep; exact Nat.mod_lt _ (by decide)) hnarrBd hcw0 hcw1 hcw2
      spM hspLo hspHi hspAl (ftsRowWidth rowS) (le_refl _) [] (by simp) (0, 0, 0) uD
      (by
        have hne : ftsRowWidth rowS ≠ 0 := by
          rcases rem with _ | _ | k
          · decide
          · decide
          · exact Nat.succ_ne_zero 511
        simp [hne, huDpc])
      ((hreg0D .x2 (by decide)).trans hsp) ((hreg0D .x4 (by decide)).trans hx4)
      huD8 huD9 huD18 (by simpa using huD19) huD22 hfrD hsrcD (by intro i hi; simp at hi) (by intro h; simp at h)
    have hrowRun' := simRun_steps_then_cost hst0D hrowRun
    -- Step C: Bind `ftsMidRowM` -> `mdSymRowNext` -> `ih`
    unfold ftsMidRowsLocalGo
    simp only [hrowLt, ↓reduceDIte]
    change SimRun signImage s
      ((ftsMidRowM pos rowS (ftsMidStep path53 rowS).2 (ftsMidStep path53 rowS).1 src (decodeMidCw rk)) >>=
        fun x => ftsMidRowsLocalGo pos path53 midRanks rem x.1 (saved ++ [x.2.1, x.2.2.1, x.2.2.2])) _ _
    unfold ftsMidRowM
    refine (simRun_bind_cost hrowRun'
      (m₂ := 10 + (mdRemOwners rem * 4459 + rem * 31))
      (y₂ := 10 + (mdRemOwners rem * 4669 + rem * 31 + (mdRemOwners rem * 105) * ORACLE_QUERY_RISCV_CYCLES))
      (b₂ := mdRemOwners rem * 105) (k₂ := mdRemOwners rem * 105)
      (Q := fun t (res : List Node × List Node) =>
        t.pc = 0x2404#64 ∧
        t.getReg .x2 = spM ∧ t.getReg .x4 = BitVec.ofNat 64 pos ∧
        t.getReg .x23 = BitVec.ofNat 64 (path53 / 2 ^ 50) ∧
        RegsPreserved mdRowClob s t ∧
        res.1.length = 8 ∧
        (∀ i < 8, RcurSlotAt t i (res.1.getD i 0) ∧ InMerkle (res.1.getD i 0)) ∧
        res.2.length = 48 ∧
        (∀ i < 48, NarrSlotAt t (7 + i) (res.2.getD i 0) ∧ InChain (res.2.getD i 0)) ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1600),
          (0x20E0, 0x26E0), (0x8000, 0x10000), (spM.toNat - 48, spM.toNat + 48)] s t)
      fun uE ⟨dst, n2, n1, n0⟩ ⟨huEpc, huE2, huE4, huE22, hregDE, hfrE, hdstLen, hdst,
          hc2, hc1, hc0, hn2, hn1, hn0, hmemDE⟩ => by
        -- Run `mdSymRowNext` (10 steps)
        have hsubN : CodeAt signImage 0x23dc#64 mdBlkRowNext := md_code_sub (lo := 291) (len := 10) (by decide)
        have hoblN : mdSymRowNext.res.obligs uE := by
          have hv0  := bv_spM_off_valid spM 0 hspHi hspAl (by decide) (by decide)
          have hv8  := bv_spM_off_valid spM 8 hspHi hspAl (by decide) (by decide)
          have hv16 := bv_spM_off_valid spM 16 hspHi hspAl (by decide) (by decide)
          have hv32 := bv_spM_off_valid spM 32 hspHi hspAl (by decide) (by decide)
          simp only [Result.obligs, mdSymRowNext.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, huE2,
            BitVec.add_zero, hv0, hv8, hv16, hv32, true_and, and_true]
          simpa [BitVec.add_zero] using hv0
        have hstN : Steps signImage uE 10 10 (mdSymRowNext.res.st.toState uE (mdSymRowNext.res.pc.eval uE)) :=
          Steps.of_eq (symRun_sound mdSymRowNext hsubN uE huEpc hoblN) rfl rfl
        set uF := mdSymRowNext.res.st.toState uE (mdSymRowNext.res.pc.eval uE) with huF
        have hregEF : RegsPreserved [.x5, .x6, .x22] uE uF := SymState.regsPreserved mdPresRowNext uE _
        have hmemEF : MemEqOutside [(spM.toNat, spM.toNat + 40)] uE uF :=
          SymState.memEqOutside _ _ (by
            intro kv hkv addr had
            have hdisj := had (spM.toNat, spM.toNat + 40) List.mem_cons_self
            simp only [mdSymRowNext.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
            rcases hkv with rfl | rfl | rfl | rfl <;>
              (simp only [Addr.eval, E.eval, huE2]; intro heq; have h := congrArg BitVec.toNat heq;
               try (rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by decide), Nat.mod_eq_of_lt (by unfold RODATA_LO at *; omega)] at h); omega))
        have hmem0F : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1600),
            (0x20E0, 0x26E0), (0x8000, 0x10000), (spM.toNat - 48, spM.toNat + 48)] s uF := by
          let R := [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1600),
            (0x20E0, 0x26E0), (0x8000, 0x10000), (spM.toNat - 48, spM.toNat + 48)]
          have m0D : MemEqOutside R s uD := MemEqOutside.mono hmem0D fun r hr => by simp at hr; subst hr; exact ⟨(spM.toNat - 48, spM.toNat + 48), by simp [R], by omega, by omega⟩
          have mDE : MemEqOutside R uD uE := MemEqOutside.mono hmemDE fun r hr => by
            rcases List.mem_cons.mp hr with rfl | h1; exact ⟨(0x1000, 0x1040), by simp [R], le_refl _, le_refl _⟩
            rcases List.mem_cons.mp h1 with rfl | h2; exact ⟨(0x1200, 0x1220), by simp [R], le_refl _, le_refl _⟩
            rcases List.mem_cons.mp h2 with rfl | h3; exact ⟨(0x1400, 0x1600), by simp [R], le_refl _, le_refl _⟩
            rcases List.mem_cons.mp h3 with rfl | h4; exact ⟨(0x20E0, 0x26E0), by simp [R], by omega, by omega⟩
            rcases List.mem_cons.mp h4 with rfl | h5; exact ⟨(0x8000, 0x10000), by simp [R], by rw [rowBuf_toNat]; cases (!srcB) <;> simp <;> omega, by rw [rowBuf_toNat]; cases (!srcB) <;> simp <;> omega⟩
            rcases List.mem_singleton.mp h5 with rfl; exact ⟨(spM.toNat - 48, spM.toNat + 48), by simp [R], by omega, by omega⟩
          have mEF : MemEqOutside R uE uF := MemEqOutside.mono hmemEF fun r hr => by simp at hr; subst hr; exact ⟨(spM.toNat - 48, spM.toNat + 48), by simp [R], by omega, by omega⟩
          exact fun a ha => (mEF a ha).trans ((mDE a ha).trans (m0D a ha))
        have hsub1 : BitVec.ofNat 64 rowS + (-1#64) = if rowS = 0 then (-1#64) else BitVec.ofNat 64 (rowS - 1) := by
          by_cases hr0 : rowS = 0
          · simp [hr0]
          · simp only [eq_false hr0, ↓reduceIte]
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
              show (-1#64 : Word).toNat = 2 ^ 64 - 1 from rfl]
            have : rowS + (2 ^ 64 - 1) = (rowS - 1) + 2 ^ 64 := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hneg1 : (18446744073709551615#64 : Word) = -1#64 := rfl
        have huFpc : uF.pc = if rem = 0 then 0x2404#64 else 0x1f74#64 := by
          simp only [huF, SymState.toState_pc, mdSymRowNext.res, E.eval, CmpOp.eval, BinOp.eval, huE22, hneg1, hsub1]
          by_cases hr0 : rem = 0
          · simp [rowS, hr0]
          · simp only [rowS, eq_false hr0, ↓reduceIte, bv_slt_ofNat_zero_false (n := rem - 1) (by omega), Bool.not_false, ↓reduceIte]
        have hspNe : ∀ a b : Nat, a ≤ 32 → b ≤ 32 → a ≠ b → spM + BitVec.ofNat 64 a ≠ spM + BitVec.ofNat 64 b := fun a b ha hb hab h => by
          have := congrArg BitVec.toNat h
          rw [BitVec.toNat_add, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
            Nat.mod_eq_of_lt (by unfold RODATA_LO at *; omega), Nat.mod_eq_of_lt (by unfold RODATA_LO at *; omega)] at this; omega
        have hfr0F : rem > 0 → uF.getMem spM = BitVec.ofNat 64 (rem - 1) := fun hgt => by
          have hne0 : rowS ≠ 0 := by omega
          simp only [huF, SymState.toState_getMem, mdSymRowNext.res, memEval, Addr.eval, E.eval, BinOp.eval,
            huE2, huE22, hneg1, hsub1, eq_false hne0, ↓reduceIte, BitVec.add_zero, ite_true]; rfl
        have hfr8F : uF.getMem (spM + 8#64) = rowBuf (decide (rem % 2 = 0)) := by
          rw [hnextSrcB]
          simp only [huF, SymState.toState_getMem, mdSymRowNext.res, memEval, Addr.eval, E.eval, BinOp.eval, huE2, BitVec.add_zero,
            show spM + 8#64 ≠ spM from by simpa [BitVec.add_zero] using hspNe 8 0 (by decide) (by decide) (by decide),
            hspNe 8 32 (by decide) (by decide) (by decide), hspNe 8 16 (by decide) (by decide) (by decide),
            ite_false, ite_true, hfrE.2.2.1]
        have hfr16F : uF.getMem (spM + 16#64) = rowBuf (decide (rem % 2 = 1)) := by
          rw [hnextDstB]
          simp only [huF, SymState.toState_getMem, mdSymRowNext.res, memEval, Addr.eval, E.eval, BinOp.eval, huE2, BitVec.add_zero,
            show spM + 16#64 ≠ spM from by simpa [BitVec.add_zero] using hspNe 16 0 (by decide) (by decide) (by decide),
            hspNe 16 32 (by decide) (by decide) (by decide), ite_false, ite_true, hfrE.2.1]
        have hfr32F : uF.getMem (spM + 32#64) = BitVec.ofNat 64 (7 + 3 * (R_MID - rem)) := by
          have hadd3 : BitVec.ofNat 64 narrBase + 3#64 = BitVec.ofNat 64 (7 + 3 * (R_MID - rem)) := by
            rw [show (3#64 : Word) = BitVec.ofNat 64 3 from rfl, bv_ofNat_add]
            exact congrArg (BitVec.ofNat 64) (by unfold R_MID; omega)
          simp only [huF, SymState.toState_getMem, mdSymRowNext.res, memEval, Addr.eval, E.eval, BinOp.eval, huE2, BitVec.add_zero,
            show spM + 32#64 ≠ spM from by simpa [BitVec.add_zero] using hspNe 32 0 (by decide) (by decide) (by decide),
            ite_false, ite_true, hfrE.2.2.2.2, hadd3]
        have hdstLenF : dst.length = if rem = 0 then 8 else if rem = 1 then 64 else W_FULL := by
          rw [hdstLen]; rcases rem with _ | _ | k <;> rfl
        have hroF : RoDataAt uF := fun off hoff => by
          unfold MachineState.getByte
          have h1 : (alignToDword (RODATA_BASE + BitVec.ofNat 64 off)).toNat ≥ RODATA_LO := by
            rw [alignToDword_toNat, roData_addr_toNat off hoff]; unfold RODATA_LO; omega
          rw [hmem0F _ (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> unfold RODATA_LO at * <;> omega)]
          exact hro off hoff
        have hmidRkF : ∀ r : Fin R_MID, uF.getByte (ADDR_RANKS + BitVec.ofNat 64 r.val) = BitVec.ofNat 8 (midRanks r).val := fun r => by
          unfold MachineState.getByte
          have hlt : r.val < 16 := r.isLt
          have ha : (ADDR_RANKS + BitVec.ofNat 64 r.val).toNat = 0x1280 + r.val := by
            rw [BitVec.toNat_add, show ADDR_RANKS.toNat = 0x1280 from rfl, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          have hlo : 0x1280 ≤ (alignToDword (ADDR_RANKS + BitVec.ofNat 64 r.val)).toNat := by rw [alignToDword_toNat, ha]; omega
          have hhi : (alignToDword (ADDR_RANKS + BitVec.ofNat 64 r.val)).toNat < 0x1298 := by rw [alignToDword_toNat, ha]; omega
          rw [hmem0F _ (fun rng hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)]
          exact hmidRk r
        have hdstF : ∀ i < dst.length, BufSlotAt uF (rowBuf (decide (rem % 2 = 0))) i (dst.getD i 0) ∧
            (if rem = 0 then InMerkle (dst.getD i 0) else InChain (dst.getD i 0)) := fun i hi => by
          have hiW : i < ftsRowWidth rowS := by rw [← hdstLen]; exact hi
          have hi512 : i < 512 := by omega
          rw [hnextSrcB]
          have hd0 := hdst i hiW
          refine ⟨bufSlotAt_of_frame hd0.1 hmemEF (fun r hr => by
            simp at hr; subst hr; left; rw [rowBuf_toNat]; cases (!srcB) <;> simp <;> omega) hi512, hd0.2⟩
        have hsavF : ∀ i < (saved ++ [n2, n1, n0]).length,
            NarrSlotAt uF (7 + i) ((saved ++ [n2, n1, n0]).getD i 0) ∧ InChain ((saved ++ [n2, n1, n0]).getD i 0) := by
          intro i hi
          simp only [List.length_append, List.length_cons, List.length_nil] at hi
          by_cases hlt : i < saved.length
          · have hget : (saved ++ [n2, n1, n0]).getD i 0 = saved.getD i 0 := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
            rw [hget]
            have hs0 := hsav i hlt
            have hnsE : NarrSlotAt uE (7 + i) (saved.getD i 0) :=
              narrSlotAt_of_frame (narrSlotAt_of_frame hs0.1 hmem0D (fun r hr => by simp at hr; subst hr; left; omega) (by omega))
                hmemDE (fun r hr => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
                  · right; omega
                  · right; omega
                  · right; omega
                  · left; omega
                  · left; rw [rowBuf_toNat]; cases (!srcB) <;> simp <;> omega
                  · left; omega) (by omega)
            exact ⟨narrSlotAt_of_frame hnsE hmemEF (fun r hr => by simp at hr; subst hr; left; omega) (by omega), hs0.2⟩
          · have hnF : ∀ k (x : Node), k < 3 → NarrSlotAt uE (narrBase + k) x → NarrSlotAt uF (narrBase + k) x :=
              fun k x hk hnk => narrSlotAt_of_frame hnk hmemEF (fun r hr => by simp at hr; subst hr; left; omega) (by omega)
            have hget : (saved ++ [n2, n1, n0]).getD i 0 = [n2, n1, n0].getD (i - saved.length) 0 := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
            rw [hget]
            rcases show i - saved.length = 0 ∨ i - saved.length = 1 ∨ i - saved.length = 2 by omega with hd | hd | hd
            · rw [hd]; have heq : 7 + i = narrBase := by omega
              rw [heq]; exact ⟨by simpa using hnF 0 n2 (by decide) hn2, hc2⟩
            · rw [hd]; have heq : 7 + i = narrBase + 1 := by omega
              rw [heq]; exact ⟨hnF 1 n1 (by decide) hn1, hc1⟩
            · rw [hd]; have heq : 7 + i = narrBase + 2 := by omega
              rw [heq]; exact ⟨hnF 2 n0 (by decide) hn0, hc0⟩
        have hreg0F : RegsPreserved mdRowClob s uF :=
          (hreg0D.trans (hregDE.mono (by unfold mdRowClob; decide)) (fun _ h => h) (fun _ h => h)).trans (hregEF.mono (by unfold mdRowClob; decide)) (fun _ h => h) (fun _ h => h)
        have huF23 : uF.getReg .x23 = BitVec.ofNat 64 (path53 / 2 ^ (2 + 3 * (R_MID - rem))) :=
          ((hregEF .x23 (by decide)).trans (hregDE .x23 (by unfold tmClob tmPairClob tmJ1InnerClob tmInnerClob; decide))).trans huD23
        have htail := ih (by omega) dst (saved ++ [n2, n1, n0]) hdstLenF (by simp [hsavLen]; omega) uF
          huFpc ((hregEF .x2 (by decide)).trans huE2) ((hregEF .x4 (by decide)).trans huE4) huF23
          hroF hmidRkF hfr0F hfr8F hfr16F hfr32F hdstF hsavF
        exact (simRun_steps_then_cost hstN htail).conseq (le_refl _)
          fun t res c ⟨⟨hpcT, h2T, h4T, h23T, hregFT, hlenT, hrcT, hsavLenT, hsavT, hmemFT⟩, hstT, hcycT, hblkT, hcalT⟩ _ =>
            ⟨⟨hpcT, h2T, h4T, h23T, hreg0F.trans hregFT (fun _ h => h) (fun _ h => h), hlenT, hrcT, hsavLenT, hsavT,
              fun a ha => (hmemFT a ha).trans (hmem0F a ha)⟩, hstT, hcycT, hblkT, hcalT⟩).conseq
      (by simp only [mdRemOwners, rowS]; rw [Nat.add_mul]; omega)
      fun t res c ⟨hp, hst, hcyc, hblk, hcal⟩ _ => by
        simp only [mdRemOwners, rowS] at hst hcyc hblk hcal ⊢
        rw [Nat.add_mul (ftsRowWidth rem) (mdRemOwners rem) 4459,
            Nat.add_mul (ftsRowWidth rem) (mdRemOwners rem) 4669,
            Nat.add_mul (ftsRowWidth rem) (mdRemOwners rem) 105,
            Nat.add_mul (ftsRowWidth rem * 105) (mdRemOwners rem * 105) ORACLE_QUERY_RISCV_CYCLES]
        exact ⟨hp, by omega, by omega, by omega, by omega⟩

private theorem md_steps_le : 9 + (mdRemOwners R_MID * 4459 + R_MID * 31) + 1 ≤ 32283666 := by
  have h1 : R_MID = 16 := rfl
  have h2 : mdRemOwners 16 = 7240 := mdRemOwners_16
  calc 9 + (mdRemOwners R_MID * 4459 + R_MID * 31) + 1
      = 9 + (7240 * 4459 + 16 * 31) + 1 := by simp only [h1, h2]
    _ ≤ 32283666 := by norm_num

private theorem md_cycles_le :
    9 + (mdRemOwners R_MID * 4669 + R_MID * 31 + (mdRemOwners R_MID * 105) * ORACLE_QUERY_RISCV_CYCLES) + 1 ≤
    33804066 + 760200 * ORACLE_QUERY_RISCV_CYCLES := by
  have h1 : R_MID = 16 := rfl
  have h2 : mdRemOwners 16 = 7240 := mdRemOwners_16
  have h3 : 7240 * 105 = 760200 := by norm_num
  have h4 : 9 + (7240 * 4669 + 16 * 31) + 1 = 33804066 := by norm_num
  calc 9 + (mdRemOwners R_MID * 4669 + R_MID * 31 + (mdRemOwners R_MID * 105) * ORACLE_QUERY_RISCV_CYCLES) + 1
      = 9 + (7240 * 4669 + 16 * 31) + 1 + (7240 * 105) * ORACLE_QUERY_RISCV_CYCLES := by simp only [h1, h2]; omega
    _ ≤ 33804066 + 760200 * ORACLE_QUERY_RISCV_CYCLES := by rw [h3, h4]

private theorem md_blocks_eq : mdRemOwners R_MID * 105 = 760200 := by
  have h1 : R_MID = 16 := rfl
  have h2 : mdRemOwners 16 = 7240 := mdRemOwners_16
  calc mdRemOwners R_MID * 105 = 7240 * 105 := by simp only [h1, h2]
    _ = 760200 := by norm_num

private theorem bv_spT_neg48_toNat (spT : Word) (hspLo : 0x10000 + 96 ≤ spT.toNat) (hspHi : spT.toNat ≤ RODATA_LO) :
    (spT + 18446744073709551568#64).toNat = spT.toNat - 48 := by
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  have hc : (18446744073709551568#64 : Word).toNat = 18446744073709551568 := rfl
  rw [BitVec.toNat_add, hc, h64]
  have h1 : spT.toNat + 18446744073709551568 = (spT.toNat - 48) + 18446744073709551616 := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by unfold RODATA_LO at *; omega)]

private theorem bv_spT_off_eq (spT : Word) (a b c : Nat) (h : (a + b) % 2 ^ 64 = c % 2 ^ 64) :
    spT + BitVec.ofNat 64 c = (spT + BitVec.ofNat 64 a) + BitVec.ofNat 64 b := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, h]

private theorem bv_spM_add48_eq (spT : Word) :
    (spT + 18446744073709551568#64) + 48#64 = spT := by
  rw [BitVec.add_assoc]
  have hz : (18446744073709551568#64 : Word) + 48#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    have hc1 : (18446744073709551568#64 : Word).toNat = 18446744073709551568 := rfl
    have hc2 : (48#64 : Word).toNat = 48 := rfl
    have hc0 : (0#64 : Word).toNat = 0 := rfl
    rw [BitVec.toNat_add, hc1, hc2, hc0, h64]
  rw [hz, BitVec.add_zero]

private theorem mdInit_steps
    (pos path53 : Nat) (midRanks : Fin R_MID → Fin N_MID) (src : List Node)
    (hsrcLen : src.length = W_FULL)
    (spT : Word) (hspLo : 0x10000 + 96 ≤ spT.toNat) (hspHi : spT.toNat ≤ RODATA_LO) (hspAl : spT.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = 0x1f50#64) (hsp : s.getReg .x2 = spT)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 pos)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 (path53 / 4))
    (hro : RoDataAt s)
    (hmidRk : ∀ r : Fin R_MID, s.getByte (ADDR_RANKS + BitVec.ofNat 64 r.val) = BitVec.ofNat 8 (midRanks r).val)
    (hsrc : ∀ i < W_FULL, RcurSlotAt s i (src.getD i 0) ∧ InChain (src.getD i 0)) :
    let spM : Word := spT + 18446744073709551568#64
    ∃ u0 : MachineState,
      Steps signImage s 9 9 u0 ∧
      u0.pc = 0x1f74#64 ∧
      u0.getReg .x2 = spM ∧
      u0.getReg .x4 = BitVec.ofNat 64 pos ∧
      u0.getReg .x23 = BitVec.ofNat 64 (path53 / 2 ^ (2 + 3 * (R_MID - R_MID))) ∧
      RoDataAt u0 ∧
      (∀ r : Fin R_MID, u0.getByte (ADDR_RANKS + BitVec.ofNat 64 r.val) = BitVec.ofNat 8 (midRanks r).val) ∧
      u0.getMem spM = BitVec.ofNat 64 (R_MID - 1) ∧
      u0.getMem (spM + 8#64) = rowBuf (decide (R_MID % 2 = 0)) ∧
      u0.getMem (spM + 16#64) = rowBuf (decide (R_MID % 2 = 1)) ∧
      u0.getMem (spM + 32#64) = BitVec.ofNat 64 (7 + 3 * (R_MID - R_MID)) ∧
      (∀ i < src.length, BufSlotAt u0 (rowBuf (decide (R_MID % 2 = 0))) i (src.getD i 0) ∧
        (if R_MID = 0 then InMerkle (src.getD i 0) else InChain (src.getD i 0))) ∧
      RegsPreserved [.x2, .x5] s u0 ∧
      MemEqOutside [(spM.toNat, spM.toNat + 40)] s u0 := by
  intro spM
  have hspM_toNat : spM.toNat = spT.toNat - 48 := bv_spT_neg48_toNat spT hspLo hspHi
  have hspMLo : 0x10000 + 48 ≤ spM.toNat := by omega
  have hspMHi : spM.toNat + 48 ≤ RODATA_LO := by omega
  have hspMAl : spM.toNat % 8 = 0 := by omega
  have hsubI : CodeAt signImage 0x1f50#64 mdBlkInit := md_code_sub (lo := 0) (len := 9) (by decide)
  have hsp0  : spT + 18446744073709551568#64 = spM := rfl
  have hsp8  : spT + 18446744073709551576#64 = spM + 8#64 := bv_spT_off_eq spT 18446744073709551568 8 18446744073709551576 (by norm_num)
  have hsp16 : spT + 18446744073709551584#64 = spM + 16#64 := bv_spT_off_eq spT 18446744073709551568 16 18446744073709551584 (by norm_num)
  have hsp32 : spT + 18446744073709551600#64 = spM + 32#64 := bv_spT_off_eq spT 18446744073709551568 32 18446744073709551600 (by norm_num)
  have hoblI : mdSymInit.res.obligs s := by
    have hv0  : accessValid spM 8 = true := by simpa [BitVec.add_zero] using bv_spM_off_valid spM 0 hspMHi hspMAl (by decide) (by decide)
    have hv8  := bv_spM_off_valid spM 8  hspMHi hspMAl (by decide) (by decide)
    have hv16 := bv_spM_off_valid spM 16 hspMHi hspMAl (by decide) (by decide)
    have hv32 := bv_spM_off_valid spM 32 hspMHi hspMAl (by decide) (by decide)
    simp only [Result.obligs, mdSymInit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      hsp, hsp0, hsp8, hsp16, hsp32, hv0, hv8, hv16, hv32, true_and, and_true]
  have hstI : Steps signImage s 9 9 (mdSymInit.res.st.toState s (mdSymInit.res.pc.eval s)) :=
    Steps.of_eq (symRun_sound mdSymInit hsubI s hpc hoblI) rfl rfl
  set u0 := mdSymInit.res.st.toState s (mdSymInit.res.pc.eval s) with hu0
  have hregI : RegsPreserved [.x2, .x5] s u0 := SymState.regsPreserved mdPresInit s _
  have hmemI : MemEqOutside [(spM.toNat, spM.toNat + 40)] s u0 :=
    SymState.memEqOutside _ _ (by
      intro kv hkv addr had
      have hdisj := had (spM.toNat, spM.toNat + 40) List.mem_cons_self
      simp only [mdSymInit.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl
      · simp only [Addr.eval, E.eval, hsp, hsp32]; intro heq; have h := congrArg BitVec.toNat heq
        rw [BitVec.toNat_add, show (32#64 : Word).toNat = 32 from rfl, Nat.mod_eq_of_lt (by unfold RODATA_LO at *; omega)] at h; omega
      · simp only [Addr.eval, E.eval, hsp, hsp16]; intro heq; have h := congrArg BitVec.toNat heq
        rw [BitVec.toNat_add, show (16#64 : Word).toNat = 16 from rfl, Nat.mod_eq_of_lt (by unfold RODATA_LO at *; omega)] at h; omega
      · simp only [Addr.eval, E.eval, hsp, hsp8]; intro heq; have h := congrArg BitVec.toNat heq
        rw [BitVec.toNat_add, show (8#64 : Word).toNat = 8 from rfl, Nat.mod_eq_of_lt (by unfold RODATA_LO at *; omega)] at h; omega
      · simp only [Addr.eval, E.eval, hsp, hsp0]; intro heq; have h := congrArg BitVec.toNat heq; omega)
  have hspNe : ∀ a b : Nat, a ≤ 32 → b ≤ 32 → a ≠ b → spM + BitVec.ofNat 64 a ≠ spM + BitVec.ofNat 64 b := fun a b ha hb hab h => by
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, hspM_toNat, BitVec.toNat_add, hspM_toNat,
      bv_ofNat_toNat_of_lt (by omega : a < 2 ^ 64), bv_ofNat_toNat_of_lt (by omega : b < 2 ^ 64),
      Nat.mod_eq_of_lt (by unfold RODATA_LO at *; omega), Nat.mod_eq_of_lt (by unfold RODATA_LO at *; omega)] at this; omega
  refine ⟨u0, hstI,
    by simp only [hu0, SymState.toState_pc, mdSymInit.res, E.eval],
    by simp only [hu0, SymState.toState_getReg, mdSymInit.res, RegFile.get, E.eval, BinOp.eval, hsp, hsp0],
    (hregI .x4 (by decide)).trans hx4,
    by change u0.getReg .x23 = BitVec.ofNat 64 (path53 / 4); exact (hregI .x23 (by decide)).trans hx23,
    fun off hoff => by
      unfold MachineState.getByte
      have h1 : (alignToDword (RODATA_BASE + BitVec.ofNat 64 off)).toNat ≥ RODATA_LO := by
        rw [alignToDword_toNat, roData_addr_toNat off hoff]; unfold RODATA_LO; omega
      rw [hmemI _ (fun r hr => by simp at hr; subst hr; right; omega)]; exact hro off hoff,
    fun r => by
      unfold MachineState.getByte
      have hlt : r.val < 16 := r.isLt
      have ha : (ADDR_RANKS + BitVec.ofNat 64 r.val).toNat = 0x1280 + r.val := by
        rw [BitVec.toNat_add, show ADDR_RANKS.toNat = 0x1280 from rfl, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have h1 : (alignToDword (ADDR_RANKS + BitVec.ofNat 64 r.val)).toNat ≤ 0x1280 + 16 := by rw [alignToDword_toNat, ha]; omega
      rw [hmemI _ (fun rng hr => by simp at hr; subst hr; left; omega)]; exact hmidRk r,
    by
      have hne032 : spM ≠ spM + 32#64 := by simpa [BitVec.add_zero] using hspNe 0 32 (by decide) (by decide) (by decide)
      have hne016 : spM ≠ spM + 16#64 := by simpa [BitVec.add_zero] using hspNe 0 16 (by decide) (by decide) (by decide)
      have hne08  : spM ≠ spM + 8#64  := by simpa [BitVec.add_zero] using hspNe 0 8 (by decide) (by decide) (by decide)
      rw [hu0, SymState.toState_getMem, mdSymInit.res]
      change (if spM = s.getReg .x2 + 18446744073709551600#64 then 7#64
        else if spM = s.getReg .x2 + 18446744073709551584#64 then 49152#64
        else if spM = s.getReg .x2 + 18446744073709551576#64 then 32768#64
        else if spM = s.getReg .x2 + 18446744073709551568#64 then 15#64
        else _) = _
      rw [hsp, hsp32, hsp16, hsp8, hsp0, if_neg hne032, if_neg hne016, if_neg hne08, if_pos rfl]; rfl,
    by
      have hne832 : spM + 8#64 ≠ spM + 32#64 := hspNe 8 32 (by decide) (by decide) (by decide)
      have hne816 : spM + 8#64 ≠ spM + 16#64 := hspNe 8 16 (by decide) (by decide) (by decide)
      rw [hu0, SymState.toState_getMem, mdSymInit.res]
      change (if spM + 8#64 = s.getReg .x2 + 18446744073709551600#64 then 7#64
        else if spM + 8#64 = s.getReg .x2 + 18446744073709551584#64 then 49152#64
        else if spM + 8#64 = s.getReg .x2 + 18446744073709551576#64 then 32768#64
        else _) = _
      rw [hsp, hsp32, hsp16, hsp8, if_neg hne832, if_neg hne816, if_pos rfl]; rfl,
    by
      have hne1632 : spM + 16#64 ≠ spM + 32#64 := hspNe 16 32 (by decide) (by decide) (by decide)
      rw [hu0, SymState.toState_getMem, mdSymInit.res]
      change (if spM + 16#64 = s.getReg .x2 + 18446744073709551600#64 then 7#64
        else if spM + 16#64 = s.getReg .x2 + 18446744073709551584#64 then 49152#64
        else _) = _
      rw [hsp, hsp32, hsp16, if_neg hne1632, if_pos rfl]; rfl,
    by
      rw [hu0, SymState.toState_getMem, mdSymInit.res]
      change (if spM + 32#64 = s.getReg .x2 + 18446744073709551600#64 then 7#64 else _) = _
      rw [hsp, hsp32, if_pos rfl]; rfl,
    fun i hi => by
      have hi512 : i < 512 := by rw [hsrcLen] at hi; unfold W_FULL at hi; exact hi
      have hs0 := hsrc i hi512
      have hb0 : BufSlotAt s (rowBuf true) i (src.getD i 0) := by
        simpa [BufSlotAt, RcurSlotAt, bufAddr_rcur i hi512] using hs0.1
      have hbi : BufSlotAt u0 (rowBuf true) i (src.getD i 0) :=
        bufSlotAt_of_frame hb0 hmemI (fun r hr => by simp at hr; subst hr; left; rw [rowBuf_toNat]; simp; omega) hi512
      exact ⟨hbi, hs0.2⟩,
    hregI, hmemI⟩

private theorem md_mI
    (spT : Word) (hspLo : 0x10000 + 96 ≤ spT.toNat) (hspHi : spT.toNat ≤ RODATA_LO)
    (s u0 : MachineState)
    (hmemI : MemEqOutside [((spT + 18446744073709551568#64).toNat, (spT + 18446744073709551568#64).toNat + 40)] s u0) :
    MemEqOutside (mdMemRanges spT) s u0 := by
  set spM : Word := spT + 18446744073709551568#64 with hspMDef
  have hspM_toNat : spM.toNat = spT.toNat - 48 := bv_spT_neg48_toNat spT hspLo hspHi
  exact MemEqOutside.mono hmemI fun r hr => by simp at hr; subst hr; exact ⟨(spT.toNat - 96, spT.toNat), by simp [mdMemRanges], by omega, by omega⟩

private theorem md_m0u
    (spT : Word) (hspLo : 0x10000 + 96 ≤ spT.toNat) (hspHi : spT.toNat ≤ RODATA_LO)
    (u0 u : MachineState)
    (hmem0u : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1600),
      (0x20E0, 0x26E0), (0x8000, 0x10000), ((spT + 18446744073709551568#64).toNat - 48, (spT + 18446744073709551568#64).toNat + 48)] u0 u) :
    MemEqOutside (mdMemRanges spT) u0 u := by
  set spM : Word := spT + 18446744073709551568#64 with hspMDef
  have hspM_toNat : spM.toNat = spT.toNat - 48 := bv_spT_neg48_toNat spT hspLo hspHi
  exact MemEqOutside.mono hmem0u fun r hr => by
    rcases List.mem_cons.mp hr with rfl | h1; exact ⟨(0x1000, 0x1040), by simp [mdMemRanges], le_refl _, le_refl _⟩
    rcases List.mem_cons.mp h1 with rfl | h2; exact ⟨(0x1200, 0x1220), by simp [mdMemRanges], le_refl _, le_refl _⟩
    rcases List.mem_cons.mp h2 with rfl | h3; exact ⟨(0x1400, 0x1600), by simp [mdMemRanges], le_refl _, le_refl _⟩
    rcases List.mem_cons.mp h3 with rfl | h4; exact ⟨(0x20E0, 0x26E0), by simp [mdMemRanges], le_refl _, le_refl _⟩
    rcases List.mem_cons.mp h4 with rfl | h5; exact ⟨(0x8000, 0x10000), by simp [mdMemRanges], le_refl _, le_refl _⟩
    rcases List.mem_singleton.mp h5 with rfl; exact ⟨(spT.toNat - 96, spT.toNat), by simp [mdMemRanges], by omega, by omega⟩

private theorem md_hregAll
    (spT : Word) (s u0 u : MachineState) (hsp : s.getReg .x2 = spT)
    (hregI : RegsPreserved [.x2, .x5] s u0) (hreg0u : RegsPreserved mdRowClob u0 u) :
    let spM : Word := spT + 18446744073709551568#64
    u.getReg .x2 = spM →
    RegsPreserved mdRowClob s (mdSymMidDone.res.st.toState u (mdSymMidDone.res.pc.eval u)) ∧
    (mdSymMidDone.res.st.toState u (mdSymMidDone.res.pc.eval u)).getReg .x2 = spT := by
  intro spM hu2
  have hspM_add48 : spM + 48#64 = spT := bv_spM_add48_eq spT
  have hregD : RegsPreserved [.x2] u (mdSymMidDone.res.st.toState u (mdSymMidDone.res.pc.eval u)) :=
    SymState.regsPreserved mdPresMidDone u _
  refine ⟨?_, ?_⟩
  · intro r hr
    by_cases hr2 : r = .x2
    · subst hr2
      simp only [SymState.toState_getReg, mdSymMidDone.res, RegFile.get, E.eval, BinOp.eval, hu2, hspM_add48, hsp]
    · rw [hregD r (by simp [hr2]), hreg0u r hr, hregI r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl; exact hr2 rfl; exact hr (by unfold mdRowClob tmClob tmPairClob tmJ1InnerClob tmInnerClob; decide))]
  · simp only [SymState.toState_getReg, mdSymMidDone.res, RegFile.get, E.eval, BinOp.eval, hu2, hspM_add48]

private theorem md_costs (c : ExecCost)
    (hst : c.steps ≤ 9 + (mdRemOwners R_MID * 4459 + R_MID * 31) + 1)
    (hcyc : c.cycles ≤ 9 + (mdRemOwners R_MID * 4669 + R_MID * 31 + (mdRemOwners R_MID * 105) * ORACLE_QUERY_RISCV_CYCLES) + 1)
    (hblk : c.blocks = mdRemOwners R_MID * 105)
    (hcal : c.calls = mdRemOwners R_MID * 105) :
    c.steps ≤ 32283666 ∧
    c.cycles ≤ 33804066 + 760200 * ORACLE_QUERY_RISCV_CYCLES ∧
    c.blocks = 760200 ∧ c.calls = 760200 :=
  ⟨le_trans hst md_steps_le, le_trans hcyc md_cycles_le, hblk.trans md_blocks_eq, hcal.trans md_blocks_eq⟩

/-- Top-level middle-rows theorem (`0x1f50#64` -> `0x2408#64`, `16` rows, `760,200` blocks). -/
theorem ftsMidRows_spec
    (pos path53 : Nat) (midRanks : Fin R_MID → Fin N_MID) (src : List Node)
    (hpos : pos < 2 ^ 37) (hpath : path53 < 2 ^ 53) (hsrcLen : src.length = W_FULL)
    (spT : Word) (hspLo : 0x10000 + 96 ≤ spT.toNat) (hspHi : spT.toNat ≤ RODATA_LO) (hspAl : spT.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = 0x1f50#64) (hsp : s.getReg .x2 = spT)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 pos)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 (path53 / 4))
    (hro : RoDataAt s)
    (hmidRk : ∀ r : Fin R_MID, s.getByte (ADDR_RANKS + BitVec.ofNat 64 r.val) = BitVec.ofNat 8 (midRanks r).val)
    (hsrc : ∀ i < W_FULL, RcurSlotAt s i (src.getD i 0) ∧ InChain (src.getD i 0)) :
    SimRun signImage s (ftsMidRowsLocalGo pos path53 midRanks R_MID src []) 32283666
      (fun t res c =>
        (t.pc = 0x2408#64 ∧
         t.getReg .x2 = spT ∧
         t.getReg .x4 = BitVec.ofNat 64 pos ∧
         t.getReg .x23 = BitVec.ofNat 64 (path53 / 2 ^ 50) ∧
         RegsPreserved mdRowClob s t ∧
         res.1.length = 8 ∧
         (∀ i < 8, RcurSlotAt t i (res.1.getD i 0) ∧ InMerkle (res.1.getD i 0)) ∧
         res.2.length = 48 ∧
         (∀ i < 48, NarrSlotAt t (7 + i) (res.2.getD i 0) ∧ InChain (res.2.getD i 0)) ∧
         MemEqOutside (mdMemRanges spT) s t) ∧
        c.steps ≤ 32283666 ∧
        c.cycles ≤ 33804066 + 760200 * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = 760200 ∧ c.calls = 760200) := by
  set spM : Word := spT + 18446744073709551568#64 with hspMDef
  have hspM_toNat : spM.toNat = spT.toNat - 48 := bv_spT_neg48_toNat spT hspLo hspHi
  have hspMLo : 0x10000 + 48 ≤ spM.toNat := by omega
  have hspMHi : spM.toNat + 48 ≤ RODATA_LO := by omega
  have hspMAl : spM.toNat % 8 = 0 := by omega
  obtain ⟨u0, hstI, hu0pc, hu0_2, hu0_4, hu0_23, hro0, hmidRk0, hfr0, hfr8, hfr16, hfr32, hsrc0, hregI, hmemI⟩ :=
    mdInit_steps pos path53 midRanks src hsrcLen spT hspLo hspHi hspAl s hpc hsp hx4 hx23 hro hmidRk hsrc
  have hgo := mdRowsGo_spec pos path53 midRanks hpos hpath spM hspMLo hspMHi hspMAl
    R_MID (le_refl _) src [] (by change src.length = W_FULL; exact hsrcLen) (by simp) u0
    hu0pc hu0_2 hu0_4 hu0_23 hro0 hmidRk0 (fun _ => hfr0) hfr8 hfr16 hfr32 hsrc0 (by intro i hi; simp at hi)
  have h1 := simRun_steps_then_cost hstI hgo
  have hsubD : CodeAt signImage 0x2404#64 mdBlkMidDone := md_code_sub (lo := 301) (len := 1) (by decide)
  have h2 := simRun_then_steps_cost h1 (k := 1) (cyc := 1)
    (f := fun u => mdSymMidDone.res.st.toState u (mdSymMidDone.res.pc.eval u))
    (fun u _ ⟨hupc, _⟩ => Steps.of_eq (symRun_sound mdSymMidDone hsubD u hupc trivial) rfl rfl)
  refine h2.conseq md_steps_le ?_
  rintro t res c ⟨u, ⟨_, hu2, hu4, hu23, hreg0u, hlen1, hrcu, hlen2, hsavu, hmem0u⟩, rfl, hst, hcyc, hblk, hcal⟩ _
  have hregD : RegsPreserved [.x2] u (mdSymMidDone.res.st.toState u (mdSymMidDone.res.pc.eval u)) :=
    SymState.regsPreserved mdPresMidDone u _
  have hmemD : ∀ a, (mdSymMidDone.res.st.toState u (mdSymMidDone.res.pc.eval u)).getMem a = u.getMem a :=
    SymState.memEq_of_nil mdNilMidDone u _
  have ⟨hregAll, hreg2⟩ := md_hregAll spT s u0 u hsp hregI hreg0u hu2
  have mI := md_mI spT hspLo hspHi s u0 hmemI
  have m0u := md_m0u spT hspLo hspHi u0 u hmem0u
  have hmemAll : MemEqOutside (mdMemRanges spT) s (mdSymMidDone.res.st.toState u (mdSymMidDone.res.pc.eval u)) :=
    fun a ha => (hmemD a).trans ((m0u a ha).trans (mI a ha))
  have ⟨hst', hcyc', hblk', hcal'⟩ := md_costs c hst hcyc hblk hcal
  refine ⟨⟨by simp only [SymState.toState_pc, mdSymMidDone.res, E.eval],
    hreg2,
    (hregD .x4 (by decide)).trans hu4,
    (hregD .x23 (by decide)).trans hu23,
    hregAll, hlen1,
    fun i hi => ⟨rcurSlotAt_of_frame (rs := []) (hrcu i hi).1 (fun a _ => hmemD a) (fun _ h => by cases h) (by omega), (hrcu i hi).2⟩,
    hlen2,
    fun i hi => ⟨narrSlotAt_of_frame (rs := []) (hsavu i hi).1 (fun a _ => hmemD a) (fun _ h => by cases h) (by omega), (hsavu i hi).2⟩,
    hmemAll⟩,
    hst', hcyc', hblk', hcal'⟩

end ShrincsGolfCandidate.Cubic3S.Machine.FtsSignMid
