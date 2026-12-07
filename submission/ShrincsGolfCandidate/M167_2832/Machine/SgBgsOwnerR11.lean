import ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon

/-!
# `M167_2832` BGS Owner Round-11 Leaves (`SgBgsOwnerR11.lean`)

Proves round-11 pair generation (`bbo_r11_one_p`, `37..119`) and full round-11 leaf
generation (`bbo_r11_leaves_spec`, `36..121`) matching `Scheme.bgsRound11LeavesM`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgBgsOwnerR11

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private def r11PairIdeal (skSeed : BitVec 128) (pos owner p d2 : Nat) (activeLeaf : Option Nat) :
    OracleComp HashSpec (Node × Node × Option Node) := do
  let prf ← hQuery (wireBgsPrf pos 11 owner p skSeed)
  let s0 := seedNode (prf.extractLsb' 0 128)
  let s1 := seedNode (prf.extractLsb' 128 128)
  let save0 := if activeLeaf = some (2 * p) then some d2 else none
  let (e0, g0) ← bgsGuardWithSave pos 11 owner 2 (2 * p) (capL 2) save0 s0
  let save1 := if activeLeaf = some (2 * p + 1) then some d2 else none
  let (e1, g1) ← bgsGuardWithSave pos 11 owner 2 (2 * p + 1) (capL 2) save1 s1
  pure (e0, e1, g1.orElse (fun _ => g0))

private theorem option_orElse_none (a : Option Node) : a.orElse (fun _ => none) = a := by
  cases a <;> rfl

private theorem option_orElse_assoc (a b c : Option Node) :
    a.orElse (fun _ => b.orElse (fun _ => c)) = (a.orElse (fun _ => b)).orElse (fun _ => c) := by
  cases a <;> rfl

private theorem bgsRound11LeavesM_eq (skSeed : BitVec 128) (pos owner d2 : Nat) (activeLeaf : Option Nat) :
    bgsRound11LeavesM skSeed pos owner activeLeaf d2 2 [] none =
      (do let p0 ← r11PairIdeal skSeed pos owner 0 d2 activeLeaf
          let p1 ← r11PairIdeal skSeed pos owner 1 d2 activeLeaf
          pure ([p0.1, p0.2.1, p1.1, p1.2.1], p1.2.2.orElse (fun _ => p0.2.2))) := by
  simp only [bgsRound11LeavesM, r11PairIdeal, bind_assoc, pure_bind,
    option_orElse_none, option_orElse_assoc]
  rfl

private theorem bbo_r11_one_p {image : Image} (hc : BgsOwnerCode image)
    (skSeed : BitVec 128) (pos owner p d2 : Nat) (activeLeaf : Option Nat)
    (hpos : pos < 2 ^ 40) (how : owner < 256) (hp : p < 2) (hd2 : d2 ≤ 20)
    (hact : ∀ al, activeLeaf = some al → al < 4)
    (sp' : Word) (hsp8 : sp'.toNat % 8 = 0) (hspLo : 0xf0000 ≤ sp'.toNat) (hspHi : sp'.toNat + 144 ≤ 0x1000000)
    (s : MachineState) (hpc : s.pc = SG_PC_bgs_build_owner + 0x90#64)
    (hsk : SkSeedInMem s skSeed)
    (hsp : s.getReg .x2 = sp')
    (h19 : s.getReg .x19 = optActiveWord activeLeaf)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (h22 : s.getReg .x22 = BitVec.ofNat 64 p)
    (hd2mem : activeLeaf.isSome = true → s.getMem (ADDR_BGS_DIGS + 16#64) = BitVec.ofNat 64 d2) :
    let lf0 := 2 * p; let lf1 := 2 * p + 1
    SimRun image s (r11PairIdeal skSeed pos owner p d2 activeLeaf) 1130
      (fun t res c =>
        t.pc = SG_PC_bgs_build_owner + (if p = 0 then 0x90#64 else 0x1cc#64) ∧
        t.getReg .x22 = BitVec.ofNat 64 (p + 1) ∧
        RegsPreserved bboLeafClob s t ∧
        MemEqOutside (bboR11PRange sp' p activeLeaf.isSome) s t ∧
        NodeAt t (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * lf0)) res.1 ∧
        NodeAt t (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * lf1)) res.2.1 ∧
        (∀ g, res.2.2 = some g → NodeAt t ADDR_NARR g) ∧
        (activeLeaf ≠ some lf0 → activeLeaf ≠ some lf1 → res.2.2 = none ∧ ∀ a, 0x2000 ≤ a.toNat → a.toNat < 0x2018 → t.getMem a = s.getMem a) ∧
        (activeLeaf = some lf0 ∨ activeLeaf = some lf1 → res.2.2.isSome = true) ∧
        c.steps ≤ 1130 ∧
        c.cycles ≤ 1130 + 41 * ORACLE_QUERY_RISCV_CYCLES) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set base := SG_PC_bgs_build_owner
  set lf0 := 2 * p; set lf1 := 2 * p + 1
  unfold r11PairIdeal
  -- 1. bboR11Prf (`37..56`) + ecall (`57`)
  have hblkPrf := symRun_reloc bboR11PrfSym bboIndepR11Prf (CodeAt.sub hc.bbo 36 19 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, bboR11PrfSym.res, Oblig.holds, Addr.eval, E.eval])
  set s1 := bboR11PrfSym.res.st.toState s (bboR11PrfSym.res.pc.eval s + ((base + 0x90#64) - 0x1000#64))
  have hs1pc : s1.pc = base + 0xdc#64 := by
    rw [SymState.toState_pc]; dsimp only [bboR11PrfSym.res, E.eval]
    exact bv_reloc_off base 0x90#64 0x104c#64 0xdc#64 (by decide)
  have hs1pr : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] s s1 := regsPreserved_of_sym bboPresR11Prf s _
  have hs1m : MemEqOutside hashBufRange s s1 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [bboR11PrfSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
      dsimp only [Addr.eval, E.eval]; intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> simp at h)
  have hf_ec : fetch image s1 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hc.bbo 55 0x00000073#32 rfl s1 hs1pc, decode_ecall]
  have hs1_5 : s1.getReg .x5 = 0#64 := by rw [SymState.toState_getReg]; rfl
  have hs1_10 : s1.getReg .x10 = ADDR_HBUF := by rw [SymState.toState_getReg]; rfl
  have hs1_11 : s1.getReg .x11 = 64#64 := by rw [SymState.toState_getReg]; rfl
  have hs1_12 : s1.getReg .x12 = ADDR_HOUT := by rw [SymState.toState_getReg]; rfl
  have hv := hashArgumentsValid_of s1 ADDR_HBUF ADDR_HOUT 1 hs1_10 hs1_11 hs1_12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput s1 = wireBgsPrf pos 11 owner p skSeed := by
    unfold wireBgsPrf wirePrf
    apply hashInput_eq_mkQuery s1 ADDR_HBUF 1 le_rfl _ hs1_10 hs1_11 (by decide) (by decide)
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [SymState.toState_getMem]; dsimp only [bboR11PrfSym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide),
          sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide),
          sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide),
          sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide),
          sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide),
          sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide),
          sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide),
          sgMemEval_cons_eq (by dsimp only [Addr.eval]; decide)]
      dsimp only [E.eval, BinOp.eval]
      rw [h22, sh_16]; exact packHdr0_bgsPrf p (by omega)
    · rw [SymState.toState_getMem]; dsimp only [bboR11PrfSym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide),
          sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide),
          sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide),
          sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide),
          sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide),
          sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide),
          sgMemEval_cons_eq (by dsimp only [Addr.eval]; decide)]
      dsimp only [E.eval]; exact h20
    · rw [SymState.toState_getMem]; dsimp only [bboR11PrfSym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide),
          sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide),
          sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide),
          sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide),
          sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide),
          sgMemEval_cons_eq (by dsimp only [Addr.eval]; decide)]
      dsimp only [E.eval, Addr.eval]; exact hsk.1
    · rw [SymState.toState_getMem]; dsimp only [bboR11PrfSym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide),
          sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide),
          sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide),
          sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide),
          sgMemEval_cons_eq (by dsimp only [Addr.eval]; decide)]
      dsimp only [E.eval, Addr.eval]; exact hsk.2
    · rw [SymState.toState_getMem]; dsimp only [bboR11PrfSym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide),
          sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide),
          sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide),
          sgMemEval_cons_eq (by dsimp only [Addr.eval]; decide)]; rfl
    · rw [SymState.toState_getMem]; dsimp only [bboR11PrfSym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide),
          sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide),
          sgMemEval_cons_eq (by dsimp only [Addr.eval]; decide)]; rfl
    · rw [SymState.toState_getMem]; dsimp only [bboR11PrfSym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide),
          sgMemEval_cons_eq (by dsimp only [Addr.eval]; decide)]; rfl
    · rw [SymState.toState_getMem]; dsimp only [bboR11PrfSym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval]; decide)]; rfl
  have hhash := SimRun.steps_then hblkPrf (SimRun.of_hash hf_ec hs1_5 hv hq)
  -- 2. Bind prf -> PostP (`58..62`) + j=0 + j=1 + PNext (`117..119`)
  have hbind := hhash.bind
    (ideal₂ := fun prf => do
      let s0 := seedNode (prf.extractLsb' 0 128)
      let s1 := seedNode (prf.extractLsb' 128 128)
      let save0 := if activeLeaf = some (2 * p) then some d2 else none
      let (e0, g0) ← bgsGuardWithSave pos 11 owner 2 (2 * p) (capL 2) save0 s0
      let save1 := if activeLeaf = some (2 * p + 1) then some d2 else none
      let (e1, g1) ← bgsGuardWithSave pos 11 owner 2 (2 * p + 1) (capL 2) save1 s1
      pure (e0, e1, g1.orElse (fun _ => g0)))
    (m₂ := 5 + 545 + 545 + 3)
    (P₂ := fun _ prf _ t res c2 =>
      t.pc = base + (if p = 0 then 0x90#64 else 0x1cc#64) ∧
      t.getReg .x22 = BitVec.ofNat 64 (p + 1) ∧
      RegsPreserved bboLeafClob s t ∧
      MemEqOutside (bboR11PRange sp' p activeLeaf.isSome) s t ∧
      NodeAt t (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * lf0)) res.1 ∧
      NodeAt t (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * lf1)) res.2.1 ∧
      (∀ g, res.2.2 = some g → NodeAt t ADDR_NARR g) ∧
      (activeLeaf ≠ some lf0 → activeLeaf ≠ some lf1 → res.2.2 = none ∧ ∀ a, 0x2000 ≤ a.toNat → a.toNat < 0x2018 → t.getMem a = s.getMem a) ∧
      (activeLeaf = some lf0 ∨ activeLeaf = some lf1 → res.2.2.isSome = true) ∧
      c2.steps ≤ 1098 ∧
      c2.cycles ≤ 1098 + 40 * ORACLE_QUERY_RISCV_CYCLES)
    (fun s2 prf _ hP1 _ => by
      obtain ⟨c1', ⟨rfl, rfl⟩, _, rfl⟩ := hP1
      have hw := writeHash_getMem_words s1 prf; rw [hs1_12] at hw
      have hs2pc : (writeHash s1 prf).pc = base + 0xe0#64 := by rw [writeHash_pc, hs1pc]; decide
      have hs2_sp : (writeHash s1 prf).getReg .x2 = sp' := by rw [writeHash_getReg]; exact (hs1pr .x2 (by simp)).trans hsp
      have hs2_12 : (writeHash s1 prf).getReg .x12 = ADDR_HOUT := by rw [writeHash_getReg]; exact hs1_12
      have hsp120 : (sp' + 120#64).toNat = sp'.toNat + 120 := by
        rw [BitVec.toNat_add, show (120#64 : Word).toNat = 120 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hsp128 : (sp' + 128#64).toNat = sp'.toNat + 128 := by
        rw [BitVec.toNat_add, show (128#64 : Word).toNat = 128 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hblkPP := symRun_reloc bboR11PostPSym bboIndepR11PostP (CodeAt.sub hc.bbo 56 5 (by decide)) (writeHash s1 prf) hs2pc
        (by dsimp only [Result.obligs, Oblig.all, bboR11PostPSym.res, Oblig.holds, Addr.eval, E.eval]
            rw [hs2_sp, hs2_12]
            exact ⟨bgsAccessValid8 (by rw [hsp128]; omega) (by rw [hsp128]; omega),
                   bgsAccessValid8 (by rw [hsp120]; omega) (by rw [hsp120]; omega),
                   by decide, by decide⟩)
      set s3 := bboR11PostPSym.res.st.toState (writeHash s1 prf) (bboR11PostPSym.res.pc.eval (writeHash s1 prf) + ((base + 0xe0#64) - 0x1000#64))
      have hs3pc : s3.pc = base + 0xf4#64 := by
        rw [SymState.toState_pc]; dsimp only [bboR11PostPSym.res, E.eval]
        exact bv_reloc_off base 0xe0#64 0x1014#64 0xf4#64 (by decide)
      have hs3pr2 : RegsPreserved [.x5, .x6, .x23] (writeHash s1 prf) s3 := regsPreserved_of_sym bboPresR11PostP (writeHash s1 prf) _
      have hs3pr : RegsPreserved bboR11JClob s s3 :=
        (hs1pr.sgWeaken (by decide)).sgComp
          ((show RegsPreserved bboR11JClob s1 (writeHash s1 prf) from fun r _ => writeHash_getReg s1 prf r).sgComp
            (hs3pr2.sgWeaken (by decide)))
      have hs2m : MemEqOutside hashBufRange s (writeHash s1 prf) := fun a ha => by
        have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
        rw [writeHash_getMem_ne s1 prf a]
        · exact hs1m a ha
        all_goals (rw [hs1_12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
      have hs3m2 : MemEqOutside [(sp'.toNat + 120, sp'.toNat + 136)] (writeHash s1 prf) s3 := by
        apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [bboR11PostPSym.res] at hkv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl <;> (
          dsimp only [Addr.eval, E.eval]; rw [hs2_sp]; intro heq; subst heq
          rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; (first | rw [hsp120] at h | rw [hsp128] at h); omega))
      have hne120 : sp' + 120#64 ≠ sp' + 128#64 := fun h => by
        have := congrArg BitVec.toNat h; rw [hsp120, hsp128] at this; omega
      have hs3_sd1_0 : s3.getMem (sp' + 120#64) = (prf.extractLsb' 128 128).extractLsb' 0 64 := by
        rw [SymState.toState_getMem]; dsimp only [bboR11PostPSym.res]
        rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs2_sp]; exact hne120),
            sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs2_sp])]
        dsimp only [E.eval, Addr.eval, BinOp.eval]; rw [hs2_12, hw.2.2.1]
        have h := (seedNode_extract256_hi prf).1; rw [(seedNode_parts _).1] at h; exact h.symm
      have hs3_sd1_8 : s3.getMem (sp' + 128#64) = (prf.extractLsb' 128 128).extractLsb' 64 64 := by
        rw [SymState.toState_getMem]; dsimp only [bboR11PostPSym.res]
        rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs2_sp])]
        dsimp only [E.eval, Addr.eval, BinOp.eval]; rw [hs2_12, hw.2.2.2]
        have h := (seedNode_extract256_hi prf).2.1; rw [(seedNode_parts _).2.1] at h; exact h.symm
      have hs3_sd0 : s3.getMem ADDR_HOUT = (prf.extractLsb' 0 128).extractLsb' 0 64 ∧
          s3.getMem (ADDR_HOUT + 8#64) = (prf.extractLsb' 0 128).extractLsb' 64 64 := by
        have h0 := (seedNode_extract256_lo prf).1; rw [(seedNode_parts _).1] at h0
        have h1 := (seedNode_extract256_lo prf).2.1; rw [(seedNode_parts _).2.1] at h1
        refine ⟨(hs3m2 _ (by intro r hr; simp at hr; subst hr; left; simp [ADDR_HOUT]; omega)).trans (hw.1.trans h0.symm),
                (hs3m2 _ (by intro r hr; simp at hr; subst hr; left; simp [ADDR_HOUT]; omega)).trans (hw.2.1.trans h1.symm)⟩
      have hs3_d2 : activeLeaf.isSome = true → s3.getMem (ADDR_BGS_DIGS + 16#64) = BitVec.ofNat 64 d2 := fun ha =>
        (hs3m2 _ (by intro r hr; simp at hr; subst hr; left; simp [ADDR_BGS_DIGS]; omega)).trans
          ((hs2m _ (by intro r hr; simp [hashBufRange] at hr; subst hr; right; simp [ADDR_BGS_DIGS])).trans (hd2mem ha))
      -- j = 0
      have hj0 := bbo_r11_one_j hc pos owner p 0 d2 activeLeaf (prf.extractLsb' 0 128) hpos how hp (by decide) hd2 hact
        sp' hsp8 hspLo hspHi s3 hs3pc
        ((hs3pr .x2 (by decide)).trans hsp) ((hs3pr .x19 (by decide)).trans h19)
        ((hs3pr .x20 (by decide)).trans h20) ((hs3pr .x22 (by decide)).trans h22)
        (by rw [SymState.toState_getReg]; rfl) (by simp [hs3_sd0]) (fun h => hs3_d2 (by rw [h]; rfl))
      have hj0' := SimRun.steps_then hblkPP hj0
      -- Bind (e0, g0) -> j = 1 -> PNext (`117..119`)
      have hj1b := hj0'.bind
        (ideal₂ := fun r0 => do
          let save1 := if activeLeaf = some (2 * p + 1) then some d2 else none
          let (e1, g1) ← bgsGuardWithSave pos 11 owner 2 (2 * p + 1) (capL 2) save1 (seedNode (prf.extractLsb' 128 128))
          pure (r0.1, e1, g1.orElse (fun _ => r0.2)))
        (m₂ := 545 + 3)
        (P₂ := fun _ r0 _ t res c2 =>
          t.pc = base + (if p = 0 then 0x90#64 else 0x1cc#64) ∧
          t.getReg .x22 = BitVec.ofNat 64 (p + 1) ∧
          RegsPreserved bboLeafClob s t ∧
          MemEqOutside (bboR11PRange sp' p activeLeaf.isSome) s t ∧
          NodeAt t (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * lf0)) res.1 ∧
          NodeAt t (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * lf1)) res.2.1 ∧
          (∀ g, res.2.2 = some g → NodeAt t ADDR_NARR g) ∧
          (activeLeaf ≠ some lf0 → activeLeaf ≠ some lf1 → res.2.2 = none ∧ ∀ a, 0x2000 ≤ a.toNat → a.toNat < 0x2018 → t.getMem a = s.getMem a) ∧
          (activeLeaf = some lf0 ∨ activeLeaf = some lf1 → res.2.2.isSome = true) ∧
          c2.steps ≤ 548 ∧
          c2.cycles ≤ 548 + 20 * ORACLE_QUERY_RISCV_CYCLES)
        (fun s4 r0 _ hP4 _ => by
          obtain ⟨c4', ⟨hs4pc, hs4_23, hs4pr3, hs4m3, hs4nd0, hs4g0, hr0_none, hr0_some, _, _⟩, _, rfl⟩ := hP4
          simp only [↓reduceIte, Nat.add_zero] at hs4pc hs4m3 hs4nd0 hr0_none hr0_some
          have hs4pr : RegsPreserved bboR11JClob s s4 := hs3pr.sgComp hs4pr3
          have hdisj_sp : ∀ rng ∈ (if activeLeaf = some lf0 then [(0x1000, 0x1060), (0x2000, 0x2018), (0x5c200 + 32 * lf0, 0x5c200 + 32 * lf0 + 24)]
              else [(0x1000, 0x1060), (0x5c200 + 32 * lf0, 0x5c200 + 32 * lf0 + 24)]), rng.2 ≤ sp'.toNat + 120 := by
            intro rng hrng; split_ifs at hrng <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            · rcases hrng with rfl | rfl | rfl <;> omega
            · rcases hrng with rfl | rfl <;> omega
          have hs4_sd1 : s4.getMem (sp' + 120#64) = (prf.extractLsb' 128 128).extractLsb' 0 64 ∧
              s4.getMem (sp' + 128#64) = (prf.extractLsb' 128 128).extractLsb' 64 64 :=
            ⟨(hs4m3 _ (fun r hr => Or.inr (by have := hdisj_sp r hr; rw [hsp120]; omega))).trans hs3_sd1_0,
             (hs4m3 _ (fun r hr => Or.inr (by have := hdisj_sp r hr; rw [hsp128]; omega))).trans hs3_sd1_8⟩
          have hs4_d2 : activeLeaf = some lf1 → s4.getMem (ADDR_BGS_DIGS + 16#64) = BitVec.ofNat 64 d2 := fun ha =>
            (hs4m3 (ADDR_BGS_DIGS + 16#64) (fun r hr => by
              split_ifs at hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              · rcases hr with rfl | rfl | rfl <;> [right; left; left] <;> (simp [ADDR_BGS_DIGS]; try omega)
              · rcases hr with rfl | rfl <;> [right; left] <;> (simp [ADDR_BGS_DIGS]; try omega))).trans (hs3_d2 (by rw [ha]; rfl))
          have hj1 := bbo_r11_one_j hc pos owner p 1 d2 activeLeaf (prf.extractLsb' 128 128) hpos how hp (by decide) hd2 hact
            sp' hsp8 hspLo hspHi s4 hs4pc
            ((hs4pr .x2 (by decide)).trans hsp) ((hs4pr .x19 (by decide)).trans h19)
            ((hs4pr .x20 (by decide)).trans h20) ((hs4pr .x22 (by decide)).trans h22)
            hs4_23 (by simp [hs4_sd1]) hs4_d2
          have hj1_p := hj1.map (fun r1 => (r0.1, r1.1, r1.2.orElse (fun _ => r0.2)))
          have hfin := hj1_p.then_steps_var (M := 3)
            (Q := fun t res c2 =>
              t.pc = base + (if p = 0 then 0x90#64 else 0x1cc#64) ∧
              t.getReg .x22 = BitVec.ofNat 64 (p + 1) ∧
              RegsPreserved bboLeafClob s t ∧
              MemEqOutside (bboR11PRange sp' p activeLeaf.isSome) s t ∧
              NodeAt t (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * lf0)) res.1 ∧
              NodeAt t (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * lf1)) res.2.1 ∧
              (∀ g, res.2.2 = some g → NodeAt t ADDR_NARR g) ∧
              (activeLeaf ≠ some lf0 → activeLeaf ≠ some lf1 → res.2.2 = none ∧ ∀ a, 0x2000 ≤ a.toNat → a.toNat < 0x2018 → t.getMem a = s.getMem a) ∧
              (activeLeaf = some lf0 ∨ activeLeaf = some lf1 → res.2.2.isSome = true) ∧
              c2.steps ≤ 548 ∧
              c2.cycles ≤ 548 + 20 * ORACLE_QUERY_RISCV_CYCLES)
            (fun s5 res c5 hP5 _ => by
              obtain ⟨r1, ⟨hs5pc, _, hs5pr4, hs5m4, hs5nd1, hs5g1, hr1_none, hr1_some, hst5, hcyc5⟩, rfl⟩ := hP5
              simp only [show ¬ (1 = 0) by decide, ↓reduceIte] at hs5pc
              have hs5pr : RegsPreserved bboR11JClob s s5 := hs4pr.sgComp hs5pr4
              have hs5_22 : s5.getReg .x22 = BitVec.ofNat 64 p := (hs5pr .x22 (by decide)).trans h22
              have hblkPN := symRun_reloc bboR11PNextSym bboIndepR11PNext (CodeAt.sub hc.bbo 112 3 (by decide)) s5 hs5pc (by trivial)
              set t := bboR11PNextSym.res.st.toState s5 (bboR11PNextSym.res.pc.eval s5 + ((base + 0x1c0#64) - 0x1000#64))
              have hp1 : s5.getReg .x22 + 1#64 = BitVec.ofNat 64 (p + 1) := by
                rw [hs5_22, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
              have htpc : t.pc = base + (if p = 0 then 0x90#64 else 0x1cc#64) := by
                rw [SymState.toState_pc]; dsimp only [bboR11PNextSym.res]
                rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
                · rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hp1]; decide)]
                  dsimp only [E.eval]; exact bv_reloc_off base 0x1c0#64 0x0ed0#64 0x90#64 (by decide)
                · rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hp1]; decide)]
                  dsimp only [E.eval]; exact bv_reloc_off base 0x1c0#64 0x100c#64 0x1cc#64 (by decide)
              have htm5 : MemEqOutside [] s5 t := memEqOutside_of_sym_empty bboMemR11PNext s5 _
              have htpr : RegsPreserved bboLeafClob s t :=
                (hs5pr.sgWeaken (by decide)).sgComp ((regsPreserved_of_sym bboPresR11PNext s5 _).sgWeaken (by decide))
              have hsub_rng : ∀ (lf' : Nat), 2 * p ≤ lf' → lf' ≤ 2 * p + 1 →
                  ∀ rng ∈ (if activeLeaf = some lf' then [(0x1000, 0x1060), (0x2000, 0x2018), (0x5c200 + 32 * lf', 0x5c200 + 32 * lf' + 24)]
                           else [(0x1000, 0x1060), (0x5c200 + 32 * lf', 0x5c200 + 32 * lf' + 24)]),
                    ∃ rng2 ∈ bboR11PRange sp' p activeLeaf.isSome, rng2.1 ≤ rng.1 ∧ rng.2 ≤ rng2.2 := by
                intro lf' hlo hhi rng hrng
                unfold bboR11PRange
                by_cases ha : activeLeaf = some lf'
                · rw [if_pos ha] at hrng; rw [ha, Option.isSome_some, if_pos rfl]
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                  rcases hrng with rfl | rfl | rfl
                  · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
                  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩
                  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), by omega, by omega⟩
                · rw [if_neg ha] at hrng
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                  rcases hrng with rfl | rfl
                  · split_ifs <;> exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
                  · split_ifs
                    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), by omega, by omega⟩
                    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by omega, by omega⟩
              have htm : MemEqOutside (bboR11PRange sp' p activeLeaf.isSome) s t := by
                have hm_s_2 : MemEqOutside (bboR11PRange sp' p activeLeaf.isSome) s (writeHash s1 prf) :=
                  hs2m.sgWeaken (by intro r hr; simp only [hashBufRange, List.mem_singleton] at hr; subst hr
                                    unfold bboR11PRange; split_ifs <;> exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩)
                have hm_2_3 : MemEqOutside (bboR11PRange sp' p activeLeaf.isSome) (writeHash s1 prf) s3 :=
                  hs3m2.sgWeaken (by intro r hr; simp only [List.mem_singleton] at hr; subst hr
                                     unfold bboR11PRange; split_ifs
                                     · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), le_rfl, le_rfl⟩
                                     · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), le_rfl, le_rfl⟩)
                exact (((hm_s_2.trans hm_2_3).trans (hs4m3.sgWeaken (hsub_rng lf0 (by omega) (by omega)))).trans
                  (hs5m4.sgWeaken (hsub_rng lf1 (by omega) (by omega)))).trans (sgMemEq_nil_weaken htm5)
              have ht_nd0 : NodeAt t (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * lf0)) r0.1 := by
                have hc0 : (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * lf0)).toNat = 0x5c200 + 32 * lf0 := by
                  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_BGS_CUR]; omega
                have hc08 : (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * lf0) + 8#64).toNat = 0x5c200 + 32 * lf0 + 8 := by
                  rw [BitVec.toNat_add, hc0]; simp; omega
                have hc016 : (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * lf0) + 16#64).toNat = 0x5c200 + 32 * lf0 + 16 := by
                  rw [BitVec.toNat_add, hc0]; simp; omega
                exact (hs4nd0.of_memEqOutside hs5m4
                  (fun r hr => by split_ifs at hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                  · rcases hr with rfl | rfl | rfl <;> [right; right; left] <;> (rw [hc0]; omega)
                                  · rcases hr with rfl | rfl <;> [right; left] <;> (rw [hc0]; omega))
                  (fun r hr => by split_ifs at hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                  · rcases hr with rfl | rfl | rfl <;> [right; right; left] <;> (rw [hc08]; omega)
                                  · rcases hr with rfl | rfl <;> [right; left] <;> (rw [hc08]; omega))
                  (fun r hr => by split_ifs at hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                  · rcases hr with rfl | rfl | rfl <;> [right; right; left] <;> (rw [hc016]; omega)
                                  · rcases hr with rfl | rfl <;> [right; left] <;> (rw [hc016]; omega))).of_memEqOutside htm5 (by simp) (by simp) (by simp)
              have ht_nd1 : NodeAt t (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * lf1)) r1.1 :=
                hs5nd1.of_memEqOutside htm5 (by simp) (by simp) (by simp)
              have ht_guard : ∀ g, r1.2.orElse (fun _ => r0.2) = some g → NodeAt t ADDR_NARR g := by
                intro g hg
                cases hr1 : r1.2 with
                | some g1 =>
                  rw [hr1] at hg; simp only [Option.orElse_some, Option.some.injEq] at hg; subst hg
                  exact (hs5g1 g1 hr1).of_memEqOutside htm5 (by simp) (by simp) (by simp)
                | none =>
                  rw [hr1] at hg; simp only [Option.orElse_none] at hg
                  have hne1 : activeLeaf ≠ some lf1 := fun h => by have := hr1_some h; rw [hr1] at this; simp at this
                  have hm5_narr := (hs4g0 g hg).of_memEqOutside hs5m4
                    (fun r hr => by rw [if_neg hne1] at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                    rcases hr with rfl | rfl <;> [right; left] <;> (simp [ADDR_NARR]; try omega))
                    (fun r hr => by rw [if_neg hne1] at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                    rcases hr with rfl | rfl <;> [right; left] <;> (simp [ADDR_NARR]; try omega))
                    (fun r hr => by rw [if_neg hne1] at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                    rcases hr with rfl | rfl <;> [right; left] <;> (simp [ADDR_NARR]; try omega))
                  exact hm5_narr.of_memEqOutside htm5 (by simp) (by simp) (by simp)
              have ht_no_narr : activeLeaf ≠ some lf0 → activeLeaf ≠ some lf1 →
                  r1.2.orElse (fun _ => r0.2) = none ∧ ∀ a, 0x2000 ≤ a.toNat → a.toNat < 0x2018 → t.getMem a = s.getMem a := fun hne0 hne1 => by
                refine ⟨by rw [hr1_none hne1, Option.orElse_none, hr0_none hne0], fun a ha1 ha2 => ?_⟩
                rw [htm5 a (by simp),
                    hs5m4 a (fun r hr => by rw [if_neg hne1] at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                            rcases hr with rfl | rfl <;> [right; left] <;> omega),
                    hs4m3 a (fun r hr => by rw [if_neg hne0] at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                            rcases hr with rfl | rfl <;> [right; left] <;> omega),
                    hs3m2 a (fun r hr => by simp at hr; subst hr; left; omega),
                    hs2m a (fun r hr => by simp [hashBufRange] at hr; subst hr; right; omega)]
              have ht_some : activeLeaf = some lf0 ∨ activeLeaf = some lf1 → (r1.2.orElse (fun _ => r0.2)).isSome = true := by
                rintro (h0 | h1)
                · cases h : r1.2 with | some _ => rfl | none => exact hr0_some h0
                · have := hr1_some h1; cases h : r1.2 with | some _ => rfl | none => rw [h] at this; simp at this
              refine ⟨3, 3, t, le_rfl, hblkPN, htpc, ?_, htpr, htm, ht_nd0, ht_nd1, ht_guard, ht_no_narr, ht_some, ?_, ?_⟩
              · rw [SymState.toState_getReg]; dsimp only [bboR11PNextSym.res, RegFile.get, E.eval, BinOp.eval]; exact hp1
              · dsimp only [ExecCost.add] at *; omega
              · dsimp only [ExecCost.add] at *; omega)
          rw [bind_pure_eq_map]; exact hfin)
      refine hj1b.conseq (by dsimp only [bboR11PostPSym.res]; omega) ?_
      rintro t res c ⟨_, r0, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, _, _, hst1, hcyc1⟩, _, rfl⟩, _,
        ⟨htpc, ht22, htpr, htm, hnd0, hnd1, hgd, hnn, hsm, hst2, hcyc2⟩, _, rfl⟩ _
      refine ⟨htpc, ht22, htpr, htm, hnd0, hnd1, hgd, hnn, hsm, ?_, ?_⟩
      · dsimp only [ExecCost.add, bboR11PostPSym.res] at *; omega
      · dsimp only [ExecCost.add, bboR11PostPSym.res] at *; omega)
  refine hbind.conseq (by dsimp only [bboR11PrfSym.res]; omega) ?_
  rintro t res c ⟨_, prf, c1, c2, ⟨c1', ⟨rfl, rfl⟩, _, rfl⟩, _,
    ⟨htpc, ht22, htpr, htm, hnd0, hnd1, hgd, hnn, hsm, hst2, hcyc2⟩, _, rfl⟩ _
  have hblks : (wireBgsPrf pos 11 owner p skSeed).blocks = 1 := by
    unfold wireBgsPrf wirePrf; exact mkQuery_blocks ..
  refine ⟨htpc, ht22, htpr, htm, hnd0, hnd1, hgd, hnn, hsm, ?_, ?_⟩
  · dsimp only [ExecCost.add, bboR11PrfSym.res] at *; omega
  · rw [hblks] at *; dsimp only [ExecCost.add, bboR11PrfSym.res] at *; omega

/-- Full round-11 leaf generation (`36..121`, `base + 0x90` → `base + 0x268`):
    matches `Scheme.bgsRound11LeavesM skSeed pos owner activeLeaf d2 2 [] none`,
    populates `NodeArrayAt t ADDR_BGS_CUR 4 res.1`, sets `s6 = 4`, and saves `res.2` at `ADDR_NARR[0]`. -/
theorem bbo_r11_leaves_spec {image : Image} (hc : BgsOwnerCode image)
    (skSeed : BitVec 128) (pos owner d2 : Nat) (activeLeaf : Option Nat)
    (hpos : pos < 2 ^ 40) (how : owner < 256) (hd2 : d2 ≤ 20)
    (hact : ∀ al, activeLeaf = some al → al < 4)
    (sp' : Word) (hsp8 : sp'.toNat % 8 = 0) (hspLo : 0xf0000 ≤ sp'.toNat) (hspHi : sp'.toNat + 144 ≤ 0x1000000)
    (s : MachineState) (hpc : s.pc = SG_PC_bgs_build_owner + 0x8c#64)
    (hsk : SkSeedInMem s skSeed)
    (hsp : s.getReg .x2 = sp')
    (h19 : s.getReg .x19 = optActiveWord activeLeaf)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (hd2mem : activeLeaf.isSome = true → s.getMem (ADDR_BGS_DIGS + 16#64) = BitVec.ofNat 64 d2) :
    SimRun image s (bgsRound11LeavesM skSeed pos owner activeLeaf d2 2 [] none)
      2270
      (fun t res c =>
        t.pc = SG_PC_bgs_build_owner + 0x24c#64 ∧
        t.getReg .x22 = 4#64 ∧
        RegsPreserved bboLeafClob s t ∧
        MemEqOutside (bboR11Range sp' activeLeaf.isSome) s t ∧
        NodeArrayAt t ADDR_BGS_CUR 4 res.1 ∧
        (∀ g, res.2 = some g → NodeAt t ADDR_NARR g) ∧
        (activeLeaf.isSome = true → res.2.isSome = true) ∧
        c.steps ≤ 2270 ∧
        c.cycles ≤ 2270 + 82 * ORACLE_QUERY_RISCV_CYCLES) := by
  rw [bgsRound11LeavesM_eq]
  set base := SG_PC_bgs_build_owner
  have hblk0 := symRun_reloc bboR11InitSym bboIndepR11Init (CodeAt.sub hc.bbo 35 1 (by decide)) s hpc (by trivial)
  set s0 := bboR11InitSym.res.st.toState s (bboR11InitSym.res.pc.eval s + ((base + 0x8c#64) - 0x1000#64))
  have hs0pc : s0.pc = base + 0x90#64 := by
    rw [SymState.toState_pc]; dsimp only [bboR11InitSym.res, E.eval]
    exact bv_reloc_off base 0x8c#64 0x1004#64 0x90#64 (by decide)
  have hs0pr : RegsPreserved [.x22] s s0 := regsPreserved_of_sym bboPresR11Init s _
  have hs0m : MemEqOutside [] s s0 := memEqOutside_of_sym_empty bboMemR11Init s _
  have hp0 := SimRun.steps_then hblk0 (bbo_r11_one_p hc skSeed pos owner 0 d2 activeLeaf hpos how (by decide) hd2 hact
    sp' hsp8 hspLo hspHi s0 hs0pc
    (hsk.of_memEqOutside hs0m (by simp) (by simp))
    ((hs0pr .x2 (by simp)).trans hsp) ((hs0pr .x19 (by simp)).trans h19)
    ((hs0pr .x20 (by simp)).trans h20) (by rw [SymState.toState_getReg]; rfl)
    (fun ha => (hs0m _ (by simp)).trans (hd2mem ha)))
  have hdisj_p : ∀ (p' a : Nat), p' < 2 → (a < 0x1000 ∨ (0x1060 ≤ a ∧ a < 0x2000)) →
      ∀ rng ∈ bboR11PRange sp' p' activeLeaf.isSome, a < rng.1 ∨ rng.2 ≤ a := by
    intro p' a _ ha rng hrng; unfold bboR11PRange at hrng; split_ifs at hrng <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
    · rcases hrng with rfl | rfl | rfl | rfl <;> omega
    · rcases hrng with rfl | rfl | rfl <;> omega
  have hweak_p : ∀ p' < 2, ∀ rng ∈ bboR11PRange sp' p' activeLeaf.isSome,
      ∃ rng2 ∈ bboR11Range sp' activeLeaf.isSome, rng2.1 ≤ rng.1 ∧ rng.2 ≤ rng2.2 := by
    intro p' hp' rng hrng; unfold bboR11PRange at hrng; unfold bboR11Range
    split_ifs at hrng ⊢ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
    · rcases hrng with rfl | rfl | rfl | rfl
      · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), by omega, by omega⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), le_rfl, le_rfl⟩
    · rcases hrng with rfl | rfl | rfl
      · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by omega, by omega⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), le_rfl, le_rfl⟩
  have hcomb := hp0.bind
    (ideal₂ := fun p0 => do
      let p1 ← r11PairIdeal skSeed pos owner 1 d2 activeLeaf
      pure ([p0.1, p0.2.1, p1.1, p1.2.1], p1.2.2.orElse (fun _ => p0.2.2)))
    (m₂ := 1132)
    (P₂ := fun _ p0 _ t res c2 =>
      t.pc = base + 0x24c#64 ∧
      t.getReg .x22 = 4#64 ∧
      RegsPreserved bboLeafClob s t ∧
      MemEqOutside (bboR11Range sp' activeLeaf.isSome) s t ∧
      NodeArrayAt t ADDR_BGS_CUR 4 res.1 ∧
      (∀ g, res.2 = some g → NodeAt t ADDR_NARR g) ∧
      (activeLeaf.isSome = true → res.2.isSome = true) ∧
      c2.steps ≤ 1132 ∧
      c2.cycles ≤ 1132 + 41 * ORACLE_QUERY_RISCV_CYCLES)
    (fun s1 p0 _ hP1 _ => by
      obtain ⟨c1', ⟨hs1pc, hs1_22, hs1pr0, hs1m0, hs1nd0, hs1nd1, hs1g0, _, hs1sm, _, _⟩, _, rfl⟩ := hP1
      simp only [↓reduceIte] at hs1pc
      have hs1pr : RegsPreserved bboLeafClob s s1 := (hs0pr.sgWeaken (by decide)).sgComp hs1pr0
      have hs1m : MemEqOutside (bboR11PRange sp' 0 activeLeaf.isSome) s s1 := (sgMemEq_nil_weaken hs0m).trans hs1m0
      have hp1 := bbo_r11_one_p hc skSeed pos owner 1 d2 activeLeaf hpos how (by decide) hd2 hact
        sp' hsp8 hspLo hspHi s1 hs1pc
        (hsk.of_memEqOutside hs1m (hdisj_p 0 0x10 (by decide) (by omega)) (hdisj_p 0 0x18 (by decide) (by omega)))
        ((hs1pr .x2 (by decide)).trans hsp) ((hs1pr .x19 (by decide)).trans h19)
        ((hs1pr .x20 (by decide)).trans h20) hs1_22
        (fun ha => (hs1m (ADDR_BGS_DIGS + 16#64) (hdisj_p 0 0x1250 (by decide) (by omega))).trans (hd2mem ha))
      have hp1_m := hp1.map (fun p1 => ([p0.1, p0.2.1, p1.1, p1.2.1], p1.2.2.orElse (fun _ => p0.2.2)))
      have hfin := hp1_m.then_steps_var (M := 2)
        (Q := fun t res c2 =>
          t.pc = base + 0x24c#64 ∧
          t.getReg .x22 = 4#64 ∧
          RegsPreserved bboLeafClob s t ∧
          MemEqOutside (bboR11Range sp' activeLeaf.isSome) s t ∧
          NodeArrayAt t ADDR_BGS_CUR 4 res.1 ∧
          (∀ g, res.2 = some g → NodeAt t ADDR_NARR g) ∧
          (activeLeaf.isSome = true → res.2.isSome = true) ∧
          c2.steps ≤ 1132 ∧
          c2.cycles ≤ 1132 + 41 * ORACLE_QUERY_RISCV_CYCLES)
        (fun s2 res c2 hP2 _ => by
          obtain ⟨p1, ⟨hs2pc, _, hs2pr1, hs2m1, hs2nd2, hs2nd3, hs2g1, hs2nn, hs2sm, hst2, hcyc2⟩, rfl⟩ := hP2
          simp only [show ¬ (1 = 0) by decide, ↓reduceIte] at hs2pc
          have hblkD := symRun_reloc bboR11DoneSym bboIndepR11Done (CodeAt.sub hc.bbo 115 2 (by decide)) s2 hs2pc (by trivial)
          set t := bboR11DoneSym.res.st.toState s2 (bboR11DoneSym.res.pc.eval s2 + ((base + 0x1cc#64) - 0x1000#64))
          have htpc : t.pc = base + 0x24c#64 := by
            rw [SymState.toState_pc]; dsimp only [bboR11DoneSym.res, E.eval]
            exact bv_reloc_off base 0x1cc#64 0x1080#64 0x24c#64 (by decide)
          have htm2 : MemEqOutside [] s2 t := memEqOutside_of_sym_empty bboMemR11Done s2 _
          have htpr : RegsPreserved bboLeafClob s t :=
            (hs1pr.sgComp hs2pr1).sgComp ((regsPreserved_of_sym bboPresR11Done s2 _).sgWeaken (by decide))
          have htm : MemEqOutside (bboR11Range sp' activeLeaf.isSome) s t :=
            ((hs1m.sgWeaken (hweak_p 0 (by decide))).trans (hs2m1.sgWeaken (hweak_p 1 (by decide)))).trans (sgMemEq_nil_weaken htm2)
          have hcur01_disj : ∀ a : Nat, 0x5c200 ≤ a → a < 0x5c240 →
              ∀ rng ∈ bboR11PRange sp' 1 activeLeaf.isSome, a < rng.1 ∨ rng.2 ≤ a := by
            intro a ha1 ha2 rng hrng; unfold bboR11PRange at hrng; split_ifs at hrng <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            · rcases hrng with rfl | rfl | rfl | rfl <;> omega
            · rcases hrng with rfl | rfl | rfl <;> omega
          have ht_arr : NodeArrayAt t ADDR_BGS_CUR 4 [p0.1, p0.2.1, p1.1, p1.2.1] := by
            refine ⟨rfl, fun i hi => ?_⟩
            rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
            · exact (hs1nd0.of_memEqOutside hs2m1
                (hcur01_disj 0x5c200 (by omega) (by omega))
                (hcur01_disj 0x5c208 (by omega) (by omega))
                (hcur01_disj 0x5c210 (by omega) (by omega))).of_memEqOutside htm2 (by simp) (by simp) (by simp)
            · exact (hs1nd1.of_memEqOutside hs2m1
                (hcur01_disj 0x5c220 (by omega) (by omega))
                (hcur01_disj 0x5c228 (by omega) (by omega))
                (hcur01_disj 0x5c230 (by omega) (by omega))).of_memEqOutside htm2 (by simp) (by simp) (by simp)
            · exact hs2nd2.of_memEqOutside htm2 (by simp) (by simp) (by simp)
            · exact hs2nd3.of_memEqOutside htm2 (by simp) (by simp) (by simp)
          have ht_guard : ∀ g, p1.2.2.orElse (fun _ => p0.2.2) = some g → NodeAt t ADDR_NARR g := by
            intro g hg
            cases hp1g : p1.2.2 with
            | some g1 =>
              rw [hp1g] at hg; simp only [Option.orElse_some, Option.some.injEq] at hg; subst hg
              exact (hs2g1 g1 hp1g).of_memEqOutside htm2 (by simp) (by simp) (by simp)
            | none =>
              rw [hp1g] at hg; simp only [Option.orElse_none] at hg
              have hne2 : activeLeaf ≠ some 2 := fun h => by have := hs2sm (Or.inl h); rw [hp1g] at this; simp at this
              have hne3 : activeLeaf ≠ some 3 := fun h => by have := hs2sm (Or.inr h); rw [hp1g] at this; simp at this
              have hpres := (hs2nn hne2 hne3).2
              have hnd1 := hs1g0 g hg
              refine ⟨(htm2 _ (by simp)).trans ((hpres _ (by simp [ADDR_NARR]) (by simp [ADDR_NARR])).trans hnd1.1),
                      (htm2 _ (by simp)).trans ((hpres _ (by simp [ADDR_NARR]) (by simp [ADDR_NARR])).trans hnd1.2.1),
                      (htm2 _ (by simp)).trans ((hpres _ (by simp [ADDR_NARR]) (by simp [ADDR_NARR])).trans hnd1.2.2)⟩
          have ht_some : activeLeaf.isSome = true → (p1.2.2.orElse (fun _ => p0.2.2)).isSome = true := by
            intro ha; cases hact_eq : activeLeaf with
            | none => rw [hact_eq] at ha; simp at ha
            | some al =>
              have hal := hact al hact_eq
              rcases (show al = 0 ∨ al = 1 ∨ al = 2 ∨ al = 3 by omega) with rfl | rfl | rfl | rfl
              · cases h : p1.2.2 with | some _ => rfl | none => exact hs1sm (Or.inl hact_eq)
              · cases h : p1.2.2 with | some _ => rfl | none => exact hs1sm (Or.inr hact_eq)
              · have := hs2sm (Or.inl hact_eq); cases h : p1.2.2 with | some _ => rfl | none => rw [h] at this; simp at this
              · have := hs2sm (Or.inr hact_eq); cases h : p1.2.2 with | some _ => rfl | none => rw [h] at this; simp at this
          refine ⟨2, 2, t, le_rfl, hblkD, htpc, by rw [SymState.toState_getReg]; rfl, htpr, htm, ht_arr, ht_guard, ht_some, ?_, ?_⟩
          · dsimp only [ExecCost.add] at *; omega
          · dsimp only [ExecCost.add] at *; omega)
      rw [bind_pure_eq_map]; exact hfin)
  refine hcomb.conseq (by dsimp only [bboR11InitSym.res]; omega) ?_
  rintro t res c ⟨_, p0, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, _, _, _, hst1, hcyc1⟩, _, rfl⟩, _,
    ⟨htpc, ht22, htpr, htm, htarr, htgd, htsm, hst2, hcyc2⟩, _, rfl⟩ _
  refine ⟨htpc, ht22, htpr, htm, htarr, htgd, htsm, ?_, ?_⟩
  · dsimp only [ExecCost.add, bboR11InitSym.res] at *; omega
  · dsimp only [ExecCost.add, bboR11InitSym.res] at *; omega

end ShrincsGolfCandidate.M167_2832.Machine.SgBgsOwnerR11
