import ShrincsGolfCandidate.F139_2846.Machine.KeygenSeedCall
import ShrincsGolfCandidate.F139_2846.Machine.KeygenSeedMix
import ShrincsGolfCandidate.F139_2846.Machine.KeygenLeafLoop

namespace ShrincsGolfCandidate.F139_2846.Machine.KeygenSeedWrapper

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.KeygenSeedMix
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt)

set_option maxRecDepth 8000

shrincs_block enterBlock := symRun {} keygen_block_1334 0x1334#64 9
shrincs_block setupBlock := symRun {} keygen_block_13a4 0x13a4#64 7
shrincs_block returnBlock := symRun {} keygen_block_1404 0x1404#64 6

private abbrev savedReg : Fin 3 → Reg := ![.x9, .x8, .x1]

private def SavedAt (s caller : MachineState) (p : Word) : Prop :=
  ∀ i : Fin 3, s.getMem (p + BitVec.ofNat 64 (8 + 8 * i.val)) = caller.getReg (savedReg i)

def StackValid (p : Word) : Prop :=
  0x1320 ≤ p.toNat ∧ p.toNat % 8 = 0 ∧ p.toNat + 560 ≤ MEMORY_BYTES

private abbrev allocClobbers : List Reg := [.x1, .x2, .x8, .x9]
abbrev clobbers : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
  .x28, .x29, .x30]

def frame (p : Word) : List (Nat × Nat) :=
  [(0x1000, 0x11a0), (p.toNat, p.toNat + 560)]

private theorem wordAt (p : Word) (hp : StackValid p) (i : Fin 3) :
    accessValid (p + BitVec.ofNat 64 (8 + 8 * i.val)) 8 = true := by
  have ha := hp.2.1
  have hh := hp.2.2
  have hi := i.isLt
  unfold MEMORY_BYTES at hh
  apply accessValid_of_nat <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat, MEMORY_BYTES] <;> omega

private theorem toNat_add_small (p : Word) (hp : StackValid p) (n : Nat) (hn : n ≤ 560) :
    (p + BitVec.ofNat 64 n).toNat = p.toNat + n := by
  have hh := hp.2.2
  unfold MEMORY_BYTES at hh
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem enter (s : MachineState) (p : Word) (hp : StackValid p)
    (hpc : s.pc = keygen_pc_wots_seeds) (hsp : s.getReg .x2 = p + 32#64) :
    ∃ t, Steps keygenImage s 8 8 t ∧ t.pc = keygen_pc_wots_seed_pairs ∧
      t.getReg .x1 = 0x1354#64 ∧ t.getReg .x2 = p ∧ t.getReg .x8 = s.getReg .x11 ∧
      t.getReg .x9 = s.getReg .x10 ∧ SavedAt t s p ∧
      RegsPreserved allocClobbers s t ∧ MemEqOutside [(p.toNat, p.toNat + 32)] s t := by
  have hNew : s.getReg .x2 + 0xffffffffffffffe0#64 = p := by
    rw [hsp, BitVec.add_assoc]
    exact BitVec.add_zero _
  have ho : enterBlock.res.obligs s := by
    have h0 := wordAt p hp 0
    have h1 := wordAt p hp 1
    have h2 := wordAt p hp 2
    simpa [Result.obligs, enterBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp,
      BitVec.add_assoc] using And.intro h0 (And.intro h1 h2)
  let t := enterBlock.res.toState s
  refine ⟨t, symRun_sound enterBlock codeAt_keygen_block_1334 s hpc ho, rfl,
    rfl, hNew, rfl, rfl, ?_, Base.SymState.regsPreserved (st := enterBlock.res.st) rfl s _, ?_⟩
  · intro j
    have hAdd (x y : Word) : p + x = p + y ↔ x = y :=
      ⟨word_add_cancel_left, congrArg (p + ·)⟩
    fin_cases j <;> simp (config := {decide := true}) [t, enterBlock.res, memEval, Addr.eval,
      E.eval, savedReg, hsp, BitVec.add_assoc, hAdd]
  · apply SymState.memEqOutside
    intro kv hk w hw
    have h := hw (p.toNat, p.toNat + 32) (by simp)
    simp only [enterBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;>
      simp [Addr.eval, E.eval, hsp, BitVec.add_assoc] <;> intro he
    all_goals
      have hh := hp.2.2
      unfold MEMORY_BYTES at hh
      simp only [he, BitVec.toNat_add, BitVec.toNat_ofNat] at h
      omega

private theorem asSeeds {s : MachineState} {p : Word} {pairs : Fin 10 → BitVec 256}
    (h : KeygenSeedLoop.PairsAt s p pairs) :
    SeedsAt s p 0 20 (fun c => seedNodeC (seedHalf pairs c)) := by
  intro i
  let j : Fin 10 := ⟨i.val / 2, by have := i.isLt; omega⟩
  have hj : i.val / 2 % 10 = j.val := by have := i.isLt; dsimp [j]; omega
  obtain ⟨h0, h1⟩ := h j
  simp only [Nat.zero_add, seedHalf, hj]
  by_cases hi : i.val % 2 = 0
  · have hAddr : 24 * i.val = 48 * j.val := by dsimp [j]; omega
    simpa [hi, hAddr, seedNodeCFromPair] using h0
  · have hAddr : 24 * i.val = 48 * j.val + 24 := by dsimp [j]; omega
    simp only [hi, if_false, hAddr, ← bv_ofNat_add, ← BitVec.add_assoc]
    simpa [seedNodeCFromPair] using h1

private theorem mix_setup (s : MachineState) (p : Word)
    (hpc : s.pc = 0x13a4#64) (hPtr : s.getReg .x8 = p)
    (hCtr : s.getReg .x13 = 0#64) (hBase : s.getReg .x14 = 0x1000#64) :
    ∃ t, Steps keygenImage s 6 6 t ∧ t.pc = 0x13bc#64 ∧ MixRegs t p 0 ∧
      RegsPreserved [.x8, .x10, .x11, .x12, .x15] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have ho : setupBlock.res.obligs s := by simp [Result.obligs, setupBlock.res, Oblig.all]
  exact ⟨setupBlock.res.toState s, symRun_sound setupBlock codeAt_keygen_block_13a4 s hpc ho, rfl,
    ⟨congrArg (· + 8#64) hPtr, hCtr, rfl, rfl, rfl, hBase, rfl⟩,
    Base.SymState.regsPreserved (st := setupBlock.res.st) rfl s _, fun _ => rfl⟩

private theorem finish (s caller : MachineState) (p : Word) (hp : StackValid p)
    (hpc : s.pc = 0x1404#64) (hsp : s.getReg .x2 = p) (hSaved : SavedAt s caller p) :
    ∃ t, Steps keygenImage s 5 5 t ∧ t.pc = (caller.getReg .x1 &&& ~~~1#64) ∧
      t.getReg .x2 = p + 32#64 ∧ t.getReg .x8 = caller.getReg .x8 ∧
      t.getReg .x9 = caller.getReg .x9 ∧ t.getReg .x1 = caller.getReg .x1 ∧
      RegsPreserved allocClobbers s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have ho : returnBlock.res.obligs s := by
    have h0 := wordAt p hp 0
    have h1 := wordAt p hp 1
    have h2 := wordAt p hp 2
    simp [Result.obligs, returnBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp] at *
    tauto
  let t := returnBlock.res.toState s
  have h1 : t.getReg .x1 = caller.getReg .x1 := by
    change s.getMem (s.getReg .x2 + 24#64) = _
    rw [hsp]
    exact hSaved 2
  refine ⟨t, symRun_sound returnBlock codeAt_keygen_block_1404 s hpc ho, ?_,
    congrArg (· + 32#64) hsp, ?_, ?_, h1,
    Base.SymState.regsPreserved (st := returnBlock.res.st) rfl s _, fun _ => rfl⟩
  · change (s.getMem (s.getReg .x2 + 24#64) &&& ~~~1#64) = _
    exact congrArg (· &&& ~~~1#64) h1
  · change s.getMem (s.getReg .x2 + 16#64) = _
    rw [hsp]
    exact hSaved 1
  · change s.getMem (s.getReg .x2 + 8#64) = _
    rw [hsp]
    exact hSaved 0

private theorem frameFromParts {s t : MachineState} {p : Word} (_hp : StackValid p) {rs : List (Nat × Nat)}
    (h : MemEqOutside rs s t)
    (bounds : ∀ r ∈ rs, (0x1000 ≤ r.1 ∧ r.2 ≤ 0x11a0) ∨ (p.toNat ≤ r.1 ∧ r.2 ≤ p.toNat + 560)) :
    MemEqOutside (frame p) s t := by
  apply h.mono
  intro w hw r hr
  rcases bounds r hr with h | h
  · have hb := hw (0x1000, 0x11a0) (by simp [frame])
    simp only [Prod.fst, Prod.snd] at hb
    omega
  · have hb := hw (p.toNat, p.toNat + 560) (by simp [frame])
    simp only [Prod.fst, Prod.snd] at hb
    omega

def seedAnswers (seed : Node) (lf : Nat) :
    OracleComp HashSpec ((Fin 10 → BitVec 256) × BitVec 256) := do
  let pairs ← KeygenIdeal.seedPairs seed lf 10 0
  let ext ← qQuery (reqPrfWotsExt 3 lf 0 seed)
  pure (pairs, ext)

/-- Simulate the seed helper, including both the paired PRFs and the leaf's
    single extension PRF. -/
theorem run (s : MachineState) (p : Word) (seed : Node) (lf : Nat)
    (hp : StackValid p) (hl : lf < 256)
    (hpc : s.pc = keygen_pc_wots_seeds) (hsp : s.getReg .x2 = p + 32#64)
    (hLeaf : s.getReg .x10 = BitVec.ofNat 64 lf) (hArray : s.getReg .x11 = p + 80#64)
    (h0 : s.getMem 0#64 = seed.1) (h1 : s.getMem 8#64 = seed.2) :
    SimRun keygenImage s (seedAnswers seed lf) 825 (fun t ans c =>
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ RegsPreserved clobbers s t ∧
      MemEqOutside (frame p) s t ∧
      SeedsAt t (p + 80#64) 0 20
        (fun i => seedNodeCExt (seedHalf ans.1 i) (seedExt10 ans.2 i)) ∧
      c = ⟨825, 2484, 11, 11⟩) := by
  let arr := p + 80#64
  have ha : arr.toNat = p.toNat + 80 := toNat_add_small p hp 80 (by decide)
  have hlP := hp.1
  have halP := hp.2.1
  have hhP := hp.2.2
  obtain ⟨u, hEnter, huPc, huRa, huSp, huArray, huLeaf, huSaved, huReg, huMem⟩ := enter s p hp hpc hsp
  have huMem' := frameFromParts hp huMem (fun r hr => by
    rcases List.mem_singleton.mp hr with rfl
    simp)
  have huSeed (a : Word) (ha : a.toNat < 0x1000) : u.getMem a = s.getMem a := by
    apply huMem'
    intro r hr
    simp only [frame, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> left <;> simp <;> omega
  have hPairRun := KeygenSeedCall.call u arr seed lf hl huPc
    ((huReg .x10 (by decide)).trans hLeaf) ((huReg .x11 (by decide)).trans hArray)
    (by omega) (by omega) (by omega) ((huSeed _ (by decide)).trans h0)
    ((huSeed _ (by decide)).trans h1)
  have hDo := hPairRun.bind_accumulate (ideal₂ := fun pairs =>
      (fun ext => (pairs, ext)) <$> qQuery (reqPrfWotsExt 3 lf 0 seed)) (m₂ := 391)
    (P := fun t ans c =>
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ RegsPreserved clobbers s t ∧
      MemEqOutside (frame p) s t ∧ SeedsAt t arr 0 20
        (fun i => seedNodeCExt (seedHalf ans.1 i) (seedExt10 ans.2 i)) ∧ c = ⟨817, 2476, 11, 11⟩)
    (by
      rintro v pairs c ⟨hvPc, hvSeeds, hvReg, hvMem, rfl⟩ _
      have hvPc' : v.pc = 0x1354#64 := by rw [hvPc, huRa]; rfl
      have hvMem' := frameFromParts hp hvMem (by
        intro r hr
        simp only [KeygenSeedLoop.frame, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> simp [ha] <;> omega)
      have hvSeed (a : Word) (hn : a.toNat < 0x1000) : v.getMem a = u.getMem a := by
        apply hvMem'
        intro r hr
        simp only [frame, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> left <;> simp <;> omega
      have hExt := KeygenSeedExtension.hash_extension v seed lf hl hvPc'
        ((hvReg .x9 (by decide)).trans (huLeaf.trans hLeaf))
        ((hvSeed _ (by decide)).trans ((huSeed _ (by decide)).trans h0))
        ((hvSeed _ (by decide)).trans ((huSeed _ (by decide)).trans h1))
      have hTail := hExt.then_steps_var (M := 371)
        (Q := fun t ext c => t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ RegsPreserved clobbers s t ∧
          MemEqOutside (frame p) s t ∧
          SeedsAt t arr 0 20 (fun i => seedNodeCExt (seedHalf pairs i) (seedExt10 ext i)) ∧
          c = ⟨391, 760, 1, 1⟩) (by
        rintro w ext c ⟨hwPc, hwAns, hwCtr, hwBase, hwReg, hwMem, rfl⟩ _
        have hwArray := (hwReg .x8 (by decide)).trans ((hvReg .x8 (by decide)).trans (huArray.trans hArray))
        obtain ⟨x, hxSteps, hxPc, hxMix, hxReg, hxMem⟩ := mix_setup w arr hwPc hwArray hwCtr hwBase
        have hxAns : KeygenMerkleAnswer.AnswerAt x ext := by
          simpa only [KeygenMerkleAnswer.AnswerAt, hxMem] using hwAns
        have hxSeeds : SeedsAt x arr 0 20 (fun i => seedNodeC (seedHalf pairs i)) := by
          intro i
          have h := asSeeds hvSeeds i
          have keep (j : Fin 3) :
              x.getMem (arr + BitVec.ofNat 64 (24 * i.val) + BitVec.ofNat 64 (8 * j.val)) =
                v.getMem (arr + BitVec.ofNat 64 (24 * i.val) + BitVec.ofNat 64 (8 * j.val)) := by
            rw [hxMem]
            apply hwMem
            intro r hr
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            have hi := i.isLt
            have hj := j.isLt
            have hHigh : arr.toNat + 480 ≤ MEMORY_BYTES := by omega
            unfold MEMORY_BYTES at hHigh
            have hAddr : (arr + BitVec.ofNat 64 (24 * i.val) + BitVec.ofNat 64 (8 * j.val)).toNat =
                arr.toNat + 24 * i.val + 8 * j.val := by
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
              rw [Nat.mod_eq_of_lt (by omega : 24 * i.val < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : 8 * j.val < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : arr.toNat + 24 * i.val < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : arr.toNat + 24 * i.val + 8 * j.val < 2 ^ 64)]
            rcases hr with rfl | rfl <;> right <;>
              simp only [Prod.snd, hAddr, ha] <;> omega
          have h0 := keep 0
          simp only [Fin.val_zero, Nat.mul_zero, BitVec.add_zero] at h0
          exact ⟨h0.trans h.1, (keep 1).trans h.2.1, (keep 2).trans h.2.2⟩
        obtain ⟨y, hySteps, hyPc, hySeeds, hyReg, hyMem⟩ :=
          KeygenSeedMix.loop x arr 0 20 pairs ext (by decide) (by omega) (by omega) (by omega)
            (by simpa using hxPc) hxMix hxAns hxSeeds
        have hySp := (hyReg .x2 (by decide)).trans ((hxReg .x2 (by decide)).trans
          ((hwReg .x2 (by decide)).trans ((hvReg .x2 (by decide)).trans huSp)))
        have hySaved : SavedAt y s p := by
          intro i
          have h := toNat_add_small p hp (8 + 8 * i.val) (by have := i.isLt; omega)
          have hi := i.isLt
          rw [hyMem _ (by
            intro r hr
            rcases List.mem_singleton.mp hr with rfl
            left; simp only [Prod.fst, h, ha]; omega), hxMem,
            hwMem _ (by
              intro r hr
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl <;> right <;> simp only [Prod.snd, h] <;> omega),
            hvMem _ (by
              intro r hr
              simp only [KeygenSeedLoop.frame, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl
              · right; simp only [Prod.snd, h]; omega
              · right; simp only [Prod.snd, h]; omega
              · left; simp only [Prod.fst, h, ha]; omega)]
          exact huSaved i
        obtain ⟨t, htSteps, htPc, htSp, htReg8, htReg9, htRa, htReg, htMem⟩ :=
          finish y s p hp hyPc hySp hySaved
        refine ⟨371, 611, t, le_rfl, hxSteps.trans (hySteps.trans htSteps), htPc, ?_, ?_, ?_, rfl⟩
        · intro r hr
          by_cases h : r ∈ allocClobbers
          · simp only [allocClobbers, List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl | rfl | rfl
            · exact htRa
            · exact htSp.trans hsp.symm
            · exact htReg8
            · exact htReg9
          · have hv' : r ∉ KeygenSeedCall.clobbers := by simpa only [clobbers] using hr
            have hw' : r ∉ [.x5, .x9, .x10, .x11, .x12, .x13, .x14] := by simp at hr h ⊢; tauto
            have hx' : r ∉ [.x8, .x10, .x11, .x12, .x15] := by simp at hr h ⊢; tauto
            have hy' : r ∉ KeygenSeedMix.clobbers := by simp [KeygenSeedMix.clobbers] at hr h ⊢; tauto
            rw [htReg r h, hyReg r hy', hxReg r hx', hwReg r hw', hvReg r hv', huReg r h]
        · intro a ha'
          rw [htMem, (frameFromParts hp hyMem (by
            intro r hr
            rcases List.mem_singleton.mp hr with rfl
            right; simp only [Prod.fst, Prod.snd, ha]; omega)) a ha', hxMem]
          rw [(frameFromParts hp hwMem (by
            intro r hr
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl <;> simp)) a ha', hvMem' a ha', huMem' a ha']
        · simpa only [SeedsAt, SlotAt, htMem] using hySeeds)
      refine (hTail.map (fun ext => (pairs, ext))).conseq le_rfl ?_
      rintro t ans cz ⟨ext, ⟨htPc, htReg, htMem, htSeeds, rfl⟩, rfl⟩ _
      exact ⟨htPc, htReg, htMem, htSeeds, rfl⟩)
  have hRun := SimRun.steps_then hEnter hDo
  have hIdeal : seedAnswers seed lf =
      (KeygenIdeal.seedPairs seed lf 10 0 >>= fun pairs =>
        (fun ext => (pairs, ext)) <$> qQuery (reqPrfWotsExt 3 lf 0 seed)) := by
    simp only [seedAnswers, map_eq_bind_pure_comp, Function.comp_def]
  rw [hIdeal]
  refine hRun.conseq le_rfl ?_
  rintro t ans c ⟨cz, ⟨htPc, htReg, htMem, htSeeds, rfl⟩, _, rfl⟩ _
  exact ⟨htPc, htReg, htMem, htSeeds, rfl⟩

end ShrincsGolfCandidate.F139_2846.Machine.KeygenSeedWrapper
