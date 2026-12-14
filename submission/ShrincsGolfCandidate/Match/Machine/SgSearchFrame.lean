import ShrincsGolfCandidate.Match.Machine.SgVmSpec
import ShrincsGolfCandidate.Match.Machine.SrAll

/-! Signer-specific search frame. Share ten saves with the tree and clear
two state words per iteration. The shared bucket loads return to either the root or a child search. The shared return takes two more steps, covered by the entry savings. -/
namespace ShrincsGolfCandidate.S2769.Machine.Sr.Top.SavedEntry
open ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

variable {image : Image} {b : Word} {T : Tab}

theorem coreAt (hc : CodeAt image NAT_PC_ms_search NAT_CODE_ms_search) : SearchAt image NAT_PC_ms_search :=
  ⟨CodeAt.sub hc 39 161 (by decide),
    CodeAt.sub hc 209 10 (by decide),
    CodeAt.sub hc 232 81 (by decide),
    CodeAt.sub hc 320 5 (by decide),
    CodeAt.sub hc 339 7 (by decide),
    ⟨true, show SharedLookups image NAT_PC_ms_search from ⟨rfl,
      CodeAt.sub hc 200 8 (by decide),
      CodeAt.sub hc 208 1 (by decide),
      CodeAt.sub hc 219 10 (by decide),
      CodeAt.sub hc 229 1 (by decide),
      CodeAt.sub hc 230 2 (by decide),
      CodeAt.sub hc 313 1 (by decide),
      CodeAt.sub hc 202 6 (by decide),
      CodeAt.sub hc 325 6 (by decide),
      CodeAt.sub hc 223 7 (by decide),
      CodeAt.sub hc 338 1 (by decide)⟩⟩⟩

abbrev sc (i n : Nat) := (NAT_CODE_ms_search.drop i).take n
shrincs_block enter := symRun {} (sc 0 2) 0x1378#64 4
shrincs_block pushedLo := symRun {} NAT_CODE_saveTenLo 0x1aa4#64 12
shrincs_block pushedHi := symRun {} NAT_CODE_saveTenHi 0x1c5c#64 8
shrincs_block resumeAt := symRun {} (sc 2 1) 0x1380#64 4
shrincs_block lastFour := symRun {} (sc 10 7) 0x13a0#64 9
shrincs_block kZ1 := symRun {} (sc 23 4) 0x1000#64 9
theorem tE (hc : CodeAt emuSignImage NAT_PC_ms_search NAT_CODE_ms_search) (s : MachineState) (hpc : s.pc = ad NAT_PC_ms_search 0) (h0 : Ok (s.getReg .x2 + 18446744073709551472#64)) (h1 : Ok (s.getReg .x2 + 18446744073709551480#64)) (h2 : Ok (s.getReg .x2 + 18446744073709551488#64)) (h3 : Ok (s.getReg .x2 + 18446744073709551496#64)) (h4 : Ok (s.getReg .x2 + 18446744073709551504#64)) (h5 : Ok (s.getReg .x2 + 18446744073709551512#64)) (h6 : Ok (s.getReg .x2 + 18446744073709551520#64)) (h7 : Ok (s.getReg .x2 + 18446744073709551528#64)) (h8 : Ok (s.getReg .x2 + 18446744073709551536#64)) (h9 : Ok (s.getReg .x2 + 18446744073709551544#64)) (h10 : Ok (s.getReg .x2 + 18446744073709551552#64)) (h11 : Ok (s.getReg .x2 + 18446744073709551560#64)) (h12 : Ok (s.getReg .x2 + 18446744073709551568#64)) (h13 : Ok (s.getReg .x2 + 18446744073709551576#64)) :
    ∃ t, Stp emuSignImage NAT_PC_ms_search 22 17 [.x5, .x2, .x9, .x18, .x19] s t ∧
      t.getReg .x2 = s.getReg .x2 + 18446744073709551472#64 ∧
      t.getReg .x9 = s.getReg .x10 ∧
      t.getReg .x18 = s.getReg .x12 ∧
      t.getReg .x19 = s.getReg .x11 ∧
      ∀ a, t.getMem a = if a = s.getReg .x2 + 18446744073709551576#64 then s.getReg .x10 else if a = s.getReg .x2 + 18446744073709551568#64 then s.getReg .x27 else if a = s.getReg .x2 + 18446744073709551560#64 then s.getReg .x26 else if a = s.getReg .x2 + 18446744073709551552#64 then s.getReg .x25 else if a = s.getReg .x2 + 18446744073709551544#64 then s.getReg .x24 else if a = s.getReg .x2 + 18446744073709551536#64 then s.getReg .x23 else if a = s.getReg .x2 + 18446744073709551528#64 then s.getReg .x22 else if a = s.getReg .x2 + 18446744073709551520#64 then s.getReg .x21 else if a = s.getReg .x2 + 18446744073709551512#64 then s.getReg .x20 else if a = s.getReg .x2 + 18446744073709551504#64 then s.getReg .x19 else if a = s.getReg .x2 + 18446744073709551496#64 then s.getReg .x18 else if a = s.getReg .x2 + 18446744073709551488#64 then s.getReg .x9 else if a = s.getReg .x2 + 18446744073709551480#64 then s.getReg .x8 else if a = s.getReg .x2 + 18446744073709551472#64 then s.getReg .x1 else s.getMem a := by
  have st0 := symRun_safe_sound enter (CodeAt.sub hc 0 2 (by decide)) s hpc trivial
  let u := enter.res.toState s
  have st1a := symRun_safe_sound pushedLo codeAt_NAT_saveTenLo u rfl (by
    simp only [Result.obligsSafe, pushedLo.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero,
      u, Result.toState_getReg, enter.res, RegFile.get, BinOp.eval, BitVec.add_assoc]
    exact ⟨h6, h5, h4, h3, h2, h1, h0⟩)
  let u1 := pushedLo.res.toState u
  have st1b := symRun_safe_sound pushedHi codeAt_NAT_saveTenHi u1 rfl (by
    simp only [Result.obligsSafe, pushedHi.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero,
      u1, u, Result.toState_getReg, pushedLo.res, enter.res, RegFile.get, BinOp.eval, BitVec.add_assoc]
    exact ⟨h9, h8, h7⟩)
  let v := pushedHi.res.toState u1
  have st2 := symRun_safe_sound resumeAt (CodeAt.sub hc 2 1 (by decide)) v (by simp only [v,u1,u,Result.toState_pc,Result.toState_getReg,pushedHi.res,pushedLo.res,enter.res,RegFile.get,E.eval,BinOp.eval]; decide) trivial
  let w := resumeAt.res.toState v
  have st3 := symRun_safe_sound lastFour (CodeAt.sub hc 10 7 (by decide)) w rfl (by
    simp only [Result.obligsSafe, lastFour.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero,
      w, v, u1, u, Result.toState_getReg, resumeAt.res, pushedHi.res, pushedLo.res, enter.res, RegFile.get, BinOp.eval, BitVec.add_assoc]
    exact ⟨h13, h12, h11, h10⟩)
  refine ⟨_, ⟨(((st0.trans st1a).trans st1b).trans st2).trans st3, rfl, ?_⟩, rfl, rfl, rfl, rfl, fun a => ?_⟩
  · intro r hr
    cases r <;> first | exact absurd (by decide) hr | rfl
  · simp only [Result.toState_getMem, lastFour.res, w, v, u1, u, resumeAt.res, pushedHi.res, pushedLo.res, enter.res,
      memEval, Addr.eval, E.eval, BitVec.add_zero, Result.toState_getReg, RegFile.get, BinOp.eval, BitVec.add_assoc]
    rfl

theorem tE2 (hc : CodeAt image b NAT_CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 17) (h0 : Ok (s.getReg .x10)) (h1 : Ok (s.getReg .x10 + 8#64)) (h2 : Ok (s.getReg .x10 + 16#64)) :
    ∃ t, Stp image b 6 23 [.x5, .x6, .x20, .x21, .x22, .x23] s t ∧
      t.getReg .x20 = s.getMem (s.getReg .x10) ∧
      t.getReg .x21 = s.getMem (s.getReg .x10 + 8#64) ∧
      t.getReg .x23 = s.getMem (s.getReg .x10 + 16#64) ∧
      t.getReg .x22 = 0x110000#64 ∧
      t.getReg .x5 = 0x110000#64 ∧
      t.getReg .x6 = 0x130000#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kE2 rfl (CodeAt.sub hc 17 6 (by decide)) s hpc (by simp only [Result.obligsSafe, kE2.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h2, h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kE2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tZ1 (hc : CodeAt image b NAT_CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 23) (h0 : Ok (s.getReg .x5)) (h1 : Ok (s.getReg .x5 + 8#64)) :
    ∃ t, Stp image b 4 (if (s.getReg .x5 + 16#64).toNat < (s.getReg .x6).toNat then 23 else 27) [.x5] s t ∧
      t.getReg .x5 = s.getReg .x5 + 16#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x5 + 8#64 then 0#64 else if a = s.getReg .x5 then 0#64 else s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kZ1 rfl (CodeAt.sub hc 23 4 (by decide)) s hpc (by simp only [Result.obligsSafe, kZ1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h1,h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), fun a => by simp only [SymState.toState_getMem, kZ1.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [kZ1.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem tZ2 (hc : CodeAt image b NAT_CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 27) :
    ∃ t, Stp image b 2 29 [.x5, .x6] s t ∧
      t.getReg .x5 = 0x5b8000#64 ∧
      t.getReg .x6 = 0xdd3000#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kZ2 rfl (CodeAt.sub hc 27 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kZ2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tZ3 (hc : CodeAt image b NAT_CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 29) (h0 : Ok (s.getReg .x5)) (h1 : Ok (s.getReg .x5 + 8#64)) (h2 : Ok (s.getReg .x5 + 16#64)) (h3 : Ok (s.getReg .x5 + 24#64)) (h4 : Ok (s.getReg .x5 + 32#64)) (h5 : Ok (s.getReg .x5 + 40#64)) (h6 : Ok (s.getReg .x5 + 48#64)) (h7 : Ok (s.getReg .x5 + 56#64)) :
    ∃ t, Stp image b 10 (if (s.getReg .x5 + 64#64).toNat < (s.getReg .x6).toNat then 29 else 39) [.x5] s t ∧
      t.getReg .x5 = s.getReg .x5 + 64#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x5 + 56#64 then 0#64 else if a = s.getReg .x5 + 48#64 then 0#64 else if a = s.getReg .x5 + 40#64 then 0#64 else if a = s.getReg .x5 + 32#64 then 0#64 else if a = s.getReg .x5 + 24#64 then 0#64 else if a = s.getReg .x5 + 16#64 then 0#64 else if a = s.getReg .x5 + 8#64 then 0#64 else if a = s.getReg .x5 then 0#64 else s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kZ3 rfl (CodeAt.sub hc 29 10 (by decide)) s hpc (by simp only [Result.obligsSafe, kZ3.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h7, h6, h5, h4, h3, h2, h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), fun a => by simp only [SymState.toState_getMem, kZ3.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [kZ3.res, E.eval]; exact pcT (by sr_c) rfl rfl

shrincs_block xCall := symRun {} (sc 346 1) 0x18e0#64 30
shrincs_block xNine := symRun {} NAT_CODE_leafReload 0x1d54#64 30
shrincs_block xRest := symRun {} (sc 347 5) 0x18e4#64 30

theorem tX (hc : CodeAt emuSignImage NAT_PC_ms_search NAT_CODE_ms_search) (s : MachineState) (hpc : s.pc = ad NAT_PC_ms_search 346) (h0 : Ok (s.getReg .x2)) (h1 : Ok (s.getReg .x2 + 8#64)) (h2 : Ok (s.getReg .x2 + 16#64)) (h3 : Ok (s.getReg .x2 + 24#64)) (h4 : Ok (s.getReg .x2 + 32#64)) (h5 : Ok (s.getReg .x2 + 40#64)) (h6 : Ok (s.getReg .x2 + 48#64)) (h7 : Ok (s.getReg .x2 + 56#64)) (h8 : Ok (s.getReg .x2 + 64#64)) (h9 : Ok (s.getReg .x2 + 72#64)) (h10 : Ok (s.getReg .x2 + 80#64)) (h11 : Ok (s.getReg .x2 + 88#64)) (h12 : Ok (s.getReg .x2 + 96#64)) :
    ∃ t, Stp emuSignImage NAT_PC_ms_search 16 352 [.x5, .x2, .x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] s t ∧
      t.getReg .x1 = s.getMem (s.getReg .x2) ∧
      t.getReg .x8 = s.getMem (s.getReg .x2 + 8#64) ∧
      t.getReg .x9 = s.getMem (s.getReg .x2 + 16#64) ∧
      t.getReg .x18 = s.getMem (s.getReg .x2 + 24#64) ∧
      t.getReg .x19 = s.getMem (s.getReg .x2 + 32#64) ∧
      t.getReg .x20 = s.getMem (s.getReg .x2 + 40#64) ∧
      t.getReg .x21 = s.getMem (s.getReg .x2 + 48#64) ∧
      t.getReg .x22 = s.getMem (s.getReg .x2 + 56#64) ∧
      t.getReg .x23 = s.getMem (s.getReg .x2 + 64#64) ∧
      t.getReg .x24 = s.getMem (s.getReg .x2 + 72#64) ∧
      t.getReg .x25 = s.getMem (s.getReg .x2 + 80#64) ∧
      t.getReg .x26 = s.getMem (s.getReg .x2 + 88#64) ∧
      t.getReg .x27 = s.getMem (s.getReg .x2 + 96#64) ∧
      t.getReg .x2 = s.getReg .x2 + 144#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  have sc1 := symRun_safe_sound xCall (CodeAt.sub hc 346 1 (by decide)) s hpc trivial
  let u := xCall.res.toState s
  have up : u.getReg .x2 = s.getReg .x2 := rfl
  have sc2 := symRun_safe_sound xNine codeAt_NAT_leafReload u rfl (by
    simp only [Result.obligsSafe, xNine.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, up, BitVec.add_zero]
    exact ⟨h9,h7,h6,h5,h4,h3,h2,h1,h0⟩)
  let v := xNine.res.toState u
  have vp : v.getReg .x2 = s.getReg .x2 := rfl
  have sc3 := symRun_safe_sound xRest (CodeAt.sub hc 347 5 (by decide)) v (by change (0x18e4#64 &&& ~~~1#64 : Word) = _; decide) (by
    simp only [Result.obligsSafe, xRest.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, vp, BitVec.add_zero]
    exact ⟨h12,h11,h10,h8⟩)
  refine ⟨_, ⟨(sc1.trans sc2).trans sc3, rfl, ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  intro r hr; cases r <;> first | exact absurd (by decide) hr | rfl

theorem z1S (hc : CodeAt image b NAT_CODE_ms_search) : ∀ (m : Nat) {s : MachineState} {a : Nat}, s.pc = ad b 23 → s.getReg .x5 = BitVec.ofNat 64 a → s.getReg .x6 = BitVec.ofNat 64 (a + 16 * (m + 1)) →
    a % 8 = 0 → a + 16 * (m + 1) ≤ 0xfd0000 → ∃ t, Stp image b (4 * (m + 1)) 27 [.x5] s t ∧ Zr t a (a + 16 * (m + 1)) ∧ MemEqOutside [(a, a + 16 * (m + 1))] s t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  intro m
  induction m with
  | zero =>
    intro s a hpc r5 r6 h8 hb
    obtain ⟨t, h, e5, m1⟩ := tZ1 hc s hpc (by rw [r5]; exact ok h8 (by omega))
      (by rw [r5, ad8]; exact ok (by omega) (by omega))
    rw [r5, r6, ad8, tn (by omega), if_neg (by omega)] at h
    rw [r5, ad8] at m1
    refine ⟨t, h, fun x h1 h2 h3 => ?_, out_of (ws := [a,a+8]) (fun x hx => by
      rw [m1, if_neg (hx (a+8) (by simp)), if_neg (hx a (by simp))]) (by simp <;> omega)⟩
    show t.getMem _ = _
    rcases (show x = a ∨ x = a + 8 by omega) with rfl|rfl <;> rw [m1] <;> simp
  | succ m ih =>
    intro s a hpc r5 r6 h8 hb
    obtain ⟨t, h, e5, m1⟩ := tZ1 hc s hpc (by rw [r5]; exact ok h8 (by omega))
      (by rw [r5, ad8]; exact ok (by omega) (by omega))
    rw [r5, r6, ad8, tn (by omega), tn (by omega), if_pos (by omega)] at h
    rw [r5, ad8] at m1 e5
    obtain ⟨u, h', w', o'⟩ := ih (a := a + 16) h.pc e5 (by rw [h.keep .x6, r6]; congr 1; ring) (by omega) (by omega)
    have o : MemEqOutside [(a, a + 16 * (m + 1 + 1))] s t := out_of (ws := [a,a+8]) (fun x hx => by
      rw [m1, if_neg (hx (a+8) (by simp)), if_neg (hx a (by simp))]) (by simp <;> omega)
    refine ⟨u, by have := h.trans h' [.x5]; rwa [show 4 + 4 * (m + 1) = 4 * (m + 1 + 1) by ring] at this, fun x h1 h2 h3 => ?_, o.trans (out_sub o' (by simp; omega))⟩
    by_cases hx : x < a + 16
    · rw [out_at o' (by omega) (by simp; omega)]
      show t.getMem _ = _
      rcases (show x = a ∨ x = a + 8 by omega) with rfl|rfl <;> rw [m1] <;> simp
    · exact w' x (by omega) (by omega) h3

theorem z3S (hc : CodeAt image b NAT_CODE_ms_search) : ∀ (m : Nat) {s : MachineState} {a : Nat}, s.pc = ad b 29 → s.getReg .x5 = BitVec.ofNat 64 a → s.getReg .x6 = BitVec.ofNat 64 (a + 64 * (m + 1)) →
    a % 8 = 0 → a + 64 * (m + 1) ≤ 0xfd0000 → ∃ t, Stp image b (10 * (m + 1)) 39 [.x5] s t ∧ Zr t a (a + 64 * (m + 1)) ∧ MemEqOutside [(a, a + 64 * (m + 1))] s t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have step : ∀ {s : MachineState} {a : Nat}, s.pc = ad b 29 → s.getReg .x5 = BitVec.ofNat 64 a → a % 8 = 0 → a + 64 ≤ 0xfd0000 →
      ∃ t, Stp image b 10 (if (BitVec.ofNat 64 (a + 64)).toNat < (s.getReg .x6).toNat then 29 else 39) [.x5] s t ∧ t.getReg .x5 = BitVec.ofNat 64 (a + 64) ∧ Zr t a (a + 64) ∧ MemEqOutside [(a, a + 64)] s t := by
    intro s a hpc r5 h8 hb
    obtain ⟨t, h, e5, m1⟩ := tZ3 hc s hpc (by rw [r5]; exact ok h8 (by omega)) (by rw [r5, ad8]; exact ok (by omega) (by omega)) (by rw [r5, ad8]; exact ok (by omega) (by omega))
      (by rw [r5, ad8]; exact ok (by omega) (by omega)) (by rw [r5, ad8]; exact ok (by omega) (by omega)) (by rw [r5, ad8]; exact ok (by omega) (by omega))
      (by rw [r5, ad8]; exact ok (by omega) (by omega)) (by rw [r5, ad8]; exact ok (by omega) (by omega))
    simp only [r5, ad8] at h e5 m1
    refine ⟨t, h, e5, fun x h1 h2 h3 => ?_, out_of (ws := [a, a + 8, a + 16, a + 24, a + 32, a + 40, a + 48, a + 56]) (fun x hx => ?_) (by simp; omega)⟩
    · show t.getMem _ = _
      rw [m1]
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : x = a ∨ x = a + 8 ∨ x = a + 16 ∨ x = a + 24 ∨ x = a + 32 ∨ x = a + 40 ∨ x = a + 48 ∨ x = a + 56 := by omega
      all_goals simp
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx
      obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ := hx
      rw [m1, if_neg x7, if_neg x6, if_neg x5, if_neg x4, if_neg x3, if_neg x2, if_neg x1, if_neg x0]
  intro m
  induction m with
  | zero =>
    intro s a hpc r5 r6 h8 hb
    obtain ⟨t, h, -, z, o⟩ := step hpc r5 h8 (by omega)
    rw [r6, tn (by omega), if_neg (by omega)] at h
    exact ⟨t, h, z, o⟩
  | succ m ih =>
    intro s a hpc r5 r6 h8 hb
    obtain ⟨t, h, e5, z, o⟩ := step hpc r5 h8 (by omega)
    rw [r6, tn (by omega), tn (by omega), if_pos (by omega)] at h
    obtain ⟨u, h', w', o'⟩ := ih (a := a + 64) h.pc e5 (by rw [h.keep .x6, r6]; congr 1; ring) (by omega) (by omega)
    refine ⟨u, by have := h.trans h' [.x5]; rwa [show 10 + 10 * (m + 1) = 10 * (m + 1 + 1) by ring] at this, fun x h1 h2 h3 => ?_,
      (out_sub o (by simp)).trans (out_sub o' (by simp; omega))⟩
    by_cases hx : x < a + 64
    · rw [out_at o' (by omega) (by simp; omega)]; exact z x h1 hx h3
    · exact w' x (by omega) (by omega) h3

/-! ### Entry -/
theorem entryS (hc : CodeAt emuSignImage NAT_PC_ms_search NAT_CODE_ms_search) (hT : TabOK T) {s : MachineState} (hpc : s.pc = ad NAT_PC_ms_search 0) (P : Pre T s) :
    ∃ t, Stp emuSignImage NAT_PC_ms_search 1360801 48 (.x2 :: allClob) s t ∧ Env T t ∧ t.getReg .x8 = 1#64 ∧ t.getReg .x9 = BitVec.ofNat 64 T.tb ∧ t.getReg .x24 = BitVec.ofNat 64 (Tab.sa 1) ∧ Sav T s t ∧
      Zr t 0x110000 0x130000 ∧ Zr t srTabLo srTabHi ∧ MemEqOutside [(T.F, T.F + 112), (0x110000, srTabHi)] s t := by
  obtain ⟨F8, F0, F1⟩ := hT.F
  obtain ⟨b8, b1⟩ := hT.tb
  have htbLo := hT.tbLo
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hp := hT.hp
  have hpo := hT.hpo
  have ht := hT.tip0
  have k0 : s.getReg .x2 + 18446744073709551472#64 = BitVec.ofNat 64 (T.F + 0) := spk P.sp (by omega) rfl (by decide)
  have k8 : s.getReg .x2 + 18446744073709551480#64 = BitVec.ofNat 64 (T.F + 8) := spk P.sp (by omega) rfl (by decide)
  have k16 : s.getReg .x2 + 18446744073709551488#64 = BitVec.ofNat 64 (T.F + 16) := spk P.sp (by omega) rfl (by decide)
  have k24 : s.getReg .x2 + 18446744073709551496#64 = BitVec.ofNat 64 (T.F + 24) := spk P.sp (by omega) rfl (by decide)
  have k32 : s.getReg .x2 + 18446744073709551504#64 = BitVec.ofNat 64 (T.F + 32) := spk P.sp (by omega) rfl (by decide)
  have k40 : s.getReg .x2 + 18446744073709551512#64 = BitVec.ofNat 64 (T.F + 40) := spk P.sp (by omega) rfl (by decide)
  have k48 : s.getReg .x2 + 18446744073709551520#64 = BitVec.ofNat 64 (T.F + 48) := spk P.sp (by omega) rfl (by decide)
  have k56 : s.getReg .x2 + 18446744073709551528#64 = BitVec.ofNat 64 (T.F + 56) := spk P.sp (by omega) rfl (by decide)
  have k64 : s.getReg .x2 + 18446744073709551536#64 = BitVec.ofNat 64 (T.F + 64) := spk P.sp (by omega) rfl (by decide)
  have k72 : s.getReg .x2 + 18446744073709551544#64 = BitVec.ofNat 64 (T.F + 72) := spk P.sp (by omega) rfl (by decide)
  have k80 : s.getReg .x2 + 18446744073709551552#64 = BitVec.ofNat 64 (T.F + 80) := spk P.sp (by omega) rfl (by decide)
  have k88 : s.getReg .x2 + 18446744073709551560#64 = BitVec.ofNat 64 (T.F + 88) := spk P.sp (by omega) rfl (by decide)
  have k96 : s.getReg .x2 + 18446744073709551568#64 = BitVec.ofNat 64 (T.F + 96) := spk P.sp (by omega) rfl (by decide)
  have k104 : s.getReg .x2 + 18446744073709551576#64 = BitVec.ofNat 64 (T.F + 104) := spk P.sp (by omega) rfl (by decide)
  obtain ⟨s1, h1, e2, e9, e18, e19, m1⟩ := tE hc s hpc (by rw [k0]; exact ok (by omega) (by omega)) (by rw [k8]; exact ok (by omega) (by omega)) (by rw [k16]; exact ok (by omega) (by omega)) (by rw [k24]; exact ok (by omega) (by omega)) (by rw [k32]; exact ok (by omega) (by omega)) (by rw [k40]; exact ok (by omega) (by omega)) (by rw [k48]; exact ok (by omega) (by omega)) (by rw [k56]; exact ok (by omega) (by omega)) (by rw [k64]; exact ok (by omega) (by omega)) (by rw [k72]; exact ok (by omega) (by omega)) (by rw [k80]; exact ok (by omega) (by omega)) (by rw [k88]; exact ok (by omega) (by omega)) (by rw [k96]; exact ok (by omega) (by omega)) (by rw [k104]; exact ok (by omega) (by omega))
  simp only [k0, k8, k16, k24, k32, k40, k48, k56, k64, k72, k80, k88, k96, k104] at m1 e2
  have o1 : MemEqOutside [(T.F, T.F + 112), (0x110000, srTabHi)] s s1 := out_of (ws := [T.F + 0, T.F + 8, T.F + 16, T.F + 24, T.F + 32, T.F + 40, T.F + 48, T.F + 56, T.F + 64, T.F + 72, T.F + 80, T.F + 88, T.F + 96, T.F + 104]) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx
      obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13⟩ := hx
      rw [m1, if_neg x13, if_neg x12, if_neg x11, if_neg x10, if_neg x9, if_neg x8, if_neg x7, if_neg x6, if_neg x5, if_neg x4, if_neg x3, if_neg x2, if_neg x1, if_neg x0]) (by simp; omega)
  have sv : Sav T s s1 := by
    have g : ∀ x y, x ≤ 104 → y ≤ 104 → x ≠ y → BitVec.ofNat 64 (T.F + x) ≠ BitVec.ofNat 64 (T.F + y) := fun x y _ _ h => ne' (by omega) (by omega) (by omega)
    refine ⟨?_, ?_⟩
    · show s1.getMem _ = _; rw [m1, if_pos rfl, P.a0]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show s1.getMem _ = _; rw [m1, if_neg (g 0 104 (by decide) (by decide) (by decide)), if_neg (g 0 96 (by decide) (by decide) (by decide)), if_neg (g 0 88 (by decide) (by decide) (by decide)), if_neg (g 0 80 (by decide) (by decide) (by decide)), if_neg (g 0 72 (by decide) (by decide) (by decide)), if_neg (g 0 64 (by decide) (by decide) (by decide)), if_neg (g 0 56 (by decide) (by decide) (by decide)), if_neg (g 0 48 (by decide) (by decide) (by decide)), if_neg (g 0 40 (by decide) (by decide) (by decide)), if_neg (g 0 32 (by decide) (by decide) (by decide)), if_neg (g 0 24 (by decide) (by decide) (by decide)), if_neg (g 0 16 (by decide) (by decide) (by decide)), if_neg (g 0 8 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 8 104 (by decide) (by decide) (by decide)), if_neg (g 8 96 (by decide) (by decide) (by decide)), if_neg (g 8 88 (by decide) (by decide) (by decide)), if_neg (g 8 80 (by decide) (by decide) (by decide)), if_neg (g 8 72 (by decide) (by decide) (by decide)), if_neg (g 8 64 (by decide) (by decide) (by decide)), if_neg (g 8 56 (by decide) (by decide) (by decide)), if_neg (g 8 48 (by decide) (by decide) (by decide)), if_neg (g 8 40 (by decide) (by decide) (by decide)), if_neg (g 8 32 (by decide) (by decide) (by decide)), if_neg (g 8 24 (by decide) (by decide) (by decide)), if_neg (g 8 16 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 16 104 (by decide) (by decide) (by decide)), if_neg (g 16 96 (by decide) (by decide) (by decide)), if_neg (g 16 88 (by decide) (by decide) (by decide)), if_neg (g 16 80 (by decide) (by decide) (by decide)), if_neg (g 16 72 (by decide) (by decide) (by decide)), if_neg (g 16 64 (by decide) (by decide) (by decide)), if_neg (g 16 56 (by decide) (by decide) (by decide)), if_neg (g 16 48 (by decide) (by decide) (by decide)), if_neg (g 16 40 (by decide) (by decide) (by decide)), if_neg (g 16 32 (by decide) (by decide) (by decide)), if_neg (g 16 24 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 24 104 (by decide) (by decide) (by decide)), if_neg (g 24 96 (by decide) (by decide) (by decide)), if_neg (g 24 88 (by decide) (by decide) (by decide)), if_neg (g 24 80 (by decide) (by decide) (by decide)), if_neg (g 24 72 (by decide) (by decide) (by decide)), if_neg (g 24 64 (by decide) (by decide) (by decide)), if_neg (g 24 56 (by decide) (by decide) (by decide)), if_neg (g 24 48 (by decide) (by decide) (by decide)), if_neg (g 24 40 (by decide) (by decide) (by decide)), if_neg (g 24 32 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 32 104 (by decide) (by decide) (by decide)), if_neg (g 32 96 (by decide) (by decide) (by decide)), if_neg (g 32 88 (by decide) (by decide) (by decide)), if_neg (g 32 80 (by decide) (by decide) (by decide)), if_neg (g 32 72 (by decide) (by decide) (by decide)), if_neg (g 32 64 (by decide) (by decide) (by decide)), if_neg (g 32 56 (by decide) (by decide) (by decide)), if_neg (g 32 48 (by decide) (by decide) (by decide)), if_neg (g 32 40 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 40 104 (by decide) (by decide) (by decide)), if_neg (g 40 96 (by decide) (by decide) (by decide)), if_neg (g 40 88 (by decide) (by decide) (by decide)), if_neg (g 40 80 (by decide) (by decide) (by decide)), if_neg (g 40 72 (by decide) (by decide) (by decide)), if_neg (g 40 64 (by decide) (by decide) (by decide)), if_neg (g 40 56 (by decide) (by decide) (by decide)), if_neg (g 40 48 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 48 104 (by decide) (by decide) (by decide)), if_neg (g 48 96 (by decide) (by decide) (by decide)), if_neg (g 48 88 (by decide) (by decide) (by decide)), if_neg (g 48 80 (by decide) (by decide) (by decide)), if_neg (g 48 72 (by decide) (by decide) (by decide)), if_neg (g 48 64 (by decide) (by decide) (by decide)), if_neg (g 48 56 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 56 104 (by decide) (by decide) (by decide)), if_neg (g 56 96 (by decide) (by decide) (by decide)), if_neg (g 56 88 (by decide) (by decide) (by decide)), if_neg (g 56 80 (by decide) (by decide) (by decide)), if_neg (g 56 72 (by decide) (by decide) (by decide)), if_neg (g 56 64 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 64 104 (by decide) (by decide) (by decide)), if_neg (g 64 96 (by decide) (by decide) (by decide)), if_neg (g 64 88 (by decide) (by decide) (by decide)), if_neg (g 64 80 (by decide) (by decide) (by decide)), if_neg (g 64 72 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 72 104 (by decide) (by decide) (by decide)), if_neg (g 72 96 (by decide) (by decide) (by decide)), if_neg (g 72 88 (by decide) (by decide) (by decide)), if_neg (g 72 80 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 80 104 (by decide) (by decide) (by decide)), if_neg (g 80 96 (by decide) (by decide) (by decide)), if_neg (g 80 88 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 88 104 (by decide) (by decide) (by decide)), if_neg (g 88 96 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 96 104 (by decide) (by decide) (by decide)), if_pos rfl]
  have q10 : s1.getReg .x10 = BitVec.ofNat 64 T.tb := (h1.keep .x10).trans P.a0
  have tb1 : ∀ d < 10, ∀ k < 8, gm s1 (T.tb + 64 * d + 8 * k) = T.w d k := fun d hd k hk => by
    have := P.hi
    exact (out_at o1 (by omega) (by simp; omega)).trans (P.tab d hd k hk)
  obtain ⟨s2, h2, e20, e21, e23, e22, e5, e6, m2⟩ := tE2 hc s1 h1.pc (by rw [q10]; exact ok (by omega) (by omega)) (by rw [q10, ad8]; exact ok (by omega) (by omega)) (by rw [q10, ad8]; exact ok (by omega) (by omega))
  rw [q10] at e20 e21 e23
  rw [ad8] at e21 e23
  obtain ⟨s3, h3, z3, o3⟩ := z1S hc 8191 (a := 0x110000) h2.pc e5 e6 (by decide) (by decide)
  obtain ⟨s4, h4, f5, f6, m4⟩ := tZ2 hc s3 h3.pc
  obtain ⟨s5, h5, z5, o5⟩ := z3S hc 132799 (a := srTabLo) h4.pc f5 f6 (by decide) (by decide)
  obtain ⟨s6, h6, g8, g24, m6⟩ := tL (coreAt hc) s5 h5.pc
  have kk : ∀ r ∈ [Reg.x2, .x18, .x19, .x20, .x21, .x22, .x23, .x9], s6.getReg r = s2.getReg r := fun r hr => by
    have n1 : r ∉ [Reg.x8, .x24] := by revert r; decide
    have n2 : r ∉ [Reg.x5] := by revert r; decide
    have n3 : r ∉ [Reg.x5, .x6] := by revert r; decide
    rw [h6.regs r n1, h5.regs r n2, h4.regs r n3, h3.regs r n2]
  have o2 : MemEqOutside [(0x110000, srTabHi)] s1 s6 := fun a ha => by
    rw [m6, out_sub o5 (by simp) a ha, m4, out_sub o3 (by simp) a ha, m2]
  have oo : MemEqOutside [(T.F, T.F + 112), (0x110000, srTabHi)] s s6 := o1.trans (out_sub o2 (by simp))
  have run := ((((h1.trans h2 (.x2 :: allClob)).trans h3 (.x2 :: allClob)).trans h4 (.x2 :: allClob)).trans h5 (.x2 :: allClob)).trans h6 (.x2 :: allClob)
  refine ⟨s6, run, ?_, g8, ?_, ?_, sv.out hT o2 (by simp; omega), ?_, ?_, oo⟩
  · have := P.hi
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun d hd k hk => (out_at o2 (by omega) (by simp; omega)).trans (tb1 d hd k hk), fun i hi hi' => ?_⟩
    · rw [kk _ (by simp), h2.keep .x2, e2, Nat.add_zero]
    · rw [kk _ (by simp), h2.keep .x18, e18, P.a2]
    · rw [kk _ (by simp), h2.keep .x19, e19, P.a1]
    · rw [kk _ (by simp), e20, ← P.w0.1]; exact tb1 0 (by decide) 0 (by decide)
    · rw [kk _ (by simp), e21, ← P.w0.2.1]; exact tb1 0 (by decide) 1 (by decide)
    · rw [kk _ (by simp), e22]
    · rw [kk _ (by simp), e23, ← P.w0.2.2]; exact tb1 0 (by decide) 2 (by decide)
    · exact ⟨nodeAt_out oo (P.inp i hi hi').1 (by omega) (by simp; omega), nodeAt_out oo (P.inp i hi hi').2 (by omega) (by simp; omega)⟩
  · rw [kk _ (by simp), h2.keep .x9, e9, P.a0]
  · rw [g24, h5.keep .x22, h4.keep .x22, h3.keep .x22, e22]; rfl
  · exact fun a h1 h2 h3 => by show s6.getMem _ = _; rw [m6]; exact (out_at o5 (by omega) (by simp; omega)).trans ((m4 _).trans (z3 a h1 h2 h3))
  · exact fun a h1 h2 h3 => by show s6.getMem _ = _; rw [m6]; exact z5 a h1 h2 h3
theorem retS (hc : CodeAt emuSignImage NAT_PC_ms_search NAT_CODE_ms_search) (hT : TabOK T) {s u : MachineState} (hs : s.getReg .x2 = BitVec.ofNat 64 (T.F + 144)) (S : Sav T s u) (hu : u.getReg .x2 = BitVec.ofNat 64 T.F) (g : RegsPreserved (.x2 :: allClob) s u) (hpc : u.pc = ad NAT_PC_ms_search 346) :
    ∃ v, SafeSteps emuSignImage u 17 17 v ∧ v.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s v ∧ v.getReg .x10 = u.getReg .x10 ∧ ∀ a, v.getMem a = u.getMem a := by
  have hF := hT.F
  have o : ∀ d, d % 8 = 0 → d ≤ 96 → Ok (u.getReg .x2 + BitVec.ofNat 64 d) := fun d h1 h2 => by rw [hu, ad8]; exact ok (by omega) (by omega)
  have sv : ∀ d r, (d, r) ∈ [(0, Reg.x1), (8, .x8), (16, .x9), (24, .x18), (32, .x19), (40, .x20), (48, .x21), (56, .x22), (64, .x23), (72, .x24), (80, .x25), (88, .x26), (96, .x27)] →
      u.getMem (u.getReg .x2 + BitVec.ofNat 64 d) = s.getReg r := fun d r h => by rw [hu, ad8]; exact S.2 (d, r) h
  obtain ⟨t, h, e1, e8, e9, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e2, m⟩ := tX hc u hpc (by rw [hu]; exact ok (by omega) (by omega)) (o 8 rfl (by decide)) (o 16 rfl (by decide)) (o 24 rfl (by decide)) (o 32 rfl (by decide))
    (o 40 rfl (by decide)) (o 48 rfl (by decide)) (o 56 rfl (by decide)) (o 64 rfl (by decide)) (o 72 rfl (by decide)) (o 80 rfl (by decide)) (o 88 rfl (by decide)) (o 96 rfl (by decide))
  have s0 := sv 0 .x1 (by simp)
  rw [show (BitVec.ofNat 64 0 : Word) = 0#64 from rfl, BitVec.add_zero] at s0
  refine ⟨_, h.run.trans (SafeSteps.of_ret hc 352 rfl t h.pc), congrArg (· &&& ~~~1#64) (e1.trans s0), fun r hr => ?_, h.keep .x10, m⟩
  rw [MachineState.getReg_setPC]
  by_cases hk : r ∈ [Reg.x2, .x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [e2, hu, hs]; exact ad8 _ _
    · exact absurd (by decide) hr
    · exact e8.trans (sv 8 _ (by simp))
    · exact e9.trans (sv 16 _ (by simp))
    · exact e18.trans (sv 24 _ (by simp))
    · exact e19.trans (sv 32 _ (by simp))
    · exact e20.trans (sv 40 _ (by simp))
    · exact e21.trans (sv 48 _ (by simp))
    · exact e22.trans (sv 56 _ (by simp))
    · exact e23.trans (sv 64 _ (by simp))
    · exact e24.trans (sv 72 _ (by simp))
    · exact e25.trans (sv 80 _ (by simp))
    · exact e26.trans (sv 88 _ (by simp))
    · exact e27.trans (sv 96 _ (by simp))
  · rw [h.regs r (by simp only [List.mem_cons, not_or] at hk ⊢; exact ⟨fun he => hr (by rw [he]; decide),hk⟩)]
    exact g r fun h => (clob_split r h).elim hr hk
theorem frameIn_sg (hc : CodeAt emuSignImage NAT_PC_ms_search NAT_CODE_ms_search) : FrameIn id Pre emuSignImage NAT_PC_ms_search (ad NAT_PC_ms_search 0) 17 := fun _ _ hT hpc P => by
  obtain ⟨t, h1, rest⟩ := entryS hc hT hpc P
  exact ⟨t, 1360801, by decide, h1, rest⟩

theorem frameOut_sg (hc : CodeAt emuSignImage NAT_PC_ms_search NAT_CODE_ms_search) : FrameOut id callerClob emuSignImage NAT_PC_ms_search 17 := fun _ _ _ hT hs S hu g hpc =>
  retS hc hT hs S hu g hpc

end ShrincsGolfCandidate.S2769.Machine.Sr.Top.SavedEntry
