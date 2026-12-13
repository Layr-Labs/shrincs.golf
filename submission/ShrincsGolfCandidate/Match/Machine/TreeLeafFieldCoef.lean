import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldPrf

/-! # Lane F, part 4: prologue, epilogue and the whole of `coefs` -/

namespace ShrincsGolfCandidate.S2769.Machine.FieldRun

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

shrincs_block cfPush := symRun {} (nativeCoefs.take 2) 0x1fd8#64 40
shrincs_block cfStores := symRun {} treeSaveCode 0x2a78#64 40
shrincs_block cfJump := symRun {} ((nativeCoefs.drop 2).take 1) 0x1fe0#64 40
shrincs_block cfTest := symRun {} ((nativeCoefs.drop 9).take 4) 0x1ffc#64 40
shrincs_block cfPop := symRun {} ((nativeCoefs.drop 64).take 1) 0x20d8#64 40
shrincs_block cfLoads := symRun {} ((leafStartCode.drop 3).take 10) 0x2194#64 40
shrincs_block cfReturn := symRun {} ((nativeCoefs.drop 65).take 3) 0x20dc#64 40
private def cfA2 : List (BitVec 32) := (nativeCoefs.drop 13).take 1
shrincs_block cfSymA2 := symRun {} cfA2 0x1000#64 30
shrincs_block cfStart := symRun {} ((nativeCoefs.drop 14).take 12) 0x2010#64 40
shrincs_block cfSeed := symRun { noAlias := true } treeSeedCode 0x2b1c#64 40
shrincs_block cfOut := symRun {} ((nativeCoefs.drop 37).take 2) 0x206c#64 40
private theorem cfIndA2 : allPcIndep cfA2 = true := rfl

/-- A word that a block stored at a fixed address. -/
theorem read_abs (st : SymState) (s : MachineState) (pc : Word) (off : Word) {v : E} (h : readMem {} ⟨none, off⟩ st.mem = some (v, [])) :
    (st.toState s pc).getMem off = v.eval s := by
  rw [SymState.toState_getMem]; exact readMem_sound h s (by simp)

/-- The registers of `s` that `coefs` saved below its stack pointer. -/
def Saved (s t : MachineState) : Prop :=
  t.getMem (s.getReg .x2 + 18446744073709551536#64) = s.getReg .x1 ∧ t.getMem (s.getReg .x2 + 18446744073709551552#64) = s.getReg .x9 ∧
  t.getMem (s.getReg .x2 + 18446744073709551560#64) = s.getReg .x18 ∧ t.getMem (s.getReg .x2 + 18446744073709551568#64) = s.getReg .x19 ∧
  t.getMem (s.getReg .x2 + 18446744073709551576#64) = s.getReg .x20 ∧ t.getMem (s.getReg .x2 + 18446744073709551584#64) = s.getReg .x21 ∧
  t.getMem (s.getReg .x2 + 18446744073709551592#64) = s.getReg .x22 ∧ t.getMem (s.getReg .x2 + 18446744073709551600#64) = s.getReg .x23 ∧
  t.getMem (s.getReg .x2 + 18446744073709551544#64) = s.getReg .x8 ∧ t.getMem (s.getReg .x2 + 18446744073709551608#64) = s.getReg .x24

/-- Saves the registers and computes the number of leaves of the group. -/
theorem cf_save {image : Image} {p : Word} (hc : CodeAt image p nativeCoefs)
    (addr : p = 0x1fd8#64) (spill : CodeAt image 0x2a78#64 treeSaveCode)
    (s : MachineState) (hpc : s.pc = p) (g H : Nat) (hg : 12 * g < H) (hH : H ≤ 1024)
    (hsp : StackOK s 80) (h12 : s.getReg .x12 = BitVec.ofNat 64 g) (h13 : s.getReg .x13 = BitVec.ofNat 64 H) :
    ∃ t k, k ≤ 19 ∧ Steps image s k (k + 3) t ∧ t.pc = p + BitVec.ofNat 64 (4 * 14) ∧ RegsPreserved [.x2, .x5, .x6, .x13] s t ∧
      t.getReg .x2 = s.getReg .x2 + 18446744073709551536#64 ∧ t.getReg .x13 = BitVec.ofNat 64 (min 12 (H - 12 * g)) ∧ Saved s t ∧ MemEqOutside [stk s 80] s t := by
  have hMB : MEMORY_BYTES < 2 ^ 63 := by decide
  obtain ⟨hs1, hs2, hs3⟩ := hsp
  subst p
  have stP := symRun_sound cfPush (CodeAt.sub hc 0 2 (by decide)) s hpc trivial
  let u := cfPush.res.toState s
  have up : u.getReg .x2 = s.getReg .x2 + 18446744073709551536#64 := rfl
  have stS := symRun_sound cfStores spill u rfl (by
    simp only [Result.obligs, cfStores.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, up, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> lane_acc)
  let v := cfStores.res.toState u
  have stJ := symRun_sound cfJump (CodeAt.sub hc 2 1 (by decide)) v (by change (0x1fe0#64 &&& ~~~1#64 : Word) = _; decide) trivial
  let w := cfJump.res.toState v
  have stT := symRun_sound cfTest (CodeAt.sub hc 9 4 (by decide)) w rfl trivial
  let t1 := cfTest.res.toState w
  have s1 : Steps image s 18 21 t1 := ((stP.trans stS).trans stJ).trans stT
  have hd : BitVec.ofNat 64 H - BitVec.ofNat 64 g * 12#64 = BitVec.ofNat 64 (H - 12 * g) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  have r1 : RegsPreserved [.x2, .x5, .x6, .x13] s t1 := by
    intro r hr; cases r <;> first | exact absurd (by decide) hr | rfl
  have v1 : t1.getReg .x2 = s.getReg .x2 + 18446744073709551536#64 ∧
      t1.getReg .x13 = BitVec.ofNat 64 (H - 12 * g) ∧ t1.getReg .x5 = 12#64 := by
    rw [← hd, ← h12, ← h13]; exact ⟨rfl, rfl, rfl⟩
  have w1 : Saved s t1 := by
    have mt : ∀ a, t1.getMem a = v.getMem a := fun _ => rfl
    simp only [Saved, mt]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h : v.getMem (u.getReg .x2 + 0#64) = s.getReg .x1 :=
        read_reg cfStores.res.st u (cfStores.res.pc.eval u) .x2 _ (v := .reg .x1) rfl
      simpa only [up, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] using h
    · have h : v.getMem (u.getReg .x2 + 16#64) = s.getReg .x9 :=
        read_reg cfStores.res.st u (cfStores.res.pc.eval u) .x2 _ (v := .reg .x9) rfl
      simpa only [up, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] using h
    · have h : v.getMem (u.getReg .x2 + 24#64) = s.getReg .x18 :=
        read_reg cfStores.res.st u (cfStores.res.pc.eval u) .x2 _ (v := .reg .x18) rfl
      simpa only [up, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] using h
    · have h : v.getMem (u.getReg .x2 + 32#64) = s.getReg .x19 :=
        read_reg cfStores.res.st u (cfStores.res.pc.eval u) .x2 _ (v := .reg .x19) rfl
      simpa only [up, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] using h
    · have h : v.getMem (u.getReg .x2 + 40#64) = s.getReg .x20 :=
        read_reg cfStores.res.st u (cfStores.res.pc.eval u) .x2 _ (v := .reg .x20) rfl
      simpa only [up, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] using h
    · have h : v.getMem (u.getReg .x2 + 48#64) = s.getReg .x21 :=
        read_reg cfStores.res.st u (cfStores.res.pc.eval u) .x2 _ (v := .reg .x21) rfl
      simpa only [up, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] using h
    · have h : v.getMem (u.getReg .x2 + 56#64) = s.getReg .x22 :=
        read_reg cfStores.res.st u (cfStores.res.pc.eval u) .x2 _ (v := .reg .x22) rfl
      simpa only [up, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] using h
    · have h : v.getMem (u.getReg .x2 + 64#64) = s.getReg .x23 :=
        read_reg cfStores.res.st u (cfStores.res.pc.eval u) .x2 _ (v := .reg .x23) rfl
      simpa only [up, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] using h
    · have h : v.getMem (u.getReg .x2 + 8#64) = s.getReg .x8 :=
        read_reg cfStores.res.st u (cfStores.res.pc.eval u) .x2 _ (v := .reg .x8) rfl
      simpa only [up, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] using h
    · have h : v.getMem (u.getReg .x2 + 72#64) = s.getReg .x24 :=
        read_reg cfStores.res.st u (cfStores.res.pc.eval u) .x2 _ (v := .reg .x24) rfl
      simpa only [up, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] using h
  have m1 : MemEqOutside [stk s 80] s t1 := by
    suffices hm : MemEqOutside [stk s 80] u v from fun a ha => hm a ha
    apply SymState.memEqOutside u _
    intro kv hkv m hm
    have h0 := hm _ (List.mem_singleton_self _)
    simp only [stk] at h0
    simp only [cfStores.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval, up, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] <;> lane_ne
  have p1 : t1.pc = 0x1fd8#64 + BitVec.ofNat 64 (4 * if H - 12 * g < 12 then 14 else 13) := by
    have e : (BitVec.ofNat 64 (H - 12 * g)).ult 12#64 = decide (H - 12 * g < 12) := by
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega)]; rfl
    have h12' : w.getReg .x12 = BitVec.ofNat 64 g := h12
    have h13' : w.getReg .x13 = BitVec.ofNat 64 H := h13
    simp only [t1, Result.toState_pc, cfTest.res, E.eval, BinOp.eval, CmpOp.eval, h12', h13', hd, e, decide_eq_true_eq]
    split_ifs <;> rfl
  by_cases h4 : H - 12 * g < 12
  · rw [if_pos h4] at p1
    exact ⟨t1, 18, by omega, s1, p1, r1, v1.1, by rw [min_eq_right (by omega)]; exact v1.2.1, w1, m1⟩
  · rw [if_neg h4] at p1
    have s2 := symRun_reloc cfSymA2 cfIndA2 (CodeAt.sub hc 13 1 (by decide)) t1 p1 (by simp [Result.obligs, cfSymA2.res, Oblig.all])
    generalize hq2 : cfSymA2.res.pc.eval t1 + (0x1fd8#64 + BitVec.ofNat 64 (4 * 13) - 0x1000#64) = q2 at *
    have r2 : RegsPreserved [.x13] t1 (cfSymA2.res.st.toState t1 q2) := SymState.regsPreserved rfl t1 _
    have m2 := SymState.memEq_of_nil (st := cfSymA2.res.st) rfl t1 q2
    have e2 : (cfSymA2.res.st.toState t1 q2).getReg .x13 = t1.getReg .x5 := rfl
    have p2 : (cfSymA2.res.st.toState t1 q2).pc = 0x1fd8#64 + BitVec.ofNat 64 (4 * 14) := hq2.symm.trans (bv_reloc_off 0x1fd8#64 _ _ _ (by simp [cfSymA2.res, E.eval]))
    generalize cfSymA2.res.st.toState t1 q2 = t2 at *
    refine ⟨t2, 19, le_rfl, s1.trans s2, p2, r1.trans r2 (fun _ h => h) (by decide), (r2 _ (by decide)).trans v1.1, ?_, ?_, fun m hm => (m2 m).trans (m1 m hm)⟩
    · rw [min_eq_left (by omega), e2, v1.2.2]
    · simpa only [Saved, m2] using w1

set_option maxHeartbeats 500000 in
/-- Writes the hash input block and the address of the last coefficient. -/
theorem cf_init {image : Image} {p : Word} (hc : CodeAt image p nativeCoefs)
    (addr : p = 0x1fd8#64) (shared : CodeAt image 0x2b1c#64 treeSeedCode) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 14)) (seed : BitVec 128)
    (l tree g m : Nat) (dst : Word) (hl : l < 4) (hg : g < 4096) (hm : m ≤ 12) (hd8 : dst.toNat % 8 = 0) (hd1 : 0x41a0 ≤ dst.toNat) (hd2 : dst.toNat + 808 ≤ 0x200000)
    (hseed : SkSeedInMem s seed) (h10 : s.getReg .x10 = BitVec.ofNat 64 l) (h11 : s.getReg .x11 = BitVec.ofNat 64 tree) (h12 : s.getReg .x12 = BitVec.ofNat 64 g)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 m) (h14 : s.getReg .x14 = dst) :
    ∃ t, Steps image s 26 26 t ∧ t.pc = p + BitVec.ofNat 64 (4 * 39) ∧ RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x16, .x18, .x19, .x20] s t ∧
      t.getReg .x6 = packHdr0 TAG_PRF 0 l g 0 0 0 ∧ PrfRegs t ∧ t.getReg .x12 = 0x4000#64 ∧ t.getReg .x18 = 0x4000#64 ∧ t.getReg .x19 = dst ∧
      t.getReg .x20 = BitVec.ofNat 64 (dst.toNat + 32 * (2 * m + 1)) ∧ PrfBuf t seed tree ∧ t.getMem (dst + 800#64) = dst + BitVec.ofNat 64 (32 * (2 * m)) ∧
      MemEqOutside [(0x1000, 0x1040), (dst.toNat + 800, dst.toNat + 808)] s t := by
  have hMB : 0x200000 ≤ MEMORY_BYTES := by decide
  have hA : ∀ k : Nat, k < 0x41a0 → BitVec.ofNat 64 k ≠ dst + 800#64 := fun k hk h => by
    replace h := congrArg BitVec.toNat h; simp only [wadd, wof] at h; omega
  subst p
  have sa := symRun_sound cfStart (CodeAt.sub hc 14 12 (by decide)) s hpc (by
    simp only [Result.obligs, cfStart.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h14]
    lane_acc)
  let u := cfStart.res.toState s
  have r10 : u.getReg .x10 = 4096#64 := rfl
  have sb := symRun_sound cfSeed shared u rfl (by
    simp only [Result.obligs, cfSeed.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, r10]
    decide)
  let v := cfSeed.res.toState u
  have vp : v.pc = 0x206c#64 := by
    have hb : (u.getReg .x12).ult 4096#64 = true := by
      change (s.getReg .x12).ult _ = _
      rw [h12, bv_ult_eq, bv_ofNat_toNat_of_lt (by omega)]
      exact decide_eq_true hg
    simp only [v, Result.toState, SymState.toState, cfSeed.res, E.eval, CmpOp.eval, r10, hb]
    rfl
  have sc := symRun_sound cfOut (CodeAt.sub hc 37 2 (by decide)) v vp trivial
  have mm : MemEqOutside [(0x1000, 0x1040), (dst.toNat + 800, dst.toNat + 808)] s u := by
    refine SymState.memEqOutside s _ fun kv hkv a ha => ?_
    have h1 := ha _ (List.mem_cons_self ..)
    have h2 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    simp only [cfStart.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, h14] <;> lane_ne
  have mn : MemEqOutside [(0x1010,0x1040)] u v := by
    refine SymState.memEqOutside u _ fun kv hkv a ha => ?_
    have h1 := ha _ (List.mem_cons_self ..)
    simp only at h1
    simp only [cfSeed.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, r10] <;> lane_ne
  have e6 : BitVec.ofNat 64 m <<< 6 = BitVec.ofNat 64 (32 * (2 * m)) := by
    rw [bv_shl_ofNat_eq m 6 (by decide) (by omega)]; congr 1; omega
  refine ⟨_, (sa.trans sb).trans sc, rfl, ?_, ?_, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, h14, ?_, ?_, ?_, ?_⟩
  · intro r hr; cases r <;> first | exact absurd (by decide) hr | rfl
  · rw [← packHdr0_prfHt l g 0 (by omega) hg (by decide), ← h10, ← h12]
    simp only [u, v, Result.toState_getReg, cfStart.res, cfSeed.res, cfOut.res, RegFile.get, E.eval, BinOp.eval]
    rw [show (12#64 : Word).toNat % 64 = 12 from rfl, show (16#64 : Word).toNat % 64 = 16 from rfl, show (BitVec.ofNat 64 0 : Word) <<< 28 = 0#64 from rfl, BitVec.or_zero,
      BitVec.or_comm, BitVec.or_assoc]
  · simp only [u, v, Result.toState_getReg, cfStart.res, cfSeed.res, cfOut.res, RegFile.get, E.eval, BinOp.eval, h13, h14]
    rw [show (6#64 : Word).toNat % 64 = 6 from rfl, e6]
    apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
  · change PrfBuf v seed tree
    have h16 : u.getMem 16#64 = s.getMem 16#64 := mm _ (by simp)
    have h24 : u.getMem 24#64 = s.getMem 24#64 := mm _ (by simp)
    refine ⟨(mn _ (by decide)).trans ((read_abs _ s _ _ (v := .reg .x11) rfl).trans h11), ?_⟩
    simp [v, Result.toState_getMem, cfSeed.res, memEval, Addr.eval, E.eval, r10, h16, h24, hseed.1, hseed.2]
  · change v.getMem (dst + 800#64) = dst + BitVec.ofNat 64 (32 * (2 * m))
    rw [mn (dst + 800#64) (by simp only [List.mem_singleton]; rintro r rfl; simp only [wadd, wof]; omega)]
    have h8 := (hA 4104 (by decide)).symm
    change dst + 800#64 ≠ 4104#64 at h8
    simp only [u, Result.toState_getMem, cfStart.res, memEval, Addr.eval, E.eval, BinOp.eval, h13, h14, h8, if_neg, if_pos, ↓reduceIte]
    rw [show (6#64 : Word).toNat % 64 = 6 from rfl, e6]
  · exact mm.trans (mn.mono fun a ha r hr => by
      rw [List.mem_singleton.mp hr]
      have h := ha _ (List.mem_cons_self ..)
      simp only at h ⊢
      omega)

/-- Restores the registers and returns. -/
theorem cf_exit {image : Image} {p : Word} (hc : CodeAt image p nativeCoefs)
    (addr : p = 0x1fd8#64) (reload : CodeAt image 0x2194#64 ((leafStartCode.drop 3).take 10))
    (s0 s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 64)) (hsp : StackOK s0 80)
    (h2 : s.getReg .x2 = s0.getReg .x2 + 18446744073709551536#64) (hS : Saved s0 s) :
    ∃ t, Steps image s 14 14 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x5, .x8, .x24, .x1, .x2, .x9, .x18, .x19, .x20, .x21, .x22, .x23] s t ∧
      (∀ r ∈ [Reg.x8, .x24, .x1, .x2, .x9, .x18, .x19, .x20, .x21, .x22, .x23], t.getReg r = s0.getReg r) ∧ ∀ m, t.getMem m = s.getMem m := by
  have hMB : MEMORY_BYTES < 2 ^ 63 := by decide
  obtain ⟨hs1, hs2, hs3⟩ := hsp
  obtain ⟨w1, w9, w18, w19, w20, w21, w22, w23, w8, w24⟩ := hS
  subst p
  have stP := symRun_sound cfPop (CodeAt.sub hc 64 1 (by decide)) s hpc trivial
  let u := cfPop.res.toState s
  have up : u.getReg .x2 = s0.getReg .x2 + 18446744073709551536#64 := h2
  have stL := symRun_sound cfLoads reload u rfl (by
    simp only [Result.obligs, cfLoads.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, up, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> lane_acc)
  let v := cfLoads.res.toState u
  have vp : v.getReg .x2 = s0.getReg .x2 + 18446744073709551536#64 := h2
  have stR := symRun_sound cfReturn (CodeAt.sub hc 65 3 (by decide)) v (by change (0x20dc#64 &&& ~~~1#64 : Word) = _; decide) (by
    simp only [Result.obligs, cfReturn.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, vp, BitVec.add_assoc, BitVec.reduceAdd]
    lane_acc)
  let t := cfReturn.res.toState v
  have vr : ∀ r ∈ [Reg.x8, .x24, .x1, .x2, .x9, .x18, .x19, .x20, .x21, .x22, .x23], t.getReg r = s0.getReg r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [t, v, u, Result.toState_getReg, Result.toState_getMem, cfReturn.res, cfLoads.res, cfPop.res, memEval,
        RegFile.get, E.eval, BinOp.eval, h2, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, w1, w9, w18, w19, w20, w21, w22, w23, w8, w24]
  refine ⟨t, (stP.trans stL).trans stR, ?_, ?_, vr, fun _ => rfl⟩
  · change t.getReg .x1 &&& ~~~1#64 = _
    rw [vr _ (by decide)]
  · intro r hr; cases r <;> first | exact absurd (by decide) hr | rfl

theorem Saved.frame {s0 s t : MachineState} {rs : List (Nat × Nat)} (hsp : StackOK s0 80) (h : Saved s0 s) (hm : MemEqOutside rs s t)
    (hr : ∀ r ∈ rs, r.2 ≤ 0x200000) : Saved s0 t := by
  have hMB : MEMORY_BYTES < 2 ^ 63 := by decide
  obtain ⟨hs1, hs2, hs3⟩ := hsp
  have key : ∀ k : Nat, 18446744073709551536 ≤ k → k < 18446744073709551616 → t.getMem (s0.getReg .x2 + BitVec.ofNat 64 k) = s.getMem (s0.getReg .x2 + BitVec.ofNat 64 k) :=
    fun k h1 h2 => hm _ fun r hr' => by have := hr r hr'; simp only [wadd, wof]; omega
  obtain ⟨w1, w9, w18, w19, w20, w21, w22, w23, w8, w24⟩ := h
  exact ⟨(key _ (by decide) (by decide)).trans w1, (key _ (by decide) (by decide)).trans w9, (key _ (by decide) (by decide)).trans w18,
    (key _ (by decide) (by decide)).trans w19, (key _ (by decide) (by decide)).trans w20, (key _ (by decide) (by decide)).trans w21,
    (key _ (by decide) (by decide)).trans w22, (key _ (by decide) (by decide)).trans w23,
    (key _ (by decide) (by decide)).trans w8, (key _ (by decide) (by decide)).trans w24⟩

theorem coefsOf_lt : ∀ n X, ∀ x ∈ coefsOf n X, x < P_F
  | 0, _, _, h => by simp [coefsOf] at h
  | n + 1, X, x, h => by
    rw [coefsOf, List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.mod_lt _ (by norm_num [P_F])
    · exact coefsOf_lt n _ x h

theorem coefs_run {image : Image} {b p : Word} (hM : CodeAt image b mulmodC) (hc : CodeAt image p nativeCoefs) (hp : p = b + FIELD_coefs)
    (addr : p = 0x1fd8#64) (spill : CodeAt image 0x2a78#64 treeSaveCode) (reload : CodeAt image 0x2194#64 ((leafStartCode.drop 3).take 10))
    (shared : CodeAt image 0x2b1c#64 treeSeedCode)
    (s : MachineState) (hpc : s.pc = p) (seed : BitVec 128) (l tree g : Nat) (dst : Word) (hl : l < 4) (hg : g < nGrps l)
    (hdst : CBuf dst) (hsp : StackOK s 80) (hseed : SkSeedInMem s seed)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree) (ha2 : s.getReg .x12 = BitVec.ofNat 64 g)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 (htN l)) (ha4 : s.getReg .x14 = dst) :
    SimRun image s (coefsM seed l tree g) 210000 (fun t cs c =>
      Ret s t callerClob [(0x1000, 0x1040), (0x4000, 0x41a0), (dst.toNat, dst.toNat + 808), stk s 80] ∧
      CoefAt t dst cs ∧ cs.length = grpCoefs l g ∧ Cost c 210000 13) := by
  have hH : htN l ≤ 1024 := by have : ∀ l < 4, htN l ≤ 1024 := by decide
                               exact this l hl
  have hA : dst.toNat % 8 = 0 ∧ 0x41a0 ≤ dst.toNat ∧ dst.toNat + 808 ≤ 0x200000 := by rcases hdst with rfl | rfl | rfl <;> decide
  have hA' : BitVec.ofNat 64 dst.toNat = dst := by simp
  have hg4 : 12 * g < htN l := by unfold nGrps at hg; omega
  have hm1 : 1 ≤ grpLeaves l g := by unfold grpLeaves; omega
  have hm4 : grpLeaves l g ≤ 12 := by unfold grpLeaves; omega
  obtain ⟨t1, k1, hk1, s1, p1, r1, e2, e13, w1, m1⟩ := cf_save hc addr spill s hpc g (htN l) hg4 hH hsp ha2 ha3
  rw [show min 12 (htN l - 12 * g) = grpLeaves l g from rfl] at e13
  unfold coefsM grpCalls grpCoefs
  generalize grpLeaves l g = m at *
  have hseed1 : SkSeedInMem t1 seed := hseed.of_memEqOutside m1 (fun r hr => by rw [List.mem_singleton.1 hr]; left; have := hsp.2.1; simp only [stk]; omega)
    (fun r hr => by rw [List.mem_singleton.1 hr]; left; have := hsp.2.1; simp only [stk]; omega)
  obtain ⟨t2, s2, p2, r2, f6, fR, f12, f18, f19, f20, fB, fL, m2⟩ := cf_init hc addr shared t1 p1 seed l tree g m dst hl (by omega) hm4 hA.1 hA.2.1 hA.2.2 hseed1
    ((r1 _ (by decide)).trans ha0) ((r1 _ (by decide)).trans ha1) ((r1 _ (by decide)).trans ha2) e13 ((r1 _ (by decide)).trans ha4)
  have w2 : Saved s t2 := w1.frame hsp m2 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl) <;> simp only <;> omega)
  have hR := ((cf_prf hc seed l tree g m 0 (by omega) t2 p2 f6 fR f12 ((r2 _ (by decide)).trans e13) fB).map (fun as => coefsOf (2 * m + 1) (joinAns as))).then_steps_var
    (M := 150000) (Q := fun t cs c => Ret s t callerClob [(0x1000, 0x1040), (0x4000, 0x41a0), (dst.toNat, dst.toNat + 808), stk s 80] ∧
      CoefAt t dst cs ∧ cs.length = 2 * m + 1 ∧ c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + 209000 ∧ c.blocks ≤ 13) (by
    rintro t3 cs c ⟨as, ⟨p3, r3, g9, hlen, hw, m3, rfl⟩, rfl⟩ -
    have hL : Lims t3 (4 * (m + 1)) (joinAns as) := fun j hj => by
      have h := joinAns_limb as (j / 4) (j % 4) (by omega) (Nat.mod_lt _ (by decide))
      have h' := hw (j / 4) (by omega) (j % 4) (Nat.mod_lt _ (by decide))
      rw [Nat.div_add_mod] at h
      rw [h, ← h']; congr 2; omega
    have hX : joinAns as < 2 ^ (64 * (4 * (m + 1))) := by rw [← hlen]; exact joinAns_lt as
    have m3' : MemEqOutside [(0x1000, 0x1040), (0x4000, 0x41a0)] t2 t3 := m3.mono fun a ha r hr => by
      have h1 := ha _ (List.mem_cons_self ..)
      have h2 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp only at h1 h2 ⊢ <;> omega
    obtain ⟨t4, s4, p4, r4, n4, m4⟩ := cf_digs hM hc (signerDivBody hc hp addr) (4 * (m + 1)) dst.toNat (2 * m + 1) (by omega) (by omega) hA.1 hA.2.1 hA.2.2 (by omega) (2 * m) 0 (joinAns as) (by omega)
      t3 p3 (by rw [g9]; congr 1; omega) ((r3 _ (by decide)).trans f18) (by rw [r3 _ (by decide), f19]; exact hA'.symm) ((r3 _ (by decide)).trans f20) hX hL
    have w4 : Saved s t4 := (w2.frame hsp m3' (by simp)).frame hsp m4 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl) <;> simp only <;> omega)
    obtain ⟨t5, s5, p5, r5, v5, m5⟩ := cf_exit hc addr reload s t4 p4 hsp (by rw [r4 _ (by decide), r3 _ (by decide), r2 _ (by decide), e2]) w4
    have hst := s4.trans s5
    refine ⟨_, _, t5, ?_, hst, ⟨p5, ?_, ?_⟩, ?_, coefsOf_length _ _, ?_, ?_⟩
    · interval_cases m <;> decide
    · intro r hr
      by_cases h : r ∈ [Reg.x8, .x24, .x1, .x2, .x9, .x18, .x19, .x20, .x21, .x22, .x23]
      · exact v5 r h
      · rw [r5 r, r4 r, r3 r, r2 r, r1 r] <;> (revert hr h; cases r <;> decide)
    · intro a ha
      have h1 := ha _ (List.mem_cons_self ..)
      have h2 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have h3 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      have h4 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      simp only at h1 h2 h3
      rw [m5, m4 a, m3' a, m2 a, m1 a] <;> intro r hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      · rw [hr]; exact h4
      all_goals rcases hr with rfl | rfl <;> simp only <;> omega
    · refine ⟨by rw [coefsOf_length]; omega, by rw [coefsOf_length]; omega, coefsOf_lt _ _, fun i hi => ?_, ?_⟩
      · rw [coefsOf_length] at hi
        have h := n4 i (by omega)
        rw [← coefsOf_getD (2 * m + 1) _ i hi, Nat.zero_add, ← bv_ofNat_add, hA'] at h
        simpa only [NodeAt, m5] using h
      · rw [coefsOf_length, m5, m4, m3', fL]
        · rfl
        all_goals
          intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rw [show (800#64 : Word) = BitVec.ofNat 64 800 from rfl, add_nat (by omega)]
          rcases hr with rfl | rfl <;> simp only <;> omega
    · simp only [ExecCost.add]; interval_cases m <;> simp only [ORACLE_QUERY_RISCV_CYCLES] <;> omega
    · simp only [ExecCost.add]; omega)
  have hR2 := SimRun.steps_then (s1.trans s2) hR
  rw [map_eq_bind_pure_comp] at hR2
  refine hR2.conseq (by omega) ?_
  rintro t cs c ⟨c', ⟨h1, h2, h3, h4, h5⟩, -, rfl⟩ -
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · simp only [ExecCost.add]; rw [Nat.zero_add]; omega
  · simp only [ExecCost.add]; omega

end ShrincsGolfCandidate.S2769.Machine.FieldRun
