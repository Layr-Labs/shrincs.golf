import ShrincsGolfCandidate.Match.Machine.SrBatchNeed
import ShrincsGolfCandidate.Match.Machine.SrChain
import ShrincsGolfCandidate.Match.Machine.SrTopBlk
import ShrincsGolfCandidate.Match.Machine.SrRead

section E1SrBatchUBlk

/-! # Tree search, second phase: the straight-line blocks between the calls. `uN` starts at instruction `N` of `ms_search`. -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

set_option maxRecDepth 8000

variable {M : MemPred} {image : Image} {b : Word} {patch : BitVec 32}

theorem evO (x y : Word) : BinOp.or.eval x y = x ||| y := rfl
theorem evLr (x y : Word) : BinOp.sll.eval x y = x <<< (y.toNat % 64) := rfl
macro "sr_ev2" b:ident : tactic => `(tactic| (simp only [Result.obligs, Result.obligsM, SymState.toState_getMem, $b:ident, Oblig.all, Oblig.holds, Oblig.allM, Oblig.holdsM, memEval, Addr.eval, E.eval, evA, evN, evO,
  evL _ 16 (by decide), evL _ 32 (by decide), evL _ 6 (by decide), evL _ 5 (by decide), evL _ 3 (by decide), evL _ 1 (by decide), evR _ 32 (by decide), evR _ 48 (by decide),
  BitVec.add_zero] <;> try simp only [evLr]))


open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

namespace Row

theorem batchCapHop {dead : Prop} (hc : SrCold image b dead) : Hop M image b 412 22 := by hopProof hc 16 412
theorem childMaskHop {dead : Prop} (hc : SrCold image b dead) : Hop M image b 414 54 := by hopProof hc 18 414
theorem ub6Hop {dead : Prop} (hc : SrCold image b dead) : Hop M image b 416 79 := by hopProof hc 20 416
theorem ub15Hop {dead : Prop} (hc : SrCold image b dead) : Hop M image b 417 91 := by hopProof hc 21 417
theorem childUbHop {dead : Prop} (hc : SrCold image b dead) : Hop M image b 419 115 := by hopProof hc 23 419

theorem childCall {dead : Prop} (hc : BatchAt image b patch dead) {i e j : Nat} {T : Tab} (hT : TabOK T)
    (hi : 1 ≤ i) (hj : i < T.tip0) (he : e < 2)
    {w : BitVec 32} {d : BitVec 21} (hw : (batchCode patch)[j]? = some w)
    (hd : decodeInstruction w = some (.base (.JAL .x1 d)))
    (ea : ad b j + signExtend21 d = ad b 419) {s : MachineState} (hp : s.pc = ad b j)
    (hm : OkM M (s.getReg .x9 + 120#64)) (w7 : s.getMem (s.getReg .x9 + 120#64) = T.w (2*i+e).log2 7)
    (x8 : s.getReg .x8 = BitVec.ofNat 64 i) (x20 : s.getReg .x20 = BitVec.ofNat 64 T.tip0)
    (x28 : s.getReg .x28 = BitVec.ofNat 64 (2*i+e))
    (x5 : s.getReg .x5 = BitVec.ofNat 64 (2*i+e) <<< ((T.w (2*i+e).log2 5).toNat % 64))
    (hj1 : 1 ≤ j := by decide) :
    ∃ t, Path M image b 13 (j+1) [.x1,.x5,.x6,.x28] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x5 + t.getReg .x6 = BitVec.ofNat 64 (T.ub (2*i+e)) := by
  obtain ⟨u,h,pc,ra,g,m⟩ := enter1 (M := M) hc.search hj1 hw hd (Or.inl rfl) (childUbHop hc.toSrCold) ea s hp
  obtain ⟨t,z,pt,l,n,v⟩ := childUb (M := M) hc.fix u pc (by rwa [g _ (by decide)])
  refine ⟨t, ⟨seq (n := 2) ⟨2,2,le_rfl,le_rfl,h⟩ z, by rw [pt, ra, adEven1 hc.search], g.trans l (by decide) (by decide)⟩,
    fun a => (n a).trans (m a), ?_⟩
  have hh := hT.tip0.2
  have hMem : MEMORY_BYTES = 2^24 := rfl
  have nd := kidNd hi hj e he
  rw [g .x20 (by decide), g .x8 (by decide), x20, x8, tn (by omega), tn (by omega), m, g .x9 (by decide), w7,
    g .x5 (by decide), g .x28 (by decide), x5, x28, Nat.mod_eq_of_lt (hT.sh _ nd)] at v
  rw [← (hT.ub _ nd).1, Tab.shift, Tab.bias]
  split at v
  · simp only [if_pos (show T.packed (2*i+e) by unfold Tab.packed; omega), v.1, v.2]; rfl
  · simp only [if_neg (show ¬T.packed (2*i+e) by unfold Tab.packed; omega), v.1, v.2]; rw [zero_add]

end Row

shrincs_block cu200 := symRun { noAlias := true } (bs 200 4) 0x1000#64 4
theorem u200raw (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 200) (hw : OkM M (s.getReg .x9 + 104#64)) :
    ∃ t, StpM M image b 4 204 [.x5,.x6,.x28,.x26] s t ∧
      t.getReg .x28 = (s.getReg .x8 <<< 1) ∧
      t.getReg .x5 = (s.getReg .x8 <<< 1) <<< ((s.getMem (s.getReg .x9 + 104#64)).toNat % 64) ∧
      t.getReg .x26 = 0#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu200 rfl (batchSub hc 200 4 (by decide)) s hpc (by sr_ev2 cu200.res; exact hw), ?_, SymState.regsPreserved rfl s _⟩, rfl, rfl, rfl, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu200.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu205 := symRun { noAlias := true } (bs 205 4) 0x1000#64 4
theorem u205raw (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 205) (hm : OkM M (s.getReg .x5 + s.getReg .x6)) :
    ∃ t, StpM M image b 4 209 [.x5,.x27] s t ∧
      t.getReg .x27 = (s.getMem (s.getReg .x5 + s.getReg .x6) <<< 32) >>> 32 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu205 rfl (batchSub hc 205 4 (by decide)) s hpc (by sr_ev2 cu205.res; exact hm), ?_, SymState.regsPreserved rfl s _⟩, rfl, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu205.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu209 := symRun { noAlias := true } (bs 209 1) 0x1000#64 9
theorem u209 (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 209) :
    ∃ t, StpM M image b 1 (if s.getReg .x27 = 0#64 then 271 else 210) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu209 rfl (batchSub hc 209 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu209.res, E.eval]; exact pcT (by sr_c) rfl rfl

shrincs_block cu210 := symRun { noAlias := true } (bs 210 1) 0x1000#64 9
theorem u210 (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 210) :
    ∃ t, StpM M image b 1 211 [.x14] s t ∧
      t.getReg .x14 = 1#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu210 rfl (batchSub hc 210 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu210.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu212 := symRun { noAlias := true } (bs 212 2) 0x1000#64 2
theorem u212 (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 212) :
    ∃ t, StpM M image b 2 214 [.x10, .x11] s t ∧
      t.getReg .x10 = s.getReg .x27 + 18446744073709551615#64 ∧
      t.getReg .x11 = 0#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu212 rfl (batchSub hc 212 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu212.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu215 := symRun { noAlias := true } (bs 215 3) 0x1000#64 3
theorem u215 (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 215) :
    ∃ t, StpM M image b 3 (if ((s.getReg .x8) <<< 1).toNat < (s.getReg .x20).toNat then 218 else 219) [.x5, .x31] s t ∧
      t.getReg .x5 = (s.getReg .x8) <<< 1 ∧
      t.getReg .x31 = 0#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu215 rfl (batchSub hc 215 3 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu215.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem u218 {dead : Prop} (hc : BatchAt image b patch dead) {T : Tab} (hT : TabOK T) (hdead : T.tip0 ≠ 412 → dead) {i : Nat} (hi : i < T.tip0)
    (s : MachineState) (hpc : s.pc = ad b 218) (h0 : OkM M (s.getReg .x9 + 88#64))
    (x8 : s.getReg .x8 = BitVec.ofNat 64 i) (x20 : s.getReg .x20 = BitVec.ofNat 64 T.tip0)
    (w3 : s.getMem (s.getReg .x9 + 88#64) = T.w (2*i).log2 3) :
    ∃ t, Row.Path M image b 14 219 [.x1,.x31] s t ∧ t.getReg .x31 = T.mask (2*i) ∧
      ∀ a, t.getMem a = s.getMem a := by
  have hMem : MEMORY_BYTES = 2^24 := rfl
  have ht := hT.tip0.2
  obtain ⟨t,h,m,v⟩ := Row.loadCall1 (M := M) (i := 218) hc.search (by decide) rfl rfl (Row.childMaskHop hc.toSrCold)
    (by unfold ad; rw [BitVec.add_assoc]; rfl) (Row.childMask hc.fix) hpc h0 (by rw [x20, tn (by omega)]; exact hdead)
  rw [x20, x8, tn (by omega), tn (by omega), show s.getMem (s.getReg .x9 + BitVec.ofNat 64 88) = _ from w3] at v
  refine ⟨t,h,v.trans ?_,m⟩
  have a : (T.tip0 = 412 ∧ 103 ≤ i ∧ i < 128) ↔ T.packed (2*i) := by unfold Tab.packed; omega
  have d : (T.tip0 = 992 ∧ 248 ≤ i ∧ i < 256) ↔ (T.tip0 = 992 ∧ 496 ≤ 2*i ∧ 2*i < 512) := by omega
  simp only [Row.choose, Tab.mask, a, d]

shrincs_block cu219 := symRun { noAlias := true } (bs 219 6) 0x1000#64 6
theorem u219raw (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 219) (hw : OkM M (s.getReg .x9 + 104#64)) (hm : OkM M (s.getReg .x10)) :
    ∃ t, StpM M image b 6 225 [.x5,.x6,.x28,.x30] s t ∧
      t.getReg .x28 = (s.getReg .x5 ||| 1#64) ∧
      t.getReg .x5 = (s.getReg .x5 ||| 1#64) <<< ((s.getMem (s.getReg .x9 + 104#64)).toNat % 64) ∧
      t.getReg .x30 = (s.getMem (s.getReg .x10) &&& s.getReg .x31) <<< 3 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu219 rfl (batchSub hc 219 6 (by decide)) s hpc (by sr_ev2 cu219.res; exact ⟨hw,hm⟩), ?_, SymState.regsPreserved rfl s _⟩, rfl, rfl, rfl, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu219.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu226 := symRun { noAlias := true } (bs 226 3) 0x1000#64 3
theorem u226raw (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 226) (hm : OkM M (s.getReg .x5 + s.getReg .x6 + s.getReg .x30)) :
    ∃ t, StpM M image b 3 229 [.x5] s t ∧
      t.getReg .x5 = s.getMem (s.getReg .x5 + s.getReg .x6 + s.getReg .x30) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu226 rfl (batchSub hc 226 3 (by decide)) s hpc (by sr_ev2 cu226.res; exact hm), ?_, SymState.regsPreserved rfl s _⟩, rfl, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu226.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu229 := symRun { noAlias := true } (bs 229 3) 0x1000#64 3
theorem u229 (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 229) (h0 : OkM M (s.getReg .x2 + 112#64)) :
    ∃ t, StpM M image b 3 232 [.x5] s t ∧
      t.getReg .x5 = ((s.getReg .x5) <<< 32) >>> 32 ∧
      ∀ a, t.getMem a = if a = s.getReg .x2 + 112#64 then ((s.getReg .x5) <<< 32) >>> 32 else s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu229 rfl (batchSub hc 229 3 (by decide)) s hpc (by sr_ev2 cu229.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), fun a => by sr_ev2 cu229.res⟩
  rw [SymState.toState_pc]; dsimp only [cu229.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu232 := symRun { noAlias := true } (bs 232 2) 0x1000#64 2
theorem u232 (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 232) (h0 : OkM M (s.getReg .x2 + 112#64)) :
    ∃ t, StpM M image b 2 (if s.getMem (s.getReg .x2 + 112#64) = 0#64 then 261 else 234) [.x7] s t ∧
      t.getReg .x7 = s.getMem (s.getReg .x2 + 112#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu232 rfl (batchSub hc 232 2 (by decide)) s hpc (by sr_ev2 cu232.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu232.res, E.eval]; exact pcT (by sr_c) rfl rfl

shrincs_block cu235 := symRun { noAlias := true } (bs 235 1) 0x1000#64 1
theorem u235raw (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 235) :
    ∃ t, StpM M image b 1 (if s.getReg .x26 = s.getReg .x5 then 261 else 236) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu235 rfl (batchSub hc 235 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu235.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem u234 {dead : Prop} (hc : BatchAt image b patch dead) {T : Tab} (hT : TabOK T) (hM : TabM M T) (hdead : T.tip0 ≠ 412 → dead) {i : Nat} (hi : T.Nd i)
    (s : MachineState) (hpc : s.pc = ad b 234) (env : Env T s) (atN : AtN T s i) :
    ∃ t, Row.Path M image b 15 (if s.getReg .x26 = BitVec.ofNat 64 (T.cap i) then 261 else 236) [.x1,.x5] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have hm := hM.okRow hT hi (k := 2) (by decide)
  have w := rowW hT env hi (k := 2) (by decide)
  rw [← ad8, ← atN.2] at hm w
  have hMem : MEMORY_BYTES = 2^24 := rfl
  have ht := hT.tip0.2
  have h₂ := hi.2
  obtain ⟨u,h,m,v⟩ := Row.loadCall1 (M := M) (i := 234) hc.search (by decide) rfl rfl (Row.batchCapHop hc.toSrCold)
    (by unfold ad; rw [BitVec.add_assoc]; rfl) (Row.cap5 hc.fix) hpc hm (by rw [env.s4, tn (by omega)]; exact hdead)
  rw [env.s4, atN.1, tn (by omega), tn (by omega), show s.getMem (s.getReg .x9 + BitVec.ofNat 64 16) = _ from w] at v
  obtain ⟨t,k,n⟩ := u235raw (M := M) hc.search u h.pc
  rw [h.keep .x26, v.trans (hT.cap _ hi).1] at k
  exact ⟨t, h.trans (Row.pathOf k) [.x1,.x5], fun a => (n a).trans (m a)⟩

shrincs_block cu236 := symRun { noAlias := true } (bs 236 9) 0x1000#64 9
theorem u236 (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 236) (h0 : ((s.getReg .x7 + 18446744073709551615#64) <<< 3) + 1196032#64 ≠ s.getReg .x2 + 128#64) (h1 : OkM M (((s.getReg .x7 + 18446744073709551615#64) <<< 3) + 1196032#64)) (h2 : OkM M (s.getReg .x2 + 128#64)) :
    ∃ t, StpM M image b 9 245 [.x5, .x6, .x10, .x11] s t ∧
      t.getReg .x5 = s.getMem (((s.getReg .x7 + 18446744073709551615#64) <<< 3) + 1196032#64) ∧
      t.getReg .x6 = 1196032#64 ∧
      t.getReg .x10 = s.getReg .x27 + 18446744073709551615#64 ∧
      t.getReg .x11 = s.getReg .x7 + 18446744073709551615#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x2 + 128#64 then (s.getReg .x27 + 18446744073709551615#64) ||| ((s.getReg .x7 + 18446744073709551615#64) <<< 16) else s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu236 rfl (batchSub hc 236 9 (by decide)) s hpc (by sr_ev2 cu236.res; exact ⟨h0, h1, h2⟩), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), (rfl), (rfl), fun a => by sr_ev2 cu236.res⟩
  rw [SymState.toState_pc]; dsimp only [cu236.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu246 := symRun { noAlias := true } (bs 246 5) 0x1000#64 5
theorem u246 (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 246) (h0 : OkM M (s.getReg .x2 + 112#64)) (h1 : OkM M (s.getReg .x11 + 16#64)) :
    ∃ t, StpM M image b 5 (if s.getReg .x5 = 0#64 then 251 else 255) [.x6] s t ∧
      t.getReg .x6 = s.getReg .x5 + 18446744073709551615#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x2 + 112#64 then (s.getMem (s.getReg .x11 + 16#64)) >>> 48 else s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu246 rfl (batchSub hc 246 5 (by decide)) s hpc (by sr_ev2 cu246.res; exact ⟨h0, h1⟩), ?_, SymState.regsPreserved rfl s _⟩, (rfl), fun a => by sr_ev2 cu246.res⟩
  rw [SymState.toState_pc]; dsimp only [cu246.res, E.eval]; exact pcF (by sr_c) rfl rfl

shrincs_block cu252 := symRun { noAlias := true } (bs 252 1) 0x1000#64 9
theorem u252 (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 252) (h0 : OkM M (s.getReg .x2 + 128#64)) :
    ∃ t, StpM M image b 1 253 [.x12] s t ∧
      t.getReg .x12 = s.getMem (s.getReg .x2 + 128#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu252 rfl (batchSub hc 252 1 (by decide)) s hpc (by sr_ev2 cu252.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu252.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu254 := symRun { noAlias := true } (bs 254 1) 0x1000#64 9
theorem u254 (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 254) :
    ∃ t, StpM M image b 1 255 [.x6] s t ∧
      t.getReg .x6 = s.getReg .x25 + 18446744073709551615#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu254 rfl (batchSub hc 254 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu254.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu255 := symRun { noAlias := true } (bs 255 6) 0x1000#64 6
theorem u255 (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 255) (h0 : OkM M (((s.getReg .x26) <<< 3) + 1245184#64)) :
    ∃ t, StpM M image b 6 232 [.x5, .x7, .x26] s t ∧
      t.getReg .x5 = ((s.getReg .x26) <<< 3) + 1245184#64 ∧
      t.getReg .x7 = (s.getReg .x26) <<< 3 ∧
      t.getReg .x26 = s.getReg .x26 + 1#64 ∧
      ∀ a, t.getMem a = if a = ((s.getReg .x26) <<< 3) + 1245184#64 then s.getReg .x6 else s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu255 rfl (batchSub hc 255 6 (by decide)) s hpc (by sr_ev2 cu255.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), (rfl), fun a => by sr_ev2 cu255.res⟩
  rw [SymState.toState_pc]; dsimp only [cu255.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu261 := symRun { noAlias := true } (bs 261 1) 0x1000#64 9
theorem u261 (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 261) :
    ∃ t, StpM M image b 1 262 [.x14] s t ∧
      t.getReg .x14 = 0#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu261 rfl (batchSub hc 261 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu261.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu264 := symRun { noAlias := true } (bs 264 1) 0x1000#64 1
theorem u264raw (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 264) :
    ∃ t, StpM M image b 1 (if s.getReg .x26 = s.getReg .x5 then 271 else 265) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu264 rfl (batchSub hc 264 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu264.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem u263 {dead : Prop} (hc : BatchAt image b patch dead) {T : Tab} (hT : TabOK T) (hM : TabM M T) (hdead : T.tip0 ≠ 412 → dead) {i : Nat} (hi : T.Nd i)
    (s : MachineState) (hpc : s.pc = ad b 263) (env : Env T s) (atN : AtN T s i) :
    ∃ t, Row.Path M image b 15 (if s.getReg .x26 = BitVec.ofNat 64 (T.cap i) then 271 else 265) [.x1,.x5] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have hm := hM.okRow hT hi (k := 2) (by decide)
  have w := rowW hT env hi (k := 2) (by decide)
  rw [← ad8, ← atN.2] at hm w
  have hMem : MEMORY_BYTES = 2^24 := rfl
  have ht := hT.tip0.2
  have h₂ := hi.2
  obtain ⟨u,h,m,v⟩ := Row.loadCall1 (M := M) (i := 263) hc.search (by decide) rfl rfl (Row.batchCapHop hc.toSrCold)
    (by unfold ad; rw [BitVec.add_assoc]; rfl) (Row.cap5 hc.fix) hpc hm (by rw [env.s4, tn (by omega)]; exact hdead)
  rw [env.s4, atN.1, tn (by omega), tn (by omega), show s.getMem (s.getReg .x9 + BitVec.ofNat 64 16) = _ from w] at v
  obtain ⟨t,k,n⟩ := u264raw (M := M) hc.search u h.pc
  rw [h.keep .x26, v.trans (hT.cap _ hi).1] at k
  exact ⟨t, h.trans (Row.pathOf k) [.x1,.x5], fun a => (n a).trans (m a)⟩

shrincs_block cu265 := symRun { noAlias := true } (bs 265 2) 0x1000#64 2
theorem u265 (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 265) :
    ∃ t, StpM M image b 2 267 [.x10, .x11] s t ∧
      t.getReg .x10 = s.getReg .x27 + 18446744073709551615#64 ∧
      t.getReg .x11 = 0#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu265 rfl (batchSub hc 265 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu265.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu268 := symRun { noAlias := true } (bs 268 3) 0x1000#64 3
theorem u268 (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 268) (h0 : OkM M (s.getReg .x10 + 16#64)) :
    ∃ t, StpM M image b 3 209 [.x27] s t ∧
      t.getReg .x27 = (s.getMem (s.getReg .x10 + 16#64)) >>> 48 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu268 rfl (batchSub hc 268 3 (by decide)) s hpc (by sr_ev2 cu268.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu268.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu273 := symRun { noAlias := true } (bs 273 2) 0x1000#64 2
theorem u273 (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 273) :
    ∃ t, StpM M image b 2 (if (s.getReg .x8).toNat < (s.getReg .x20).toNat then 275 else 276) [.x31] s t ∧
      t.getReg .x31 = 0#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu273 rfl (batchSub hc 273 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu273.res, E.eval]; exact pcF (by sr_c) rfl rfl



shrincs_block cu276 := symRun { noAlias := true } (bs 276 2) 0x1000#64 9
theorem u276 (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 276) :
    ∃ t, RunM M image s t 5 ∧ t.pc = ad b 278 ∧ RegsPreserved [.x5, .x31] s t ∧
      t.getReg .x5 = s.getReg .x8 &&& 1#64 ∧
      t.getReg .x31 = s.getReg .x31 * (s.getReg .x8 &&& 1#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨cu276.res.steps, cu276.res.cycles, by decide, by decide, symRun_msteps_reloc (M := M) cu276 rfl (batchSub hc 276 2 (by decide)) s hpc (by trivial)⟩, ?_, SymState.regsPreserved rfl s _, (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu276.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu279 := symRun { noAlias := true } (bs 279 1) 0x1000#64 1
theorem u279raw (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 279) :
    ∃ t, StpM M image b 1 280 [.x5] s t ∧
      t.getReg .x5 = s.getReg .x8 <<< ((s.getReg .x6).toNat % 64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu279 rfl (batchSub hc 279 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, rfl, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu279.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu281 := symRun { noAlias := true } (bs 281 3) 0x1000#64 3
theorem u281raw (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 281) :
    ∃ t, StpM M image b 3 284 [.x5,.x6] s t ∧
      t.getReg .x5 = s.getReg .x5 + s.getReg .x6 ∧
      t.getReg .x6 = s.getReg .x5 + s.getReg .x6 + (s.getReg .x31 <<< 3) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu281 rfl (batchSub hc 281 3 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, rfl, rfl, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu281.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu287 := symRun { noAlias := true } (bs 287 1) 0x1000#64 1
theorem u287raw (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 287) :
    ∃ t, StpM M image b 1 288 [.x14] s t ∧
      t.getReg .x14 = 48#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu287 rfl (batchSub hc 287 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, rfl, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu287.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu289 := symRun { noAlias := true } (bs 289 3) 0x1000#64 3
theorem u289raw (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 289) :
    ∃ t, StpM M image b 3 292 [.x11,.x12] s t ∧
      t.getReg .x11 = 1245184#64 ∧
      t.getReg .x12 = (s.getReg .x26 <<< 3) + 1245184#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu289 rfl (batchSub hc 289 3 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, rfl, rfl, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu289.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu292 := symRun { noAlias := true } (bs 292 1) 0x1000#64 9
theorem u292 (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 292) :
    ∃ t, StpM M image b 1 (if (s.getReg .x11).toNat < (s.getReg .x12).toNat then 293 else 304) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu292 rfl (batchSub hc 292 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu292.res, E.eval]; exact pcF (by sr_c) rfl rfl

shrincs_block cu293 := symRun { noAlias := true } (bs 293 9) 0x1000#64 9
theorem u293 (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 293) (h0 : OkM M (s.getReg .x13 + ((((s.getMem (s.getReg .x11)) <<< 1) + s.getMem (s.getReg .x11)) <<< 3) + 16#64)) (h1 : OkM M (s.getReg .x11)) :
    ∃ t, StpM M image b 9 (if (s.getMem (s.getReg .x13 + ((((s.getMem (s.getReg .x11)) <<< 1) + s.getMem (s.getReg .x11)) <<< 3) + 16#64)) >>> 48 = 0#64 then 302 else 292) [.x5, .x10, .x11] s t ∧
      t.getReg .x5 = (s.getMem (s.getReg .x13 + ((((s.getMem (s.getReg .x11)) <<< 1) + s.getMem (s.getReg .x11)) <<< 3) + 16#64)) >>> 48 ∧
      t.getReg .x10 = s.getMem (s.getReg .x11) ∧
      t.getReg .x11 = s.getReg .x11 + 8#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu293 rfl (batchSub hc 293 9 (by decide)) s hpc (by sr_ev2 cu293.res; exact ⟨h0, h1⟩), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu293.res, E.eval]; exact pcF (by sr_c) rfl rfl

shrincs_block cu303 := symRun { noAlias := true } (bs 303 1) 0x1000#64 9
theorem u303 (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 303) :
    ∃ t, StpM M image b 1 292 [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu303 rfl (batchSub hc 303 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu303.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu122 := symRun { noAlias := true } (bs 122 3) 0x1000#64 3
theorem u122 (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 122) (h0 : OkM M (s.getReg .x22 + ((s.getReg .x8) <<< 5))) :
    ∃ t, StpM M image b 3 125 [.x5, .x24, .x25] s t ∧
      t.getReg .x5 = (s.getReg .x8) <<< 5 ∧
      t.getReg .x24 = s.getReg .x22 + ((s.getReg .x8) <<< 5) ∧
      t.getReg .x25 = s.getMem (s.getReg .x22 + ((s.getReg .x8) <<< 5)) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu122 rfl (batchSub hc 122 3 (by decide)) s hpc (by sr_ev2 cu122.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu122.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu125 := symRun { noAlias := true } (bs 125 1) 0x1000#64 9
theorem u125 (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 125) :
    ∃ t, StpM M image b 1 (if (s.getReg .x25).toNat < (s.getReg .x21).toNat then 126 else 129) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu125 rfl (batchSub hc 125 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu125.res, E.eval]; exact pcF (by sr_c) rfl rfl

shrincs_block cu128 := symRun { noAlias := true } (bs 128 1) 0x1000#64 9
theorem u128 (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 128) :
    ∃ t, StpM M image b 1 125 [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu128 rfl (batchSub hc 128 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu128.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu129 := symRun { noAlias := true } (bs 129 3) 0x1000#64 3
theorem u129 (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 129) (h0 : OkM M (s.getReg .x24 + 8#64)) :
    ∃ t, StpM M image b 3 132 [.x5, .x26] s t ∧
      t.getReg .x5 = 1245184#64 ∧
      t.getReg .x26 = 0#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x24 + 8#64 then s.getReg .x25 else s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu129 rfl (batchSub hc 129 3 (by decide)) s hpc (by sr_ev2 cu129.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), fun a => by sr_ev2 cu129.res; rfl⟩
  rw [SymState.toState_pc]; dsimp only [cu129.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu136 := symRun { noAlias := true } (bs 136 1) 0x1000#64 9
theorem u136 (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 136) :
    ∃ t, StpM M image b 1 271 [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu136 rfl (batchSub hc 136 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu136.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu137 := symRun { noAlias := true } (bs 137 3) 0x1000#64 3
theorem u137 (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 137) (h0 : OkM M (s.getReg .x22 + ((s.getReg .x8) <<< 5))) :
    ∃ t, StpM M image b 3 140 [.x5, .x24, .x25] s t ∧
      t.getReg .x5 = (s.getReg .x8) <<< 5 ∧
      t.getReg .x24 = s.getReg .x22 + ((s.getReg .x8) <<< 5) ∧
      t.getReg .x25 = s.getMem (s.getReg .x22 + ((s.getReg .x8) <<< 5)) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu137 rfl (batchSub hc 137 3 (by decide)) s hpc (by sr_ev2 cu137.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu137.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu141 := symRun { noAlias := true } (bs 141 1) 0x1000#64 1
theorem u141raw (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 141) :
    ∃ t, StpM M image b 1 (if (s.getReg .x25).toNat < (s.getReg .x5).toNat then 142 else 168) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu141 rfl (batchSub hc 141 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu141.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem u140 {dead : Prop} (hc : BatchAt image b patch dead) {T : Tab} (hT : TabOK T) (hM : TabM M T) (hdead : T.tip0 ≠ 412 → dead) {i : Nat} (hi : T.Nd i)
    (s : MachineState) (hpc : s.pc = ad b 140) (env : Env T s) (atN : AtN T s i) :
    ∃ t, Row.Path M image b 15 (if (s.getReg .x25).toNat < (BitVec.ofNat 64 (T.cap i)).toNat then 142 else 168) [.x1,.x5] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have hm := hM.okRow hT hi (k := 2) (by decide)
  have w := rowW hT env hi (k := 2) (by decide)
  rw [← ad8, ← atN.2] at hm w
  have hMem : MEMORY_BYTES = 2^24 := rfl
  have ht := hT.tip0.2
  have h₂ := hi.2
  obtain ⟨u,h,m,v⟩ := Row.loadCall1 (M := M) (i := 140) hc.search (by decide) rfl rfl (Row.batchCapHop hc.toSrCold)
    (by unfold ad; rw [BitVec.add_assoc]; rfl) (Row.cap5 hc.fix) hpc hm (by rw [env.s4, tn (by omega)]; exact hdead)
  rw [env.s4, atN.1, tn (by omega), tn (by omega), show s.getMem (s.getReg .x9 + BitVec.ofNat 64 16) = _ from w] at v
  obtain ⟨t,k,n⟩ := u141raw (M := M) hc.search u h.pc
  rw [h.keep .x25, v.trans (hT.cap _ hi).1] at k
  exact ⟨t, h.trans (Row.pathOf k) [.x1,.x5], fun a => (n a).trans (m a)⟩

shrincs_block cu142 := symRun { noAlias := true } (bs 142 2) 0x1000#64 2
theorem u142 (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 142) (h0 : OkM M (s.getReg .x24 + 24#64)) :
    ∃ t, StpM M image b 2 (if s.getMem (s.getReg .x24 + 24#64) = 0#64 then 144 else 164) [.x7] s t ∧
      t.getReg .x7 = s.getMem (s.getReg .x24 + 24#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu142 rfl (batchSub hc 142 2 (by decide)) s hpc (by sr_ev2 cu142.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu142.res, E.eval]; exact pcF (by sr_c) rfl rfl

shrincs_block cu144 := symRun { noAlias := true } (bs 144 7) 0x1000#64 7
theorem u144 (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 144) (h0 : OkM M (s.getReg .x22 + ((s.getReg .x8) <<< 6) + 40#64)) (h1 : OkM M (s.getReg .x22 + ((s.getReg .x8) <<< 6) + 8#64)) (h2 : OkM M (s.getReg .x24 + 8#64)) :
    ∃ t, StpM M image b 7 (if (s.getMem (s.getReg .x24 + 8#64)).toNat < (s.getMem (s.getReg .x22 + ((s.getReg .x8) <<< 6) + 8#64) + s.getMem (s.getReg .x22 + ((s.getReg .x8) <<< 6) + 40#64)).toNat then 151 else 168) [.x5, .x6, .x7, .x28, .x29] s t ∧
      t.getReg .x5 = s.getMem (s.getReg .x24 + 8#64) ∧
      t.getReg .x6 = s.getReg .x22 + ((s.getReg .x8) <<< 6) ∧
      t.getReg .x7 = s.getMem (s.getReg .x22 + ((s.getReg .x8) <<< 6) + 8#64) ∧
      t.getReg .x28 = s.getMem (s.getReg .x22 + ((s.getReg .x8) <<< 6) + 40#64) ∧
      t.getReg .x29 = s.getMem (s.getReg .x22 + ((s.getReg .x8) <<< 6) + 8#64) + s.getMem (s.getReg .x22 + ((s.getReg .x8) <<< 6) + 40#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu144 rfl (batchSub hc 144 7 (by decide)) s hpc (by sr_ev2 cu144.res; exact ⟨h0, h1, h2⟩), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu144.res, E.eval]; exact pcF (by sr_c) rfl rfl

shrincs_block cu151 := symRun { noAlias := true } (bs 151 3) 0x1000#64 3
theorem u151 (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 151) :
    ∃ t, StpM M image b 3 (if s.getReg .x5 &&& 1#64 = 0#64 then 155 else 154) [.x6, .x10] s t ∧
      t.getReg .x6 = s.getReg .x5 &&& 1#64 ∧
      t.getReg .x10 = (s.getReg .x5) >>> 1 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu151 rfl (batchSub hc 151 3 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu151.res, E.eval]; exact pcT (by sr_c) rfl rfl

shrincs_block cu154 := symRun { noAlias := true } (bs 154 1) 0x1000#64 9
theorem u154 (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 154) :
    ∃ t, StpM M image b 1 155 [.x7] s t ∧
      t.getReg .x7 = s.getReg .x28 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu154 rfl (batchSub hc 154 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu154.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu155 := symRun { noAlias := true } (bs 155 1) 0x1000#64 9
theorem u155 (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 155) :
    ∃ t, StpM M image b 1 (if (s.getReg .x10).toNat < (s.getReg .x7).toNat then 159 else 156) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu155 rfl (batchSub hc 155 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu155.res, E.eval]; exact pcT (by sr_c) rfl rfl

shrincs_block cu156 := symRun { noAlias := true } (bs 156 3) 0x1000#64 3
theorem u156 (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 156) (h0 : OkM M (s.getReg .x24 + 8#64)) :
    ∃ t, StpM M image b 3 140 [.x5] s t ∧
      t.getReg .x5 = s.getReg .x5 + 1#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x24 + 8#64 then s.getReg .x5 + 1#64 else s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu156 rfl (batchSub hc 156 3 (by decide)) s hpc (by sr_ev2 cu156.res; exact h0), ?_, SymState.regsPreserved rfl s _⟩, (rfl), fun a => by sr_ev2 cu156.res; rfl⟩
  rw [SymState.toState_pc]; dsimp only [cu156.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu159 := symRun { noAlias := true } (bs 159 3) 0x1000#64 3
theorem u159 (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 159) :
    ∃ t, StpM M image b 3 162 [.x8, .x9] s t ∧
      t.getReg .x8 = ((s.getReg .x8) <<< 1) + s.getReg .x6 ∧
      t.getReg .x9 = s.getReg .x9 + 64#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu159 rfl (batchSub hc 159 3 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu159.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu163 := symRun { noAlias := true } (bs 163 1) 0x1000#64 9
theorem u163 (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 163) :
    ∃ t, StpM M image b 1 140 [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu163 rfl (batchSub hc 163 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu163.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

shrincs_block cu167 := symRun { noAlias := true } (bs 167 1) 0x1000#64 9
theorem u167 (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 167) :
    ∃ t, StpM M image b 1 140 [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M) cu167 rfl (batchSub hc 167 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [cu167.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrBatchUBlk

section E1SrBatchTool

/-! # Tree search, second phase: frames and calls -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {M : MemPred} {image : Image} {b : Word} {patch : BitVec 32} {T : Tab}

theorem outB {rs : List (Nat × Nat)} {s t : MachineState} (h : MemEqOutside rs s t) {a : Nat} (ha : a < MEMORY_BYTES) (hr : ∀ r ∈ rs, a < r.1 ∨ r.2 ≤ a) :
    t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := h _ fun r hm => by rw [tn ha.le]; exact hr r hm

theorem Env.frameB (hT : TabOK T) {s t : MachineState} (h : Env T s) (hr : ∀ r ∈ [Reg.x2, .x18, .x19, .x20, .x21, .x22, .x23], t.getReg r = s.getReg r)
    (hm : ∀ a < MEMORY_BYTES, ¬ Scr T a → (a < 0x110000 ∨ srTabHi ≤ a) → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) : Env T t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  refine ⟨(hr _ (by decide)).trans h.sp, (hr _ (by decide)).trans h.s2, (hr _ (by decide)).trans h.s3, (hr _ (by decide)).trans h.s4, (hr _ (by decide)).trans h.s5,
    (hr _ (by decide)).trans h.s6, (hr _ (by decide)).trans h.s7, fun d hd k hk => ?_, ?_⟩
  · have h0 := hT.tb
    have h3 := hT.tbo (T.tb + 64 * d + 8 * k) (by omega) (by omega)
    exact (hm _ (by omega) h3.1 h3.2).trans (h.tab d hd k hk)
  · exact h.inp.frame hT fun a lo up =>
      hm a (by omega) (by unfold Scr; have := hT.F; omega) (Or.inl (by omega))

theorem callB {dead : Prop} (hb : BatchAt image b patch dead) (i k : Nat) (w : BitVec 32) (off : BitVec 21) (hw : (batchCode patch)[i]? = some w) (hd : decodeInstruction w = some (.base (.JAL .x1 off)))
    (ho : BitVec.ofNat 64 (4 * i) + signExtend21 off = BitVec.ofNat 64 (4 * k)) (s : MachineState) (hpc : s.pc = ad b i) (hi : 1 ≤ i := by decide) :
    ∃ t, MSteps M image s 1 1 t ∧ t.pc = ad b k ∧ t.getReg .x1 = ad b (i + 1) ∧ RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t, h1, h2, h3⟩ := callSM1 (M := M) hb.search hi hw hd s hpc
  exact ⟨t, h1, by rw [h2, ad, BitVec.add_assoc, ho], h3⟩

theorem Own.rangeB (hT : TabOK T) {j a : Nat} (hj : j < 2 * T.tip0) (h : Own T j a) : 0x110000 ≤ a ∧ a < srTabHi := by
  have h0 := hT.tip0.2
  rcases h with h | ⟨h, h1 | h1 | h1⟩
  · unfold Tab.sa at h; omega
  · have := hT.eb j h; omega
  · have := hT.lb j h; omega
  · have := hT.ub j h; omega

theorem NodeL.frameB {s t : MachineState} {i rd : Nat} {es : List PEnt} (hi : T.Nd i) (hm : ∀ a, Own T i a → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a))
    (h : NodeL T s i rd es) : NodeL T t i rd es := by
  have hr := h.room
  have he : ∀ j < es.length, ∀ z < 24, t.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + z)) = s.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + z)) := fun j hj z hz =>
    hm _ (Or.inr ⟨hi, Or.inl ⟨by omega, by omega⟩⟩)
  have hl : ∀ j < es.length, lw t (T.eb i) j = lw s (T.eb i) j := fun j hj => by unfold lw; rw [he j hj 16 (by omega)]
  have hf : ∀ f, ∀ j < es.length, fld f t (T.eb i) j = fld f s (T.eb i) j := fun f j hj => by unfold fld; rw [hl j hj]
  refine ⟨(hm _ (Or.inl ⟨le_rfl, by omega⟩)).trans h.cnt, hr, h.le, fun j hj => ?_, fun j hj h' => (hf _ j hj).trans (h.nx j hj h'), fun j hj => ?_, fun x hx => ?_⟩
  · obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := h.ents j hj
    exact ⟨⟨(he j hj 0 (by omega)).trans h1, (he j hj 8 (by omega)).trans h2, h3⟩, by rw [hl j hj]; exact h4, h5⟩
  · rw [hf _ j hj]; exact h.us j hj
  · obtain ⟨h1, h2⟩ := h.bk x hx
    refine ⟨(hm _ (Or.inr ⟨hi, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩)).trans h1, ?_⟩
    have key : ∀ l : List Nat, (∀ j ∈ l, j < es.length) → Chain 32 s (T.eb i) l → Chain 32 t (T.eb i) l := by
      intro l; induction l with
      | nil => exact fun _ _ => trivial
      | cons j l ih => exact fun hl ⟨a, b⟩ => ⟨(hf _ j (hl j List.mem_cons_self)).trans a, ih (fun k hk => hl k (List.mem_cons_of_mem _ hk)) b⟩
    refine key _ (fun j hj => ?_) h2
    have := List.mem_range.mp (List.mem_of_mem_filter hj)
    exact lt_of_lt_of_le this h.le

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrBatchTool

section E1SrBatchY

/-! # Tree search, second phase: `m2_y`, the partners of one left entry

`UV s0 s es out`: state during `m2_x` and `m2_y`. `s0` is the state at `m2_go`; since then only the ranges `UR` changed, so the children, `MS_HL` and `MS_HN` are as in `s0`. -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {M : MemPred} {image : Image} {b : Word} {patch : BitVec 32} {T : Tab} {c : Ctx}

/-- Register contract shared by the tree-3 calls into the lazy walker. -/
def batchHashRegs : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17]

def JoinHashAt (image : Image) (b : Word) (T : Tab) (cost : Nat) : Prop :=
  TabOK T → ∀ (s : MachineState), s.pc = ad b 381 → Env T s →
    ∀ {i : Nat}, T.Nd i → i.log2 < 2 + T.extra → AtN T s i →
    ∀ {q : Node → Node → Query}, IsAsk q (T.hdJ i) T.x2 → ∀ {x y : Node} {pa pb : Nat},
    s.getReg .x10 = BitVec.ofNat 64 pa → s.getReg .x11 = BitVec.ofNat 64 pb →
    (pa % 8 = 0 ∧ 0x1060 ≤ pa ∧ pa + 16 ≤ T.F) →
    (pb % 8 = 0 ∧ 0x1060 ≤ pb ∧ pb + 16 ≤ T.F) → Val s pa x → Val s pb y →
    Amt image s (hQuery (q x y)) cost fun t a _ m => m = 1 ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = nodeLo0 (merkleNodeOf a) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf a) ∧ t.getReg .x12 = 0#64 ∧ RegsPreserved batchHashRegs s t ∧ MemEqOutside [(0x1000, 0x1060), (T.F + 120, T.F + 128)] s t

/-- Keygen enters the join directly. The signer may spend three more
cycles on the detour that distinguishes HT from F. -/
def BatchJoinHash (image : Image) (b : Word) : Prop := ∀ {T}, JoinHashAt image b T 50

theorem BatchJoinHash.bound (h : BatchJoinHash image b) : JoinHashAt image b T 53 := by
  intro ht s pc e i hi hd ha q hq x y pa pb h10 h11 hl hr vx vy
  exact (h ht s pc e hi hd ha hq h10 h11 hl hr vx vy).mono (by decide) fun _ _ _ _ _ a => a

def JoinHashAtI {M : MemPred} (I : SimImpl M) (image : Image) (b : Word) (T : Tab) (cost : Nat) : Prop :=
  TabOK T → TabM M T → ∀ (s : MachineState), s.pc = ad b 381 → Env T s →
    ∀ {i : Nat}, T.Nd i → i.log2 < 2 + T.extra → AtN T s i →
    ∀ {q : Node → Node → Query}, IsAsk q (T.hdJ i) T.x2 → ∀ {x y : Node} {pa pb : Nat},
    s.getReg .x10 = BitVec.ofNat 64 pa → s.getReg .x11 = BitVec.ofNat 64 pb →
    (pa % 8 = 0 ∧ 0x1060 ≤ pa ∧ pa + 16 ≤ T.F) →
    (pb % 8 = 0 ∧ 0x1060 ≤ pb ∧ pb + 16 ≤ T.F) →
    (OkM M (BitVec.ofNat 64 pa) ∧ OkM M (BitVec.ofNat 64 (pa + 8))) →
    (OkM M (BitVec.ofNat 64 pb) ∧ OkM M (BitVec.ofNat 64 (pb + 8))) →
    Val s pa x → Val s pb y →
    AmtI I image s (hQuery (q x y)) cost fun t a _ m => m = 1 ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = nodeLo0 (merkleNodeOf a) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf a) ∧ t.getReg .x12 = 0#64 ∧ RegsPreserved batchHashRegs s t ∧ MemEqOutside [(0x1000, 0x1060), (T.F + 120, T.F + 128)] s t

def BatchJoinHashI {M : MemPred} (I : SimImpl M) (image : Image) (b : Word) : Prop := ∀ {T : Tab}, JoinHashAtI I image b T 50

theorem BatchJoinHashI.bound {I : SimImpl M} (h : BatchJoinHashI I image b) : JoinHashAtI I image b T 53 := by
  intro ht hM s pc e i hi hd ha q hq x y pa pb h10 h11 hl hr hMl hMr vx vy
  exact (h ht hM s pc e hi hd ha hq h10 h11 hl hr hMl hMr vx vy).mono (by decide) fun _ _ _ _ _ a => a

theorem JoinHashAt.toI {cost : Nat} (h : JoinHashAt image b T cost) : JoinHashAtI SimImpl.plain image b T cost :=
  fun ht _ s pc e _ hi hd ha _ hq _ _ _ _ h10 h11 hl hr _ _ vx vy => h ht s pc e hi hd ha hq h10 h11 hl hr vx vy

theorem BatchJoinHash.toI (h : BatchJoinHash image b) : BatchJoinHashI SimImpl.plain image b :=
  fun {_} => JoinHashAt.toI h

/-! ### A budget without the cycles in the result -/

section
variable {α β : Type} {s t : MachineState}

def AmtP (image : Image) (s : MachineState) {α : Type} (i : OracleComp HashSpec α) (K : Nat) (P : MachineState → α → Nat → Prop) : Prop := Amt image s i K fun t a _ m => P t a m

theorem AmtP.mono {i : OracleComp HashSpec α} {K K' : Nat} {P P' : MachineState → α → Nat → Prop} (h : AmtP image s i K P) (hK : K ≤ K') (hP : ∀ t a m, P t a m → P' t a m) : AmtP image s i K' P' :=
  Amt.mono h hK fun t a _ m _ => hP t a m
theorem AmtP.pure {a : α} {K : Nat} {P : MachineState → α → Nat → Prop} (h : P s a 0) : AmtP image s (pure a) K P := Amt.pure h
theorem AmtP.run {i : OracleComp HashSpec α} {K1 K : Nat} {P : MachineState → α → Nat → Prop} (h : Run image s t K1) (h' : AmtP image t i K P) : AmtP image s i (K1 + K) P := by
  obtain ⟨n, k, h1, h2, h3⟩ := h
  exact Amt.steps h3 (h1.trans h2) h2 h'
theorem AmtP.bind {i : OracleComp HashSpec α} {j : α → OracleComp HashSpec β} {K1 K2 : Nat} {P : MachineState → α → Nat → Prop} {Q : MachineState → β → Nat → Prop} (h : AmtP image s i K1 P)
    (h' : ∀ t a m, P t a m → AmtP image t (j a) K2 fun u y m' => Q u y (m + m')) : AmtP image s (i >>= j) (K1 + K2) Q :=
  Amt.bind (M := K1 + K2) h (by omega) fun t a k m hk hp => Amt.mono (h' t a m hp) (by omega) fun _ _ _ _ _ h => h

def AmtPI {M : MemPred} (I : SimImpl M) (image : Image) (s : MachineState) {α : Type} (i : OracleComp HashSpec α) (K : Nat) (P : MachineState → α → Nat → Prop) : Prop := AmtI I image s i K fun t a _ m => P t a m

theorem AmtPI.mono {I : SimImpl M} {i : OracleComp HashSpec α} {K K' : Nat} {P P' : MachineState → α → Nat → Prop} (h : AmtPI I image s i K P) (hK : K ≤ K') (hP : ∀ t a m, P t a m → P' t a m) : AmtPI I image s i K' P' :=
  AmtI.mono h hK fun t a _ m _ => hP t a m
theorem AmtPI.pure {I : SimImpl M} {a : α} {K : Nat} {P : MachineState → α → Nat → Prop} (h : P s a 0) : AmtPI I image s (pure a) K P := AmtI.pure h
theorem AmtPI.run {I : SimImpl M} {i : OracleComp HashSpec α} {K1 K : Nat} {P : MachineState → α → Nat → Prop} (h : RunM M image s t K1) (h' : AmtPI I image t i K P) : AmtPI I image s i (K1 + K) P := by
  obtain ⟨n, k, h1, h2, h3⟩ := h
  exact AmtI.steps h3 (h1.trans h2) h2 h'
theorem AmtPI.bind {I : SimImpl M} {i : OracleComp HashSpec α} {j : α → OracleComp HashSpec β} {K1 K2 : Nat} {P : MachineState → α → Nat → Prop} {Q : MachineState → β → Nat → Prop} (h : AmtPI I image s i K1 P)
    (h' : ∀ t a m, P t a m → AmtPI I image t (j a) K2 fun u y m' => Q u y (m + m')) : AmtPI I image s (i >>= j) (K1 + K2) Q :=
  AmtI.bind (M' := K1 + K2) h (by omega) fun t a k m hk hp => AmtI.mono (h' t a m hp) (by omega) fun _ _ _ _ _ h => h

theorem Run.of {n k K : Nat} (h : Steps image s n k t) (h1 : n ≤ k) (h2 : k ≤ K) : Run image s t K := ⟨n, k, h1, h2, h⟩
theorem Run.seq {u : MachineState} {K K' : Nat} (h : Run image s t K) (h' : Run image t u K') : Run image s u (K + K') := by
  obtain ⟨n, k, h1, h2, h3⟩ := h
  obtain ⟨n', k', h1', h2', h3'⟩ := h'
  exact ⟨n + n', k + k', by omega, by omega, h3.trans h3'⟩
theorem Run.up {K K' : Nat} (h : Run image s t K) (hK : K ≤ K') : Run image s t K' := by
  obtain ⟨n, k, h1, h2, h3⟩ := h
  exact ⟨n, k, h1, h2.trans hK, h3⟩
theorem Stp.r {n p : Nat} {cl : List Reg} (h : Stp image b n p cl s t) : Run image s t n := Run.of h.run le_rfl le_rfl

theorem RunM.of {n k K : Nat} (h : MSteps M image s n k t) (h1 : n ≤ k) (h2 : k ≤ K) : RunM M image s t K := ⟨n, k, h1, h2, h⟩
theorem RunM.seq {u : MachineState} {K K' : Nat} (h : RunM M image s t K) (h' : RunM M image t u K') : RunM M image s u (K + K') := by
  obtain ⟨n, k, h1, h2, h3⟩ := h
  obtain ⟨n', k', h1', h2', h3'⟩ := h'
  exact ⟨n + n', k + k', by omega, by omega, h3.trans h3'⟩
theorem RunM.up {K K' : Nat} (h : RunM M image s t K) (hK : K ≤ K') : RunM M image s t K' := by
  obtain ⟨n, k, h1, h2, h3⟩ := h
  exact ⟨n, k, h1, h2.trans hK, h3⟩
theorem StpM.r {n p : Nat} {cl : List Reg} (h : StpM M image b n p cl s t) : RunM M image s t n := RunM.of h.run le_rfl le_rfl
end

/-! ### The state -/

/-- Ranges that `m2_x` and `m2_y` write at node `i`. -/
abbrev UR (T : Tab) (i : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (T.F + 112, T.F + 144), (Tab.sa i, Tab.sa i + 8), (aMK, aMK + 8 * 6144), (aES, aES + 8 * 11264), (T.eb i, T.eb i + 24 * T.room i)]

/-- Smaller ranges. -/
theorem outSub {rs rs' : List (Nat × Nat)} {s t : MachineState} (h : MemEqOutside rs s t) (hr : ∀ r ∈ rs, ∃ r' ∈ rs', r'.1 ≤ r.1 ∧ r.2 ≤ r'.2) : MemEqOutside rs' s t := fun a ha =>
  h a fun r hm => by obtain ⟨r', h1, h2, h3⟩ := hr r hm; have := ha r' h1; omega

/-- Registers that stay during `m2_y`, but for s9 and s10. -/
abbrev KR : List Reg := [.x2, .x3, .x4, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24]

structure UV (T : Tab) (i rd : Nat) (s0 s : MachineState) (es : List PEnt) (out : List Nat) : Prop where
  chg : MemEqOutside (UR T i) s0 s
  env : Env T s
  at_ : AtS T s i es.length
  node : NodeL T s i rd es
  s10 : s.getReg .x26 = BitVec.ofNat 64 out.length
  arr : Arr s aES out
  reg : ∀ r ∈ [Reg.x3, .x4], s.getReg r = s0.getReg r

theorem Env.ur (hT : TabOK T) {i : Nat} (hi : T.Nd i) {s t : MachineState} (h : Env T s) (hr : ∀ r ∈ KR, t.getReg r = s.getReg r) (hm : MemEqOutside (UR T i) s t) : Env T t := by
  have e := hT.eb i hi
  have t0 := hT.tip0.2
  have i2 := hi.2
  have q1 : aMK = 0x124000 := rfl
  have q2 : aES = 0x130000 := rfl
  refine Env.frameB hT h (fun r hr' => hr r (by revert r; decide)) fun a ha h1 h2 => outB hm ha ?_
  unfold Scr at h1
  simp only [List.forall_mem_cons, Tab.sa]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩

/-- Scratch memory and `MS_MARK`. -/
abbrev SR (T : Tab) : List (Nat × Nat) := [(0x1000, 0x1060), (T.F + 112, T.F + 144), (aMK, aMK + 8 * 6144)]

/-- A step that writes only scratch memory and `MS_MARK`. -/
theorem UV.scr (hT : TabOK T) {i rd : Nat} (hi : T.Nd i) {s0 s t : MachineState} {es : List PEnt} {out : List Nat} (h : UV T i rd s0 s es out) (ho : out.length ≤ 11264)
    (hr : ∀ r ∈ Reg.x25 :: .x26 :: KR, t.getReg r = s.getReg r) (hm : MemEqOutside (SR T) s t) : UV T i rd s0 t es out := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have e := hT.eb i hi
  have F0 := hT.F
  have q1 : aMK = 0x124000 := rfl
  have q2 : aES = 0x130000 := rfl
  have hu : MemEqOutside (UR T i) s t := outSub hm fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨(0x1000, 0x1060), by simp, le_rfl, le_rfl⟩
    · exact ⟨(T.F + 112, T.F + 144), by simp, le_rfl, le_rfl⟩
    · exact ⟨(aMK, aMK + 8 * 6144), by simp, le_rfl, le_rfl⟩
  have far : ∀ a < srTabHi, (0x110000 ≤ a ∧ a < 0x124000 ∨ 0x130000 ≤ a) → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha h1 =>
    outB hm (by omega) (by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)
  refine ⟨h.chg.trans hu, h.env.ur hT hi (fun r h => hr r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))) hu, ⟨⟨(hr _ (by decide)).trans h.at_.1.1, (hr _ (by decide)).trans h.at_.1.2⟩, (hr _ (by decide)).trans h.at_.2.1,
    (hr _ (by decide)).trans h.at_.2.2⟩, h.node.frameB hi fun a ha => ?_, (hr _ (by decide)).trans h.s10, fun j hj => (far _ (by omega) (by omega)).trans (h.arr j hj),
    fun r h' => (hr r (by revert r; decide)).trans (h.reg r h')⟩
  have := Own.rangeB hT hi.2 ha
  have t0 := hT.tip0.2
  have i2 := hi.2
  refine far a this.2 ?_
  rcases ha with ha | ⟨_, ha | ha | ha⟩
  · unfold Tab.sa at ha; omega
  · omega
  · have := hT.lb i hi; omega
  · have := hT.ub i hi; omega

/-- The memory of another node is as in `s0`. -/
theorem UV.kid (hT : TabOK T) (small : T.tip0 ≤ 512) {i rd j : Nat} (hi : T.Nd i) (hj : T.Nd j) (hij : i ≠ j) {s0 s : MachineState} {es : List PEnt} {out : List Nat} (h : UV T i rd s0 s es out) {a : Nat} (ha : Own T j a) :
    s.getMem (BitVec.ofNat 64 a) = s0.getMem (BitVec.ofNat 64 a) := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have F0 := hT.F
  have t0 := hT.tip0.2
  have r := Own.rangeB hT hj.2 ha
  have no : ¬ Own T i a := fun h' => hij (hT.sep i j a (by have := hi.1; omega) hi.2 (by have := hj.1; omega) hj.2 h' ha)
  have n1 : ¬ (Tab.sa i ≤ a ∧ a < Tab.sa i + 32) := fun h => no (Or.inl h)
  have n2 : ¬ (T.eb i ≤ a ∧ a < T.eb i + 24 * T.room i) := fun h => no (Or.inr ⟨hi, Or.inl h⟩)
  have q1 : aMK = 0x124000 := rfl
  have q2 : aES = 0x130000 := rfl
  have w : a < 0x118000 ∨ 0x190000 ≤ a := by
    have j2 := hj.2
    rcases ha with ha | ⟨_, ha | ha | ha⟩
    · unfold Tab.sa at ha; omega
    · have := hT.eb j hj; omega
    · have := hT.lb j hj; omega
    · have := hT.ub j hj; omega
  exact outB h.chg (by omega) (by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)

/-- What does not change during `m2_x` and `m2_y`: `F` the complete list, `X`, `Y` the lists of the children. -/
structure KS (T : Tab) (i : Nat) (s0 : MachineState) (F X Y : List PEnt) : Prop where
  nd : T.Nd i
  jn : i < T.tip0
  x : EntsAt s0 (T.eb (2 * i)) X
  y : EntsAt s0 (T.eb (2 * i + 1)) Y
  rx : X.length ≤ T.room (2 * i)
  ry : Y.length ≤ T.room (2 * i + 1)
  x4 : X.length ≤ 6144
  y4 : Y.length ≤ 6144
  cap : F.length ≤ T.cap i
  cp : T.cap i ≤ 11264
  nodup : (F.map ixs).Nodup
  li : ∀ e ∈ F, e.li < X.length
  ri : ∀ e ∈ F, e.ri < Y.length

theorem KS.ndx {i : Nat} {s0 : MachineState} {F X Y : List PEnt} (h : KS T i s0 F X Y) : T.Nd (2 * i) := ⟨by have := h.nd.1; omega, by have := h.jn; omega⟩
theorem KS.ndy {i : Nat} {s0 : MachineState} {F X Y : List PEnt} (h : KS T i s0 F X Y) : T.Nd (2 * i + 1) := ⟨by have := h.nd.1; omega, by have := h.jn; omega⟩

/-- A value of a child. -/
theorem valKid {s0 s : MachineState} {eb j : Nat} {X : List PEnt} (h : EntsAt s0 eb X) (hj : j < X.length)
    (hm : ∀ z < 24, s.getMem (BitVec.ofNat 64 (eb + 24 * j + z)) = s0.getMem (BitVec.ofNat 64 (eb + 24 * j + z))) : Val s (eb + 24 * j) (X.getD j default).v := by
  obtain ⟨⟨z1, z2, z3⟩, _⟩ := h j hj
  exact ⟨(hm 0 (by omega)).trans z1, (hm 8 (by omega)).trans z2, z3⟩

theorem us_word {s : MachineState} {eb j : Nat} : s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) >>> 48 = BitVec.ofNat 64 (fld 48 s eb j) := by
  apply BitVec.eq_of_toNat_eq
  have := (s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16))).isLt
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, fld, lw]; omega

theorem wz {x : Nat} (hx : x < 2 ^ 64) : BitVec.ofNat 64 x = 0#64 ↔ x = 0 := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; rwa [bv_ofNat_toNat_of_lt hx] at this
  · rintro rfl; rfl
theorem weq {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : BitVec.ofNat 64 x = BitVec.ofNat 64 y ↔ x = y := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; rwa [bv_ofNat_toNat_of_lt hx, bv_ofNat_toNat_of_lt hy] at this
  · rintro rfl; rfl

/-! ### One entry of `MS_ES` -/

/-- `m2_known` (255): the index `j` goes to `MS_ES`. -/
theorem putES {dead : Prop} (hc : BatchAt image b patch dead) (hT : TabOK T) (hM : TabM M T) {i rd j : Nat} (hi : T.Nd i) {s0 s : MachineState} {es : List PEnt} {out : List Nat} (h : UV T i rd s0 s es out) (ho : out.length < 11264)
    (hpc : s.pc = ad b 255) (h6 : s.getReg .x6 = BitVec.ofNat 64 j) :
    ∃ t, RunM M image s t 6 ∧ t.pc = ad b 232 ∧ UV T i rd s0 t es (out ++ [j]) ∧ t.getReg .x27 = s.getReg .x27 ∧ t.getMem (BitVec.ofNat 64 (T.F + 112)) = s.getMem (BitVec.ofNat 64 (T.F + 112)) ∧
      ∀ f, Wds s aMK 6144 f → Wds t aMK 6144 f := by
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  have q1 : aMK = 0x124000 := rfl
  have q2 : aES = 0x130000 := rfl
  have e := hT.eb i hi
  have F0 := hT.F
  have ea : s.getReg .x26 <<< 3 + 1245184#64 = BitVec.ofNat 64 (aES + 8 * out.length) := by
    rw [h.s10, bv_shl_ofNat_eq _ 3 (by omega) (by omega), show (1245184#64 : Word) = BitVec.ofNat 64 1245184 from rfl, ad8]; congr 1; omega
  obtain ⟨t, r, -, -, t26, m⟩ := u255 (M := M) hc.search s hpc (by rw [ea]; exact hM.okLo (by omega) (by omega))
  rw [ea, h6] at m
  have o1 : MemEqOutside [(aES + 8 * out.length, aES + 8 * out.length + 8)] s t := out1 m (by omega) le_rfl le_rfl
  have far : ∀ a < MEMORY_BYTES, (a < aES ∨ aES + 8 * 11264 ≤ a) → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha h1 =>
    outB o1 ha (by simp only [List.forall_mem_cons]; exact ⟨by omega, fun _ h => absurd h List.not_mem_nil⟩)
  have hu : MemEqOutside (UR T i) s t := outSub o1 fun r hr => by
    rw [List.mem_singleton.mp hr]; exact ⟨(aES, aES + 8 * 11264), by simp, by dsimp only; omega, by dsimp only; omega⟩
  refine ⟨t, r.r, r.pc, ⟨h.chg.trans hu, h.env.ur hT hi (fun r' hr => r.regs r' (by revert r'; decide)) hu,
    ⟨⟨(r.keep _).trans h.at_.1.1, (r.keep _).trans h.at_.1.2⟩, (r.keep _).trans h.at_.2.1, (r.keep _).trans h.at_.2.2⟩, h.node.frameB hi fun a ha => ?_, ?_, ?_, fun r' h' => (r.regs r' (by revert r'; decide)).trans (h.reg r' h')⟩, r.keep _, far _ (by omega) (by omega),
    fun f hf k hk => (far _ (by omega) (by omega)).trans (hf k hk)⟩
  · have := Own.rangeB hT hi.2 ha
    have t0 := hT.tip0.2
    have i2 := hi.2
    refine far a (by omega) ?_
    rcases ha with ha | ⟨_, ha | ha | ha⟩
    · unfold Tab.sa at ha; omega
    · omega
    · have := hT.lb i hi; omega
    · have := hT.ub i hi; omega
  · rw [t26, h.s10, List.length_append]; exact ad8 _ 1
  · refine arr_append.2 ⟨fun k hk => ?_, arr_cons.2 ⟨?_, Arr.nil _ _⟩⟩
    · rw [m, if_neg (ne' (by omega) (by omega) (by omega))]; exact h.arr k hk
    · rw [m, if_pos rfl]

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrBatchY

section E1SrBatchYl

/-! # Tree search, second phase: the loop `m2_y` is `useP` over the partners of one left entry -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {M : MemPred} {image : Image} {b : Word} {patch : BitVec 32} {T : Tab} {c : Ctx}

section
variable {i rd : Nat} {s0 s t : MachineState} {es : List PEnt} {out : List Nat}

/-- A step without a write. -/
theorem UV.nop (hT : TabOK T) (hi : T.Nd i) (h : UV T i rd s0 s es out) (ho : out.length ≤ 11264) (hr : ∀ r ∈ Reg.x25 :: .x26 :: KR, t.getReg r = s.getReg r) (hm : ∀ a, t.getMem a = s.getMem a) :
    UV T i rd s0 t es out := h.scr hT hi ho hr fun a _ => hm a

/-- A step that writes one word of the frame. -/
theorem frOut (hT : TabOK T) {z : Nat} {w : Word} (h1 : 112 ≤ z) (h2 : z + 8 ≤ 144) (hm : ∀ a, t.getMem a = if a = BitVec.ofNat 64 (T.F + z) then w else s.getMem a) :
    MemEqOutside [(T.F + 112, T.F + 144)] s t := out1 hm (by have := hT.F; omega) (by omega) (by omega)
theorem frSR (h : MemEqOutside [(T.F + 112, T.F + 144)] s t) : MemEqOutside (SR T) s t := outSub h fun r hr => by
  rw [List.mem_singleton.mp hr]; exact ⟨(T.F + 112, T.F + 144), by simp, le_rfl, le_rfl⟩

/-- After `ms_append`. -/
theorem UV.app (hT : TabOK T) (hi : T.Nd i) (h : UV T i rd s0 s es out) (ho : out.length ≤ 11264) {e : PEnt} (hl : es.length < T.room i) (h1 : AtS T t i (es.length + 1)) (h2 : NodeL T t i rd (es ++ [e]))
    (hr : ∀ r ∈ Reg.x26 :: KR, t.getReg r = s.getReg r) (hm : MemEqOutside [(T.eb i + 24 * es.length, T.eb i + 24 * es.length + 24), (Tab.sa i, Tab.sa i + 8)] s t) :
    UV T i rd s0 t (es ++ [e]) out := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have q2 : aES = 0x130000 := rfl
  have e0 := hT.eb i hi
  have t0 := hT.tip0.2
  have i2 := hi.2
  have hu : MemEqOutside (UR T i) s t := outSub hm fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨(T.eb i, T.eb i + 24 * T.room i), by simp, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨(Tab.sa i, Tab.sa i + 8), by simp, le_rfl, le_rfl⟩
  refine ⟨h.chg.trans hu, h.env.ur hT hi (fun r h => hr r (List.mem_cons_of_mem _ h)) hu, by rw [List.length_append]; exact h1, h2, (hr _ (by decide)).trans h.s10, fun j hj => ?_, fun r h' => (hr r (by revert r; decide)).trans (h.reg r h')⟩
  exact (outB hm (by omega) (by simp only [List.forall_mem_cons, Tab.sa]; exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)).trans (h.arr j hj)
end

/-- **`m2_y`.** The partners `ys` of the left entry `x0`, as far as the limit allows. -/
theorem yS {I : SimImpl M} {dead : Prop} (joinHash : JoinHashAtI I image b T 53) (plain : Signer.Plain c) (small : T.tip0 ≤ 512) (hc : BatchAt image b patch dead) (hT : TabOK T) (hM : TabM M T) (hdead : T.tip0 ≠ 412 → dead) {i rd k x x0 : Nat} {s0 : MachineState} {F : List PEnt} {l r : PSt} (G : KS T i s0 F l.es r.es) (hq : IsAsk (c.ask k x 0) (T.hdJ i) T.x2)
    (hx : x0 < l.es.length) : ∀ (ys : List Nat) {s : MachineState} {es : List PEnt} {out : List Nat} {done : List (Nat × Nat)}, (∀ y ∈ ys, y < r.es.length) → s.pc = ad b 232 →
    UV T i rd s0 s es out → s.getReg .x27 = BitVec.ofNat 64 (x0 + 1) → s.getMem (BitVec.ofNat 64 (T.F + 112)) = BitVec.ofNat 64 (hd1 ys) → Chain 48 s0 (T.eb (2 * i + 1)) ys →
    Wds s aMK 6144 (mark F x0) → out.length ≤ T.cap i → UseI F done es out → (done ++ ys.map fun y => (x0, y)).Nodup →
    AmtPI I image s (useP c k x l r F ((ys.map fun y => (x0, y)).take (T.cap i - out.length)) es out) (cEnt * min ys.length (T.cap i - out.length) + 17) fun t y m =>
      t.pc = ad b 261 ∧ UV T i rd s0 t y.1 y.2 ∧ t.getReg .x27 = BitVec.ofNat 64 (x0 + 1) ∧ Wds t aMK 6144 (mark F x0) ∧
      UseI F (done ++ (ys.map fun y => (x0, y)).take (T.cap i - out.length)) y.1 y.2 ∧ y.1.length = es.length + m := by
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  have q1 : aMK = 0x124000 := rfl
  obtain ⟨F8, F0, F1⟩ := hT.F
  have hi := G.nd
  have e0 := hT.eb i hi
  have ex := hT.eb _ G.ndx
  have ey := hT.eb _ G.ndy
  have cp := G.cp
  have x4 := G.x4
  have y4 := G.y4
  have rx := G.rx
  have ry := G.ry
  have i2 := hi.1
  have mkL : ∀ y, mark F x0 y < 2 ^ 16 := fun y => by
    have := G.cap
    unfold mark; split
    · rename_i j hj; have := (List.findIdx?_eq_some_iff_getElem.1 hj).1; omega
    · omega
  have ffr : ∀ {s : MachineState}, Env T s → ∀ z, s.getReg .x2 + BitVec.ofNat 64 z = BitVec.ofNat 64 (T.F + z) := fun h z => by rw [h.sp, ad8]
  have mkF : ∀ {u v : MachineState} {f : Nat → Nat}, MemEqOutside [(T.F + 112, T.F + 144)] u v → Wds u aMK 6144 f → Wds v aMK 6144 f := fun h hf => hf.out h (by omega) (by omega)
  intro ys
  induction ys with
  | nil =>
    intro s es out done _ hpc hU r27 h112 _ hW hn hI _
    have a112 := ffr hU.env 112
    obtain ⟨s1, r1, -, m1⟩ := u232 (M := M) hc.search s hpc (by rw [a112]; exact hM.okF hT (o := 112) (by omega) (by decide))
    rw [a112, h112, if_pos (show BitVec.ofNat 64 (hd1 []) = 0#64 from rfl)] at r1
    rw [List.map_nil, List.take_nil, useP, List.append_nil]
    have ho : out.length ≤ 11264 := by omega
    exact (AmtPI.run r1.r (AmtPI.pure (I := I) (K := 0) ⟨r1.pc, hU.nop hT hi ho (fun r hr => r1.regs r (by revert r; decide)) m1, (r1.keep _).trans r27,
      fun k hk => (m1 _).trans (hW k hk), hI, rfl⟩)).mono (by omega) fun _ _ _ h => h
  | cons y ys ih =>
    intro s es out done hys hpc hU r27 h112 hC hW hn hI hnd
    have hy : y < r.es.length := hys y List.mem_cons_self
    have ho : out.length ≤ 11264 := by omega
    have a112 := ffr hU.env 112
    obtain ⟨s1, r1, g7, m1⟩ := u232 (M := M) hc.search s hpc (by rw [a112]; exact hM.okF hT (o := 112) (by omega) (by decide))
    rw [a112, h112, if_neg (fun e => by have := (wz (by simp only [hd1]; omega)).1 e; simp only [hd1] at this; omega)] at r1
    rw [a112, h112] at g7
    have U1 := hU.nop hT hi ho (fun r hr => r1.regs r (by revert r; decide)) m1
    obtain ⟨s2, r2, m2⟩ := u234 hc hT hM hdead hi s1 r1.pc U1.env U1.at_.1
    rw [U1.s10] at r2
    have U2 := U1.nop hT hi ho (fun r hr => r2.regs r (by revert r; decide)) m2
    by_cases full : out.length = T.cap i
    · rw [if_pos (by rw [full])] at r2
      rw [show T.cap i - out.length = 0 by omega, List.take_zero, useP, List.append_nil]
      exact (AmtPI.run (r1.r.seq r2.run) (AmtPI.pure (I := I) (K := 0) ⟨r2.pc, U2, ((r2.keep _).trans (r1.keep _)).trans r27, fun k hk => ((m2 _).trans (m1 _)).trans (hW k hk), hI, rfl⟩)).mono (by omega)
        fun _ _ _ h => h
    rw [if_neg (fun e => full ((weq (by omega) (by omega)).1 e))] at r2
    obtain ⟨d, hd⟩ : ∃ d, T.cap i - out.length = d + 1 := ⟨T.cap i - out.length - 1, by omega⟩
    have hd' : T.cap i - (out.length + 1) = d := by omega
    -- the mark, and the pair in the frame
    have b7 : s2.getReg .x7 + 18446744073709551615#64 = BitVec.ofNat 64 y := by rw [r2.keep .x7, g7]; exact sub8 _ (by decide)
    have b27 : s2.getReg .x27 + 18446744073709551615#64 = BitVec.ofNat 64 x0 := by rw [r2.keep .x27, r1.keep .x27, r27]; exact sub8 _ (by decide)
    have bm' : BitVec.ofNat 64 y <<< 3 + 1196032#64 = BitVec.ofNat 64 (aMK + 8 * y) := by
      rw [bv_shl_ofNat_eq _ 3 (by omega) (by omega), show (1196032#64 : Word) = BitVec.ofNat 64 1196032 from rfl, ad8]; congr 1; omega
    have a128 := ffr U2.env 128
    obtain ⟨s3, r3, g5, -, g10, g11, m3⟩ := u236 (M := M) hc.search s2 r2.pc (by rw [b7, bm', a128]; exact ne' (by omega) (by omega) (by omega)) (by rw [b7, bm']; exact hM.okLo (by omega) (by omega))
      (by rw [a128]; exact hM.okF hT (o := 128) (by omega) (by decide))
    rw [b7, bm', m2, m1, hW y (by omega)] at g5
    rw [b27] at g10
    rw [b7] at g11
    rw [b7, b27, a128, bv_or_shift_eq_add (by omega) (by omega) (by omega)] at m3
    have o3 := frOut hT (by omega) (by omega) m3
    have U3 := U2.scr hT hi ho (fun r hr => r3.regs r (by revert r; decide)) (frSR o3)
    -- ms_kids
    obtain ⟨s4, r4, p4, ra4, k4, m4⟩ := callB (M := M) hc 245 366 _ _ rfl rfl (by decide) s3 r3.pc
    have U4 := U3.nop hT hi ho (fun r hr => k4 r (by revert r; decide)) m4
    obtain ⟨s5, r5, f10, f11, p5, k5, m5⟩ := shared_kids_specM hc.toSrCold hT hM s4 i x0 y p4 U4.env (by omega) G.jn U4.at_.1 ((k4 _ (by decide)).trans g10) ((k4 _ (by decide)).trans g11)
    rw [ra4, adEven1 hc.search] at p5
    have U5 := U4.nop hT hi ho (fun r hr => k5 r (by revert r; decide)) m5
    -- the next partner
    have a112' := ffr U5.env 112
    have a16 : s5.getReg .x11 + 16#64 = BitVec.ofNat 64 (T.eb (2 * i + 1) + 24 * y + 16) := by rw [f11]; exact ad8 _ 16
    obtain ⟨s6, r6, g6, m6⟩ := u246 (M := M) hc.search s5 p5 (by rw [a112']; exact hM.okF hT (o := 112) (by omega) (by decide)) (by rw [a16]; exact hM.okLo (by omega) (by omega))
    have own : ∀ z < 24, Own T (2 * i + 1) (T.eb (2 * i + 1) + 24 * y + z) := fun z hz => Or.inr ⟨G.ndy, Or.inl ⟨by omega, by omega⟩⟩
    rw [a16, a112', U5.kid hT small hi G.ndy (by omega) (own 16 (by omega)), us_word, hC.1] at m6
    have x5 : s5.getReg .x5 = BitVec.ofNat 64 (mark F x0 y) := by rw [k5 _ (by decide), k4 _ (by decide), g5]
    rw [x5] at r6 g6
    have o6 := frOut hT (by omega) (by omega) m6
    have U6 := U5.scr hT hi ho (fun r hr => r6.regs r (by revert r; decide)) (frSR o6)
    have W6 : Wds s6 aMK 6144 (mark F x0) := mkF o6 fun k hk => by rw [m5, m4]; exact mkF o3 (fun k hk => by rw [m2, m1]; exact hW k hk) k hk
    have v27 : s6.getReg .x27 = BitVec.ofNat 64 (x0 + 1) := by rw [r6.keep _, k5 _ (by decide), k4 _ (by decide), r3.keep _, r2.keep _, r1.keep _, r27]
    have v112 : s6.getMem (BitVec.ofNat 64 (T.F + 112)) = BitVec.ofNat 64 (hd1 ys) := by rw [m6, if_pos rfl]
    have v128 : s6.getMem (BitVec.ofNat 64 (T.F + 128)) = BitVec.ofNat 64 (x0 + y * 2 ^ 16) := by rw [m6, if_neg (ne' (by omega) (by omega) (by omega)), m5, m4, m3, if_pos rfl]
    have R6 : RunM M image s s6 50 := ((((((r1.r.seq r2.run).seq r3.r).seq (RunM.of r4 le_rfl le_rfl)).seq r5).seq r6.r)).up (by omega)
    have nd' : ((done ++ [(x0, y)]) ++ ys.map fun y => (x0, y)).Nodup := by rw [List.append_assoc]; exact hnd
    have mn : min (y :: ys).length (T.cap i - out.length) = min ys.length d + 1 := by rw [List.length_cons, hd]; omega
    rw [mn, hd, List.map_cons, List.take_succ_cons, useP_cons]
    by_cases hm : mark F x0 y = 0
    · -- a new entry
      rw [hm, if_pos rfl] at r6
      rw [if_pos hm]
      have sz := hI.size
      have ln := hI.len
      have fc := G.cap
      have rm : es.length < T.room i := by unfold Tab.room; rw [if_pos G.jn]; omega
      have rm' := (hT.cap i hi).2.2
      obtain ⟨s7, r7, p7, ra7, k7, m7⟩ := callB (M := M) hc 251 381 _ _ rfl rfl (by decide) s6 r6.pc
      have U7 := U6.nop hT hi ho (fun r hr => k7 r (by revert r; decide)) m7
      have vx := valKid G.x hx (s := s7) fun z hz => U7.kid hT small hi G.ndx (by omega) (Or.inr ⟨G.ndx, Or.inl ⟨by omega, by omega⟩⟩)
      have vy := valKid G.y hy (s := s7) fun z hz => U7.kid hT small hi G.ndy (by omega) (own z hz)
      have H := joinHash hT hM s7 p7 U7.env hi (log2_lt hT hi) U7.at_.1 hq (by rw [k7 _ (by decide), r6.keep _, f10]) (by rw [k7 _ (by decide), r6.keep _, f11]) (by omega) (by omega)
        ⟨hM.okLo (by omega) (by omega), hM.okLo (by omega) (by omega)⟩ ⟨hM.okLo (by omega) (by omega), hM.okLo (by omega) (by omega)⟩ vx vy
      refine (AmtPI.run (R6.seq (RunM.of r7 le_rfl le_rfl)) (K := 53 + (26 + (cEnt * min ys.length d + 17))) ?_).mono (by unfold cEnt; omega) fun _ _ _ h => h
      unfold askP
      rw [bind_assoc]
      refine AmtPI.bind (P := fun t a m => m = 1 ∧ t.pc = s7.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = nodeLo0 (merkleNodeOf a) ∧ t.getReg .x11 = nodeLo1 (merkleNodeOf a) ∧ RegsPreserved batchHashRegs s7 t ∧
        MemEqOutside [(0x1000, 0x1060), (T.F + 120, T.F + 128)] s7 t) (AmtI.mono H le_rfl fun _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩) ?_
      rintro s8 a m ⟨rfl, p8, h10, h11, k8, o8⟩
      rw [ra7, adEven1 hc.search] at p8
      simp only [plain k x a, pure_bind]
      have far8 : ∀ a < MEMORY_BYTES, 0x1060 ≤ a → (a < T.F + 120 ∨ T.F + 128 ≤ a) → s8.getMem (BitVec.ofNat 64 a) = s7.getMem (BitVec.ofNat 64 a) := fun a ha h1 h2 =>
        outB o8 ha (by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)
      have U8 := U7.scr hT hi ho (fun r hr => k8 r (by revert r; decide)) (outSub o8 fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ⟨(0x1000, 0x1060), by simp, le_rfl, le_rfl⟩
        · exact ⟨(T.F + 112, T.F + 144), by simp, by dsimp only; omega, by dsimp only; omega⟩)
      have a128' := ffr U8.env 128
      obtain ⟨s9, r9, g12, m9⟩ := u252 (M := M) hc.search s8 p8 (by rw [a128']; exact hM.okF hT (o := 128) (by omega) (by decide))
      rw [a128', far8 _ (by omega) (by omega) (by omega), m7, v128] at g12
      have U9 := U8.nop hT hi ho (fun r hr => r9.regs r (by revert r; decide)) m9
      obtain ⟨sA, rA, pA, raA, kA, mA⟩ := callB (M := M) hc 253 420 _ _ rfl rfl (by decide) s9 r9.pc
      have UA := U9.nop hT hi ho (fun r hr => kA r (by revert r; decide)) mA
      obtain ⟨sB, rB, atB, -, nB, pB, kB, oB⟩ := shared_append_specM hc.toSrCold hT hM sA i rd es ⟨merkleNodeOf a, x0, y, 0⟩ pA UA.env hi UA.at_ UA.node rm
        (by rw [kA _ (by decide), r9.keep _, h10]) (by rw [kA _ (by decide), r9.keep _, h11]) (merkle_hiBit_zero (inMerkle_merkleNodeOf a))
        (by rw [kA _ (by decide), g12]; congr 1; ring) (by dsimp only; omega) (by dsimp only; omega)
      rw [raA, adEven1 hc.search] at pB
      have UB := UA.app hT hi ho rm atB nB (fun r hr => kB r (by revert r; decide)) oB
      obtain ⟨sC, rC, g6C, mC⟩ := u254 (M := M) hc.search sB pB
      have UC := UB.nop hT hi ho (fun r hr => rC.regs r (by revert r; decide)) mC
      rw [atB.2.2] at g6C
      obtain ⟨sD, rD, pD, UD, d27, d112, dW⟩ := putES hc hT hM (j := es.length) hi UC (by omega) rC.pc (g6C.trans (sub8 _ (by decide)))
      have farB : ∀ a < MEMORY_BYTES, (0x118000 ≤ a ∧ a < 0x190000 ∨ T.F ≤ a) → sB.getMem (BitVec.ofNat 64 a) = sA.getMem (BitVec.ofNat 64 a) := fun a ha h1 =>
        outB oB ha (by have := hT.tip0.2; have := hi.2; simp only [List.forall_mem_cons, Tab.sa]; exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)
      have I' := hI.ask hm (fun h => (List.nodup_append'.1 hnd).2.2 h (by simp)) (e := ⟨merkleNodeOf a, x0, y, 0⟩) rfl
      have IH := ih (s := sD) (fun z hz => hys z (List.mem_cons_of_mem _ hz)) pD UD
        (by rw [d27, rC.keep _, kB _ (by decide), kA _ (by decide), r9.keep _, k8 _ (by decide), k7 _ (by decide), v27])
        (by rw [d112, mC, farB _ (by omega) (by omega), mA, m9, far8 _ (by omega) (by omega) (by omega), m7, v112]) hC.2
        (dW _ fun k hk => by rw [mC, farB _ (by omega) (by omega), mA, m9, far8 _ (by omega) (by omega) (by omega), m7]; exact W6 k hk)
        (by rw [List.length_append, List.length_singleton]; omega) I' nd'
      rw [List.length_append, List.length_singleton, hd'] at IH
      refine (AmtPI.run ((((r9.r.seq (RunM.of rA le_rfl le_rfl)).seq rB).seq rC.r).seq rD) IH).mono (by omega) ?_
      rintro t' z m ⟨w1, w2, w3, w4, w5, w6⟩
      refine ⟨w1, w2, w3, w4, by rw [List.append_assoc] at w5; exact w5, ?_⟩
      rw [w6, List.length_append, List.length_singleton]; omega
    · -- a known entry
      rw [if_neg (fun e => hm ((wz (by have := mkL y; omega)).1 e))] at r6
      rw [if_neg hm]
      have mk1 : BitVec.ofNat 64 (mark F x0 y) + 18446744073709551615#64 = BitVec.ofNat 64 (mark F x0 y - 1) := by
        conv_lhs => rw [show mark F x0 y = mark F x0 y - 1 + 1 by omega]
        exact sub8 _ (by decide)
      obtain ⟨sD, rD, pD, UD, d27, d112, dW⟩ := putES hc hT hM (j := mark F x0 y - 1) hi U6 (by omega) r6.pc (g6.trans mk1)
      have IH := ih (s := sD) (fun z hz => hys z (List.mem_cons_of_mem _ hz)) pD UD (d27.trans v27) (d112.trans v112) hC.2 (dW _ W6)
        (by rw [List.length_append, List.length_singleton]; omega) (hI.known hm) nd'
      rw [List.length_append, List.length_singleton, hd'] at IH
      refine (AmtPI.run (R6.seq rD) IH).mono (by unfold cEnt; omega) ?_
      rintro t' z m ⟨w1, w2, w3, w4, w5, w6⟩
      exact ⟨w1, w2, w3, w4, by rw [List.append_assoc] at w5; exact w5, w6⟩

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrBatchYl

section E1SrBatchX

/-! # Tree search, second phase: `m2_full` to `m2_lists` is `useP` over `pairsP`

For `JoinStmt`: **`UseStmt`**, proved at the end of this file by `use_stmt : JoinHashAt image b T 53 → BatchAt image b patch → UseStmt image b T`. -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {M : MemPred} {image : Image} {b : Word} {patch : BitVec 32} {T : Tab} {c : Ctx}

/-- Ranges that `m2_full` to `m2_lists` writes at node `i`. -/
abbrev XR (T : Tab) (i : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (T.F + 112, T.F + 144), (Tab.sa i, Tab.sa i + 16), (0x118000, 0x190000), (T.eb i, T.eb i + 24 * T.room i)]

/-- **`m2_full` (168) to `m2_lists` (271)**: `F` is the complete list of node `i`, `ul` and `ur` are the usable entries of the children. The children do not change. -/
def UseStmt (image : Image) (b : Word) (T : Tab) : Prop :=
  ∀ (c : Ctx) (i k x rd : Nat) (l r : PSt) (nl nr : Nat) (ul ur : List Nat) (F : List PEnt) (st : Nat) (q : List (Nat × Nat)) (s : MachineState),
    Signer.Plain c → T.tip0 ≤ 512 → TabOK T → Lim T → Env T s → T.Nd i → i < T.tip0 → IsAsk (c.ask k x 0) (T.hdJ i) T.x2 → s.pc = ad b 168 → AtS T s i F.length → MarkZ s →
    NodeL T s i rd F → MoreI (T.cap i) nl nr F st q → nl ≤ l.es.length → nr ≤ r.es.length → s.getMem (BitVec.ofNat 64 (Tab.sa (2 * i))) = BitVec.ofNat 64 l.es.length →
    EntsAt s (T.eb (2 * i)) l.es → EntsAt s (T.eb (2 * i + 1)) r.es → l.es.length ≤ T.room (2 * i) → r.es.length ≤ T.room (2 * i + 1) →
    UseB T s (2 * i) l.es ul → (∀ j ∈ ul, j < l.es.length) → ul.Nodup → UseB T s (2 * i + 1) r.es ur → (∀ j ∈ ur, j < r.es.length) → ur.Nodup →
    Amt image s (useP c k x l r F ((pairsP (T.bt (2 * i)) l r ul ur).take (T.cap i)) F [])
      (3 * l.es.length + 164 * ul.length + 48 * F.length + cEnt * T.cap i + 51) fun t y _ m =>
      t.pc = ad b 271 ∧ Env T t ∧ RegsPreserved allClob s t ∧ MemEqOutside (XR T i) s t ∧ AtS T t i y.1.length ∧ MarkZ t ∧ NodeL T t i rd y.1 ∧
      t.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 F.length ∧ t.getReg .x26 = BitVec.ofNat 64 y.2.length ∧ Arr t aES y.2 ∧ y.2.Nodup ∧ (∀ j ∈ y.2, j < y.1.length) ∧
      y.1.length = F.length + m ∧ y.1.length ≤ 2 * T.cap i ∧ y.2.length ≤ T.cap i

def UseStmtI {M : MemPred} (I : SimImpl M) (image : Image) (b : Word) (T : Tab) : Prop :=
  ∀ (c : Ctx) (i k x rd : Nat) (l r : PSt) (nl nr : Nat) (ul ur : List Nat) (F : List PEnt) (st : Nat) (q : List (Nat × Nat)) (s : MachineState),
    Signer.Plain c → T.tip0 ≤ 512 → TabOK T → TabM M T → Lim T → Env T s → T.Nd i → i < T.tip0 → IsAsk (c.ask k x 0) (T.hdJ i) T.x2 → s.pc = ad b 168 → AtS T s i F.length → MarkZ s →
    NodeL T s i rd F → MoreI (T.cap i) nl nr F st q → nl ≤ l.es.length → nr ≤ r.es.length → s.getMem (BitVec.ofNat 64 (Tab.sa (2 * i))) = BitVec.ofNat 64 l.es.length →
    EntsAt s (T.eb (2 * i)) l.es → EntsAt s (T.eb (2 * i + 1)) r.es → l.es.length ≤ T.room (2 * i) → r.es.length ≤ T.room (2 * i + 1) →
    UseB T s (2 * i) l.es ul → (∀ j ∈ ul, j < l.es.length) → ul.Nodup → UseB T s (2 * i + 1) r.es ur → (∀ j ∈ ur, j < r.es.length) → ur.Nodup →
    AmtI I image s (useP c k x l r F ((pairsP (T.bt (2 * i)) l r ul ur).take (T.cap i)) F [])
      (3 * l.es.length + 164 * ul.length + 48 * F.length + cEnt * T.cap i + 51) fun t y _ m =>
      t.pc = ad b 271 ∧ Env T t ∧ RegsPreserved allClob s t ∧ MemEqOutside (XR T i) s t ∧ AtS T t i y.1.length ∧ MarkZ t ∧ NodeL T t i rd y.1 ∧
      t.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 F.length ∧ t.getReg .x26 = BitVec.ofNat 64 y.2.length ∧ Arr t aES y.2 ∧ y.2.Nodup ∧ (∀ j ∈ y.2, j < y.1.length) ∧
      y.1.length = F.length + m ∧ y.1.length ≤ 2 * T.cap i ∧ y.2.length ≤ T.cap i

/-! ### Pure part -/

/-- Known pairs with a left index in `xs`. -/
def wlS (F : List PEnt) (xs : List Nat) : Nat := (xs.map fun x => (withL F x).length).sum

theorem wlS_le {F : List PEnt} {xs : List Nat} (h : xs.Nodup) : wlS F xs ≤ F.length := by
  have e : wlS F xs = (xs.flatMap (withL F)).length := by rw [List.length_flatMap]; rfl
  have nd : (xs.flatMap (withL F)).Nodup := List.nodup_flatMap.2 ⟨fun x _ => List.nodup_range.filter _, h.imp fun {x y} hne => by
    intro j h1 h2; exact hne ((mem_withL.1 h1).2.symm.trans (mem_withL.1 h2).2)⟩
  have := (nd.subperm (l₂ := List.range F.length) fun j hj => by
    obtain ⟨x, _, hj⟩ := List.mem_flatMap.1 hj; exact List.mem_range.2 (mem_withL.1 hj).1).length_le
  rw [List.length_range] at this; omega

theorem EntsAt.pre {s : MachineState} {eb : Nat} {F es : List PEnt} (h : EntsAt s eb es) (hp : F <+: es) : EntsAt s eb F := fun j hj => by
  obtain ⟨t, rfl⟩ := hp
  have := h j (by rw [List.length_append]; omega)
  rwa [List.getD_append _ _ _ _ hj] at this

/-! ### Rows and buckets of the children -/

theorem or_one (i : Nat) (hi : 2 * i + 1 < 2 ^ 64) : BitVec.ofNat 64 (2 * i) ||| 1#64 = BitVec.ofNat 64 (2 * i + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt hi]
  exact (Nat.two_pow_add_eq_or_of_lt (i := 1) (b := 1) (by omega) i).symm

/-- Word `w` of the row of the children, as the code at node `i` reads it. -/
theorem kidW (hT : TabOK T) (hM : TabM M T) {i e w : Nat} {s : MachineState} (hE : Env T s) (h1 : 1 ≤ i) (h2 : i < T.tip0) (he : e < 2) (hw : w < 8) (h9 : s.getReg .x9 = BitVec.ofNat 64 (T.row i)) :
    OkM M (s.getReg .x9 + BitVec.ofNat 64 (64 + 8 * w)) ∧ s.getMem (s.getReg .x9 + BitVec.ofNat 64 (64 + 8 * w)) = T.w (2 * i + e).log2 w := by
  have nd := kidNd h1 h2 e he
  have ea : s.getReg .x9 + BitVec.ofNat 64 (64 + 8 * w) = BitVec.ofNat 64 (T.row (2 * i + e) + 8 * w) := by rw [h9, ad8, row_kid h1 he]; congr 1; ring
  rw [ea]; exact ⟨hM.okRow hT nd hw, rowW hT hE nd hw⟩

/-- The caller keeps the child number in x28 for the three-bit override. -/
theorem u200 {dead : Prop} (hc : BatchAt image b patch dead) (hT : TabOK T) (hM : TabM M T) {i : Nat} (hi : 1 ≤ i) (hj : i < T.tip0)
    (s : MachineState) (hp : s.pc = ad b 200) (env : Env T s) (hA : AtN T s i)
    (hm : OkM M (BitVec.ofNat 64 (T.ub (2*i)))) :
    ∃ t, Row.Path M image b 21 209 [.x1,.x5,.x6,.x26,.x27,.x28] s t ∧ t.getReg .x26 = 0#64 ∧
      t.getReg .x27 = (s.getMem (BitVec.ofNat 64 (T.ub (2*i))) <<< 32) >>> 32 ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨a5,w5⟩ := kidW hT hM env hi hj (e := 0) (w := 5) (by decide) (by decide) hA.2
  obtain ⟨a7,w7⟩ := kidW hT hM env hi hj (e := 0) (w := 7) (by decide) (by decide) hA.2
  obtain ⟨u,h,v28,v5,v26,m⟩ := u200raw (M := M) hc.search s hp a5
  rw [hA.1, shl1] at v28 v5
  rw [show s.getMem (s.getReg .x9 + 104#64) = _ from w5] at v5
  obtain ⟨v,k,n,addr⟩ := Row.childCall (M := M) (j := 204) hc hT hi hj (e := 0) (by decide) rfl rfl
    (by unfold ad; rw [BitVec.add_assoc]; rfl) h.pc (by rw [h.keep .x9]; exact a7)
    (by rw [m, h.keep .x9]; exact w7) ((h.keep _).trans hA.1) ((h.keep _).trans env.s4) v28 v5
  obtain ⟨t,z,v27,o⟩ := u205raw (M := M) hc.search v k.pc (by rw [addr]; exact hm)
  rw [addr, n, m] at v27
  exact ⟨t, ((Row.pathOf h).trans k [.x1,.x5,.x6,.x26,.x28]).trans (Row.pathOf z) [.x1,.x5,.x6,.x26,.x27,.x28],
    by rw [z.keep .x26,k.keep .x26,v26],v27,fun a => by rw [o,n,m]⟩

theorem u219 {dead : Prop} (hc : BatchAt image b patch dead) (hT : TabOK T) (hM : TabM M T) {i : Nat} (hi : 1 ≤ i) (hj : i < T.tip0)
    (s : MachineState) (hp : s.pc = ad b 219) (env : Env T s) (hA : AtN T s i)
    (x5 : s.getReg .x5 = BitVec.ofNat 64 (2*i)) (hx : OkM M (s.getReg .x10))
    (hm : OkM M (BitVec.ofNat 64 (T.ub (2*i+1)) + (s.getMem (s.getReg .x10) &&& s.getReg .x31) <<< 3)) :
    ∃ t, Row.Path M image b 22 229 [.x1,.x5,.x6,.x28,.x30] s t ∧
      t.getReg .x5 = s.getMem (BitVec.ofNat 64 (T.ub (2*i+1)) + (s.getMem (s.getReg .x10) &&& s.getReg .x31) <<< 3) ∧
      ∀ a, t.getMem a = s.getMem a := by
  have ht := hT.tip0.2
  obtain ⟨a5,w5⟩ := kidW hT hM env hi hj (e := 1) (w := 5) (by decide) (by decide) hA.2
  obtain ⟨a7,w7⟩ := kidW hT hM env hi hj (e := 1) (w := 7) (by decide) (by decide) hA.2
  obtain ⟨u,h,v28,v5,v30,m⟩ := u219raw (M := M) hc.search s hp a5 hx
  rw [x5, or_one i (by omega)] at v28 v5
  rw [show s.getMem (s.getReg .x9 + 104#64) = _ from w5] at v5
  obtain ⟨v,k,n,addr⟩ := Row.childCall (M := M) (j := 225) hc hT hi hj (e := 1) (by decide) rfl rfl
    (by unfold ad; rw [BitVec.add_assoc]; rfl) h.pc (by rw [h.keep .x9]; exact a7)
    (by rw [m, h.keep .x9]; exact w7) ((h.keep _).trans hA.1) ((h.keep _).trans env.s4) v28 v5
  obtain ⟨t,z,a,o⟩ := u226raw (M := M) hc.search v k.pc (by rw [addr,k.keep .x30,v30]; exact hm)
  rw [addr,k.keep .x30,v30,n,m] at a
  exact ⟨t, ((Row.pathOf h).trans k [.x1,.x5,.x6,.x28,.x30]).trans (Row.pathOf z) [.x1,.x5,.x6,.x28,.x30],
    a,fun w => by rw [o,n,m]⟩

theorem btKid (hT : TabOK T) {i : Nat} (h : T.Nd (2 * i)) : T.bt (2 * i + 1) = T.bt (2 * i) := by
  have := (hT.bt _ h).2.1
  rwa [show (2 * i) ^^^ 1 = 2 * i + 1 from Nat.xor_one_of_even (by simp)] at this

/-! ### `m2_x` -/

/-- `MS_HL` and `MS_HN` are as in `s0`. -/
theorem UV.hl (hT : TabOK T) (small : T.tip0 ≤ 512) {i rd nx : Nat} (hi : T.Nd i) {s0 s : MachineState} {F es : List PEnt} {out : List Nat} (h : UV T i rd s0 s es out) (hF : F.length ≤ 11264) (hx : nx ≤ 6144) (hH : HlI s0 F nx 0) :
    HlI s F nx 0 := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have q0 : aHL = 0x118000 := rfl
  have q1 : aMK = 0x124000 := rfl
  have q2 : aES = 0x130000 := rfl
  have q3 : aHN = 0x172000 := rfl
  have e0 := hT.eb i hi
  have F0 := hT.F
  have t0 := hT.tip0.2
  have i2 := hi.2
  have far : ∀ a < 0x190000, (0x118000 ≤ a ∧ a < 0x124000 ∨ 0x172000 ≤ a) → s.getMem (BitVec.ofNat 64 a) = s0.getMem (BitVec.ofNat 64 a) := fun a ha h1 =>
    outB h.chg (by omega) (by simp only [List.forall_mem_cons, Tab.sa]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)
  intro x hx'
  rw [far _ (by omega) (by omega)]
  exact (hH x hx').congr fun j hj => far _ (by have := (mem_wl hj).2; omega) (by omega)

theorem mkSR {s t : MachineState} (h : MemEqOutside [(T.F + 120, T.F + 128), (aMK, aMK + 8 * 6144)] s t) : MemEqOutside (SR T) s t := outSub h fun r hr => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨(T.F + 112, T.F + 144), by simp, by dsimp only; omega, by dsimp only; omega⟩
  · exact ⟨(aMK, aMK + 8 * 6144), by simp, le_rfl, le_rfl⟩

theorem leafK {s t : MachineState} (h : RegsPreserved leafClob s t) : ∀ r ∈ Reg.x25 :: .x26 :: KR, t.getReg r = s.getReg r := fun r hr => h r (by revert r; decide)

/-- **`m2_x`.** The usable left entries `xs` with their partners among `ur`. -/
theorem xS {I : SimImpl M} {dead : Prop} (joinHash : JoinHashAtI I image b T 53) (plain : Signer.Plain c) (small : T.tip0 ≤ 512) (hc : BatchAt image b patch dead) (hT : TabOK T) (hM : TabM M T) (hdead : T.tip0 ≠ 412 → dead) {i rd k x : Nat} {s0 : MachineState} {F : List PEnt} {l r : PSt} {ur : List Nat} (G : KS T i s0 F l.es r.es) (hq : IsAsk (c.ask k x 0) (T.hdJ i) T.x2)
    (hH : HlI s0 F l.es.length 0) (hR : Bkts 48 s0 (T.ub (2 * i + 1)) (T.eb (2 * i + 1)) (T.bt (2 * i + 1)) r.es ur) (hur : ∀ y ∈ ur, y < r.es.length) :
    ∀ (xs : List Nat) {s : MachineState} {es : List PEnt} {out : List Nat} {done : List (Nat × Nat)}, (∀ x ∈ xs, x < l.es.length) → s.pc = ad b 209 → UV T i rd s0 s es out →
    s.getReg .x27 = BitVec.ofNat 64 (hd1 xs) → Chain 48 s0 (T.eb (2 * i)) xs → Wds s aMK 6144 (fun _ => 0) → out.length ≤ T.cap i → UseI F done es out →
    (done ++ pairsP (T.bt (2 * i)) l r xs ur).Nodup →
    AmtPI I image s (useP c k x l r F ((pairsP (T.bt (2 * i)) l r xs ur).take (T.cap i - out.length)) es out)
      (164 * xs.length + 36 * wlS F xs + cEnt * (T.cap i - out.length) + 1) fun t y m =>
      t.pc = ad b 271 ∧ UV T i rd s0 t y.1 y.2 ∧ Wds t aMK 6144 (fun _ => 0) ∧
      UseI F (done ++ (pairsP (T.bt (2 * i)) l r xs ur).take (T.cap i - out.length)) y.1 y.2 ∧ y.1.length = es.length + m := by
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  have q1 : aMK = 0x124000 := rfl
  obtain ⟨F8, F0, F1⟩ := hT.F
  have hi := G.nd
  have i1 : 1 ≤ i := by have := hi.1; omega
  have t0 := hT.tip0.2
  have jn := G.jn
  have cp := G.cp
  have fc := G.cap
  have ex := hT.eb _ G.ndx
  have uy := hT.ub _ G.ndy
  have b20 := hT.bt _ G.ndx
  have beq := btKid hT G.ndx
  have x4 := G.x4
  have y4 := G.y4
  have rx := G.rx
  have rmF : F.length ≤ T.room i := by unfold Tab.room; rw [if_pos jn]; omega
  intro xs
  induction xs with
  | nil =>
    intro s es out done _ hpc hU r27 _ hW hn hI _
    obtain ⟨s1, r1, m1⟩ := u209 (M := M) hc.search s hpc
    rw [r27, if_pos (show BitVec.ofNat 64 (hd1 []) = 0#64 from rfl)] at r1
    rw [show pairsP (T.bt (2 * i)) l r [] ur = [] from rfl, List.take_nil, useP, List.append_nil]
    have ho : out.length ≤ 11264 := by omega
    exact (AmtPI.run r1.r (AmtPI.pure (I := I) (K := 0) ⟨r1.pc, hU.nop hT hi ho (fun r hr => r1.regs r (by revert r; decide)) m1, fun k hk => (m1 _).trans (hW k hk), hI, rfl⟩)).mono (by omega)
      fun _ _ _ h => h
  | cons x0 xs ih =>
    intro s es out done hxs hpc hU r27 hC hW hn hI hnd
    have hx : x0 < l.es.length := hxs x0 List.mem_cons_self
    have ho : out.length ≤ 11264 := by omega
    obtain ⟨s1, r1, m1⟩ := u209 (M := M) hc.search s hpc
    rw [r27, if_neg (fun e => by have := (wz (by simp only [hd1]; omega)).1 e; simp only [hd1] at this; omega)] at r1
    have U1 := hU.nop hT hi ho (fun r hr => r1.regs r (by revert r; decide)) m1
    obtain ⟨s2, r2, g14, m2⟩ := u210 (M := M) hc.search s1 r1.pc
    have U2 := U1.nop hT hi ho (fun r hr => r2.regs r (by revert r; decide)) m2
    -- ms_mark
    obtain ⟨s3, r3, p3, ra3, k3, m3⟩ := callB (M := M) hc 211 467 _ _ rfl rfl (by decide) s2 r2.pc
    have U3 := U2.nop hT hi ho (fun r hr => k3 r (by revert r; decide)) m3
    have v3 : s3.getReg .x27 = BitVec.ofNat 64 (x0 + 1) := by rw [k3 _ (by decide), r2.keep _, r1.keep _, r27]; rfl
    obtain ⟨s4, n4, c4, l4, l4', R4, W4, p4, k4, o4⟩ := mark_on hc hT hM (F := F) U3.env hi U3.at_.1 p3 hx x4 v3 (by rw [k3 _ (by decide), g14]) (ny := 6144) le_rfl (by omega) rmF
      (fun e he => (G.ri e he).trans_le y4) (U3.node.ents.pre hI.pre).lws G.nodup (U3.hl hT small hi (by omega) x4 hH) (fun k hk => by rw [m3, m2, m1]; exact hW k hk)
    rw [ra3, adEven1 hc.search] at p4
    have U4 := U3.scr hT hi ho (leafK k4) (mkSR o4)
    have v4 : s4.getReg .x27 = BitVec.ofNat 64 (x0 + 1) := (k4 _ (by decide)).trans v3
    -- ms_kids
    obtain ⟨s5, r5, g10, g11, m5⟩ := u212 (M := M) hc.search s4 p4
    rw [v4, show BitVec.ofNat 64 (x0 + 1) + 18446744073709551615#64 = BitVec.ofNat 64 x0 from sub8 _ (by decide)] at g10
    have U5 := U4.nop hT hi ho (fun r hr => r5.regs r (by revert r; decide)) m5
    obtain ⟨s6, r6, p6, ra6, k6, m6⟩ := callB (M := M) hc 214 366 _ _ rfl rfl (by decide) s5 r5.pc
    have U6 := U5.nop hT hi ho (fun r hr => k6 r (by revert r; decide)) m6
    obtain ⟨s7, r7, f10, -, p7, k7, m7⟩ := shared_kids_specM hc.toSrCold hT hM s6 i x0 0 p6 U6.env i1 jn U6.at_.1 ((k6 _ (by decide)).trans g10) ((k6 _ (by decide)).trans g11)
    rw [ra6, adEven1 hc.search] at p7
    have U7 := U6.nop hT hi ho (fun r hr => k7 r (by revert r; decide)) m7
    -- the mask
    obtain ⟨s9, R9, p9, g5, g31, k9, m9⟩ : ∃ t, RunM M image s7 t 17 ∧ t.pc = ad b 219 ∧ t.getReg .x5 = BitVec.ofNat 64 (2 * i) ∧ t.getReg .x31 = BitVec.ofNat 64 (2 ^ T.bt (2 * i) - 1) ∧
        RegsPreserved [.x1, .x5, .x31] s7 t ∧ ∀ a, t.getMem a = s7.getMem a := by
      obtain ⟨s8, r8, h5, h31, m8⟩ := u215 (M := M) hc.search s7 p7
      rw [U7.at_.1.1, shl1] at h5 r8
      rw [U7.env.s4, tn (by omega), tn (by omega)] at r8
      by_cases ht : 2 * i < T.tip0
      · rw [if_pos ht] at r8
        obtain ⟨a1, a2⟩ := kidW hT hM (U7.nop hT hi ho (fun r hr => r8.regs r (by revert r; decide)) m8).env i1 jn (e := 0) (w := 3) (by omega) (by omega) ((r8.keep _).trans U7.at_.1.2)
        obtain ⟨s9, r9, h31', m9⟩ := u218 hc hT hdead jn s8 r8.pc a1 ((r8.keep _).trans U7.at_.1.1) ((r8.keep _).trans U7.env.s4) a2
        have e31 := b20.2.2
        rw [if_pos ht] at e31
        exact ⟨s9, r8.r.seq r9.run, r9.pc, (r9.keep _).trans h5, h31'.trans e31, r8.regs.trans r9.regs (by decide) (by decide), fun a => (m9 a).trans (m8 a)⟩
      · rw [if_neg ht] at r8
        have e31 := b20.2.2
        rw [if_neg ht] at e31
        exact ⟨s8, r8.r.up (by omega), r8.pc, h5, by rw [h31, e31]; rfl, r8.regs.mono (by decide), m8⟩
    have U9 := U7.nop hT hi ho (fun r hr => k9 r (by revert r; decide)) m9
    -- the bucket of the partners
    set v := (l.es.getD x0 default).v with hv
    set ys := inB (T.bt (2 * i + 1)) r.es ur (v.toNat % 2 ^ T.bt (2 * i + 1)) with hys
    have z9 : s9.getReg .x10 = BitVec.ofNat 64 (T.eb (2 * i) + 24 * x0) := (k9 _ (by decide)).trans f10
    have v9 : s9.getMem (s9.getReg .x10) = nodeLo0 v := by
      rw [z9]; exact (valKid G.x hx (s := s9) fun z hz => U9.kid hT small hi G.ndx (by omega) (Or.inr ⟨G.ndx, Or.inl ⟨by omega, by omega⟩⟩)).1
    have mlt : v.toNat % 2 ^ T.bt (2 * i + 1) < 2 ^ T.bt (2 * i + 1) := Nat.mod_lt _ (by positivity)
    have bA : BitVec.ofNat 64 (T.ub (2*i+1)) + (s9.getMem (s9.getReg .x10) &&& s9.getReg .x31) <<< 3 =
        BitVec.ofNat 64 (T.ub (2 * i + 1) + 8 * (v.toNat % 2 ^ T.bt (2 * i + 1))) := by
      rw [v9, g31, bucket_no _ b20.1, ad8, beq]
    obtain ⟨sA, rA, gA, mA⟩ := u219 hc hT hM i1 jn s9 p9 U9.env U9.at_.1 g5 (by rw [z9]; exact hM.okLo (by omega) (by omega)) (by rw [bA]; exact hM.okLo (by omega) (by omega))
    have B0 := hR _ mlt
    rw [← hys] at B0
    have ysL : ∀ y ∈ ys, y < r.es.length := fun y hy => hur y (List.mem_filter.1 hy).1
    have h1 := hd1_lt ysL
    have h2 : hd1 ys.reverse ≤ r.es.length := hd1_lt fun y hy => ysL y (List.mem_reverse.1 hy)
    rw [bA, U9.kid hT small hi G.ndy (by omega) (Or.inr ⟨G.ndy, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩), B0.1] at gA
    have UA := U9.nop hT hi ho (fun r hr => rA.regs r (by revert r; decide)) mA
    have aF : sA.getReg .x2 + 112#64 = BitVec.ofNat 64 (T.F + 112) := by rw [UA.env.sp]; exact ad8 _ 112
    obtain ⟨sB, rB, -, mB⟩ := u229 (M := M) hc.search sA rA.pc (by rw [aF]; exact hM.okF hT (o := 112) (by omega) (by decide))
    rw [aF, gA, lowHalf (by omega) (by omega)] at mB
    have oB := frOut hT (by omega) (by omega) mB
    have UB := UA.scr hT hi ho (fun r hr => rB.regs r (by revert r; decide)) (frSR oB)
    have vB : sB.getReg .x27 = BitVec.ofNat 64 (x0 + 1) := by rw [rB.keep _, rA.keep _, k9 _ (by decide), k7 _ (by decide), k6 _ (by decide), r5.keep _, v4]
    have WB : Wds sB aMK 6144 (mark F x0) := Wds.out (s := sA) (fun k hk => by rw [mA, m9, m7, m6, m5]; exact W4 k hk) oB (by omega) (by omega)
    have pe : pairsP (T.bt (2 * i)) l r (x0 :: xs) ur = (ys.map fun y => (x0, y)) ++ pairsP (T.bt (2 * i)) l r xs ur := by
      rw [pairsP_cons]; congr 2
      rw [hys, beq]; unfold parts inB agree
      exact List.filter_congr fun y _ => Bool.beq_comm
    rw [pe] at hnd ⊢
    have Y := yS joinHash plain small hc hT hM hdead (rd := rd) (c := c) (k := k) (x := x) G hq hx ys (s := sB) (es := es) (out := out) (done := done) ysL rB.pc UB vB (by rw [mB, if_pos rfl]) B0.2 WB hn hI
      (hnd.sublist (by rw [← List.append_assoc]; exact List.sublist_append_left _ _))
    rw [take_pairs, useP_append, List.map_take]
    set A := (ys.map fun y => (x0, y)).take (T.cap i - out.length) with hA
    have Al : A.length = min (T.cap i - out.length) ys.length := by rw [hA, List.length_take, List.length_map]
    have Rb : RunM M image s sB (18 * (withL F x0).length + 86) := ((((((((((r1.r.seq r2.r).seq (RunM.of r3 le_rfl le_rfl)).seq (RunM.of R4 l4 l4')).seq r5.r).seq (RunM.of r6 le_rfl le_rfl)).seq r7).seq R9).seq rA.run).seq
      rB.r)).up (by omega)
    have ws : wlS F (x0 :: xs) = (withL F x0).length + wlS F xs := by simp [wlS]
    have key := AmtPI.run Rb (AmtPI.bind Y (K2 := 18 * (withL F x0).length + 61 + (164 * xs.length + 36 * wlS F xs + cEnt * (T.cap i - (out.length + A.length)) + 1))
      (Q := fun t y m => t.pc = ad b 271 ∧ UV T i rd s0 t y.1 y.2 ∧ Wds t aMK 6144 (fun _ => 0) ∧
        UseI F (done ++ (A ++ (pairsP (T.bt (2 * i)) l r xs ur).take (T.cap i - out.length - ys.length))) y.1 y.2 ∧ y.1.length = es.length + m)
      (j := fun x' => useP c k x l r F ((pairsP (T.bt (2 * i)) l r xs ur).take (T.cap i - out.length - ys.length)) x'.1 x'.2) ?_)
    · refine key.mono ?_ fun _ _ _ h => h
      rw [ws, List.length_cons]
      unfold cEnt
      omega
    rintro sC ⟨es', out'⟩ m ⟨pC, UC, vC, WC, IC, LC⟩
    dsimp only at UC IC LC ⊢
    have ol : out'.length = out.length + A.length := by rw [IC.len, List.length_append, hI.len]
    have ho' : out'.length ≤ 11264 := by omega
    -- clear the marks
    obtain ⟨sD, rD, gD, mD⟩ := u261 (M := M) hc.search sC pC
    have UD := UC.nop hT hi ho' (fun r hr => rD.regs r (by revert r; decide)) mD
    obtain ⟨sE, rE, pE, raE, kE, mE⟩ := callB (M := M) hc 262 467 _ _ rfl rfl (by decide) sD rD.pc
    have UE := UD.nop hT hi ho' (fun r hr => kE r (by revert r; decide)) mE
    have vE : sE.getReg .x27 = BitVec.ofNat 64 (x0 + 1) := by rw [kE _ (by decide), rD.keep _, vC]
    obtain ⟨sG, nG, cG, lG, lG', RG, WG, pG, kG, oG⟩ := mark_off hc hT hM (F := F) UE.env hi UE.at_.1 pE hx x4 vE (by rw [kE _ (by decide), gD]) (ny := 6144) le_rfl (by omega) rmF
      (fun e he => (G.ri e he).trans_le y4) (UE.node.ents.pre IC.pre).lws (UE.hl hT small hi (by omega) x4 hH) (fun k hk => by rw [mE, mD]; exact WC k hk)
    rw [raE, adEven1 hc.search] at pG
    have UG := UE.scr hT hi ho' (leafK kG) (mkSR oG)
    have vG : sG.getReg .x27 = BitVec.ofNat 64 (x0 + 1) := (kG _ (by decide)).trans vE
    obtain ⟨sH, rH, mH⟩ := u263 hc hT hM hdead hi sG pG UG.env UG.at_.1
    rw [UG.s10] at rH
    have UH := UG.nop hT hi ho' (fun r hr => rH.regs r (by revert r; decide)) mH
    have RH : RunM M image sC sH (18 * (withL F x0).length + 37) := (((rD.r.seq (RunM.of rE le_rfl le_rfl)).seq (RunM.of RG lG lG')).seq rH.run).up (by omega)
    by_cases full : out'.length = T.cap i
    · rw [if_pos (by rw [full])] at rH
      have z0 : T.cap i - out.length - ys.length = 0 := by omega
      rw [z0, List.take_zero, List.append_nil, useP]
      exact (AmtPI.run RH (AmtPI.pure (I := I) (K := 0) ⟨rH.pc, UH, fun k hk => (mH _).trans (WG k hk), IC, by omega⟩)).mono (by omega) fun _ _ _ h => h
    rw [if_neg (fun e => full ((weq (by omega) (by omega)).1 e))] at rH
    have Ay : A = ys.map fun y => (x0, y) := by rw [hA]; exact List.take_of_length_le (by rw [List.length_map]; omega)
    have Al' : A.length = ys.length := by rw [Ay, List.length_map]
    -- the next left entry
    obtain ⟨sI, rI, i10, i11, mI⟩ := u265 (M := M) hc.search sH rH.pc
    rw [rH.keep .x27, vG, show BitVec.ofNat 64 (x0 + 1) + 18446744073709551615#64 = BitVec.ofNat 64 x0 from sub8 _ (by decide)] at i10
    have UI := UH.nop hT hi ho' (fun r hr => rI.regs r (by revert r; decide)) mI
    obtain ⟨sJ, rJ, pJ, raJ, kJ, mJ⟩ := callB (M := M) hc 267 366 _ _ rfl rfl (by decide) sI rI.pc
    have UJ := UI.nop hT hi ho' (fun r hr => kJ r (by revert r; decide)) mJ
    obtain ⟨sK, rK, k10, -, pK, kK, mK⟩ := shared_kids_specM hc.toSrCold hT hM sJ i x0 0 pJ UJ.env i1 jn UJ.at_.1 ((kJ _ (by decide)).trans i10) ((kJ _ (by decide)).trans i11)
    rw [raJ, adEven1 hc.search] at pK
    have UK := UJ.nop hT hi ho' (fun r hr => kK r (by revert r; decide)) mK
    have a16 : sK.getReg .x10 + 16#64 = BitVec.ofNat 64 (T.eb (2 * i) + 24 * x0 + 16) := by rw [k10]; exact ad8 _ 16
    obtain ⟨sL, rL, vL, mL⟩ := u268 (M := M) hc.search sK pK (by rw [a16]; exact hM.okLo (by omega) (by omega))
    rw [a16, UK.kid hT small hi G.ndx (by omega) (Or.inr ⟨G.ndx, Or.inl ⟨by omega, by omega⟩⟩), us_word, hC.1] at vL
    have UL := UK.nop hT hi ho' (fun r hr => rL.regs r (by revert r; decide)) mL
    have IH := ih (s := sL) (fun z hz => hxs z (List.mem_cons_of_mem _ hz)) rL.pc UL vL hC.2 (fun k hk => by rw [mL, mK, mJ, mI, mH]; exact WG k hk) (by omega) IC
      (by rw [Ay, List.append_assoc]; exact hnd)
    rw [ol, ← Nat.sub_sub, Al'] at IH
    rw [Al', ← Nat.sub_sub]
    refine (AmtPI.run ((((RH.seq rI.r).seq (RunM.of rJ le_rfl le_rfl)).seq rK).seq rL.r) IH).mono (by omega) ?_
    rintro t' z m' ⟨w1, w2, w3, w4, w5⟩
    exact ⟨w1, w2, w3, by rw [List.append_assoc] at w4; exact w4, by omega⟩

/-- **`m2_go` to `m2_lists`.** -/
theorem useS {I : SimImpl M} {dead : Prop} (joinHash : JoinHashAtI I image b T 53) (plain : Signer.Plain c) (small : T.tip0 ≤ 512) (hc : BatchAt image b patch dead) (hT : TabOK T) (hM : TabM M T) (hdead : T.tip0 ≠ 412 → dead) {i rd k x : Nat} {s : MachineState} {F : List PEnt} {l r : PSt} {ul ur : List Nat} (G : KS T i s F l.es r.es) (hq : IsAsk (c.ask k x 0) (T.hdJ i) T.x2)
    (hpc : s.pc = ad b 200) (hE : Env T s) (hA : AtS T s i F.length) (hN : NodeL T s i rd F) (hH : HlI s F l.es.length 0) (hZ : Wds s aMK 6144 fun _ => 0)
    (hL : Bkt 48 s (T.ub (2 * i)) (T.eb (2 * i)) ul) (hul : ∀ y ∈ ul, y < l.es.length) (nul : ul.Nodup)
    (hR : Bkts 48 s (T.ub (2 * i + 1)) (T.eb (2 * i + 1)) (T.bt (2 * i + 1)) r.es ur) (hur : ∀ y ∈ ur, y < r.es.length) (nur : ur.Nodup) :
    AmtPI I image s (useP c k x l r F ((pairsP (T.bt (2 * i)) l r ul ur).take (T.cap i)) F []) (164 * ul.length + 36 * F.length + cEnt * T.cap i + 22) fun t y m =>
      t.pc = ad b 271 ∧ UV T i rd s t y.1 y.2 ∧ Wds t aMK 6144 (fun _ => 0) ∧ UseI F ((pairsP (T.bt (2 * i)) l r ul ur).take (T.cap i)) y.1 y.2 ∧ y.1.length = F.length + m := by
  have i1 : 1 ≤ i := by have := G.nd.1; omega
  have x4 := G.x4
  have ux := hT.ub _ G.ndx
  have hpw := Nat.two_pow_pos (T.bt (2 * i))
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨t, r1, h26, h27, m1⟩ := u200 hc hT hM i1 G.jn s hpc hE hA.1 (hM.okLo (by omega) (by omega))
  have h1 := hd1_lt hul
  have h2 : hd1 ul.reverse ≤ l.es.length := hd1_lt fun y hy => hul y (List.mem_reverse.1 hy)
  rw [hL.1, lowHalf (by omega) (by omega)] at h27
  have U : UV T i rd s t F [] := by
    have hu : MemEqOutside (UR T i) s t := fun a _ => m1 a
    exact ⟨hu, hE.ur hT G.nd (fun r hr => r1.regs r (by revert r; decide)) hu, ⟨⟨(r1.keep _).trans hA.1.1, (r1.keep _).trans hA.1.2⟩, (r1.keep _).trans hA.2.1, (r1.keep _).trans hA.2.2⟩,
      hN.frameB G.nd fun a _ => m1 _, h26, Arr.nil _ _, fun r h => r1.regs r (by revert r; decide)⟩
  have X := xS joinHash plain small hc hT hM hdead (rd := rd) (c := c) (k := k) (x := x) G hq hH hR hur ul (s := t) (es := F) (out := []) (done := []) hul r1.pc U h27 hL.2 (fun k hk => (m1 _).trans (hZ k hk)) (Nat.zero_le _)
    (UseI.init G.nodup) (by rw [List.nil_append]; exact nodup_pairsP nul nur)
  rw [List.length_nil, Nat.sub_zero, List.nil_append] at X
  exact (AmtPI.run r1.run X).mono (by have := wlS_le (F := F) nul; omega) fun _ _ _ h => h

/-- **`m2_full` to `m2_lists`** (`AmtI`). -/
theorem use_stmtI {I : SimImpl M} {dead : Prop} (joinHash : JoinHashAtI I image b T 53) (hc : BatchAt image b patch dead) (hdead : T.tip0 ≠ 412 → dead) : UseStmtI I image b T := by
  intro c i k x rd l r nl nr ul ur F st q s plain small hT hM hL hE hi jn hq hpc hA hZ hN hI hl hr cx ex ey rx ry uL ltL ndL uR ltR ndR
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  have q0 : aHL = 0x118000 := rfl
  have q1 : aMK = 0x124000 := rfl
  have q2 : aES = 0x130000 := rfl
  have q3 : aHN = 0x172000 := rfl
  have i2 := hi.1
  have t0 := hT.tip0.2
  have F0 := hT.F
  have e0 := hT.eb i hi
  have lb0 := hT.lb i hi
  have ndx := kidNd (T := T) (by omega : 1 ≤ i) jn 0 (by omega)
  have ndy := kidNd (T := T) (by omega : 1 ≤ i) jn 1 (by omega)
  rw [Nat.add_zero] at ndx
  have kx := hL.kid _ ndx (by omega)
  have ky := hL.kid _ ndy (by omega)
  have cp := hL.cap i hi jn
  have fc := hI.len
  have rmF : F.length ≤ T.room i := by unfold Tab.room; rw [if_pos jn]; omega
  have hli : ∀ e ∈ F, e.li < l.es.length ∧ e.ri < r.es.length := fun e he => by
    have := hI.rng (ixs e) (List.mem_append_left _ (List.mem_map_of_mem he))
    unfold ixs at this; dsimp only at this; omega
  -- `m2_full`
  obtain ⟨u, n, κ, h1, h2, R, pu, hH, w8, ku, ou⟩ := full_spec hc hT hM hE hi jn hA hpc cx (by omega) (by omega) rmF (fun e he => (hli e he).1) hN.ents.lws
  have far : ∀ a < MEMORY_BYTES, (a < 0x118000 ∨ 0x190000 ≤ a) → (a < Tab.sa i + 8 ∨ Tab.sa i + 16 ≤ a) → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha g1 g2 =>
    outB ou ha (by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)
  have kid : ∀ j, T.Nd j → i ≠ j → ∀ a, Own T j a → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun j hj hij a ha => by
    have rg := Own.rangeB hT hj.2 ha
    have no : ¬ (Tab.sa i ≤ a ∧ a < Tab.sa i + 32) := fun h => hij (hT.sep i j a (by omega) hi.2 (by have := hj.1; omega) hj.2 (Or.inl h) ha)
    refine far a (by omega) ?_ (by omega)
    have j2 := hj.2
    rcases ha with ha | ⟨_, ha | ha | ha⟩
    · unfold Tab.sa at ha; omega
    · have := hT.eb j hj; omega
    · have := hT.lb j hj; omega
    · have := hT.ub j hj; omega
  have EB : ∀ j, T.Nd j → i ≠ j → ∀ m ≤ T.room j, Eqr s u (T.eb j) (T.eb j + 24 * m) := fun j hj hij m hm a g1 g2 => kid j hj hij a (Or.inr ⟨hj, Or.inl ⟨g1, by omega⟩⟩)
  have UB : ∀ j, T.Nd j → i ≠ j → Eqr s u (T.ub j) (T.ub j + 8 * 2 ^ T.bt j) := fun j hj hij a g1 g2 => kid j hj hij a (Or.inr ⟨hj, Or.inr (Or.inr ⟨g1, g2⟩)⟩)
  have sai : Tab.sa i + 32 ≤ 0x118000 := by unfold Tab.sa; omega
  have sal : 0x110000 ≤ Tab.sa i := by unfold Tab.sa; omega
  have Eu : Env T u := hE.frameB hT (fun r hr => ku r (by revert r; decide)) fun a ha _ g => far a ha (by omega) (by unfold Tab.sa; omega)
  have Au : AtS T u i F.length := ⟨⟨(ku _ (by decide)).trans hA.1.1, (ku _ (by decide)).trans hA.1.2⟩, (ku _ (by decide)).trans hA.2.1, (ku _ (by decide)).trans hA.2.2⟩
  have Nu : NodeL T u i rd F := hN.congr (far _ (by omega) (by omega) (by omega)) (fun a g1 g2 => far a (by omega) (by omega) (by omega)) (fun a g1 g2 => far a (by omega) (by omega) (by omega))
  have Zu : Wds u aMK 6144 fun _ => 0 := fun j hj => (outB ou (by omega) (by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)).trans (hZ j hj)
  have nF : (F.map ixs).Nodup := (List.nodup_append'.1 hI.nodup).1
  have G : KS T i u F l.es r.es := ⟨hi, jn, ex.congr (EB _ ndx (by omega) _ rx), ey.congr (EB _ ndy (by omega) _ ry), rx, ry, by omega, by omega, fc, cp, nF, fun e he => (hli e he).1, fun e he => (hli e he).2⟩
  unfold UseB at uL uR
  rw [if_pos (by omega)] at uL
  rw [if_neg (by omega)] at uR
  have p1 : 0 < 2 ^ T.bt (2 * i) := by positivity
  have BL : Bkt 48 u (T.ub (2 * i)) (T.eb (2 * i)) ul := ⟨(UB _ ndx (by omega) _ le_rfl (by omega)).trans uL.1, uL.2.congr fun k hk => fld_congr (EB _ ndx (by omega) _ rx) (ltL k hk)⟩
  have BR := uR.congr (EB _ ndy (by omega) _ ry) (UB _ ndy (by omega)) ltR
  have X := useS joinHash plain small hc hT hM hdead (rd := rd) (c := c) (k := k) (x := x) G hq pu Eu Au Nu hH Zu BL ltL ndL BR ltR ndR
  refine AmtI.mono (AmtPI.run (RunM.of R h1 h2) X) (by omega) ?_
  rintro t ⟨es', out⟩ _ m - ⟨pt, U, Zt, Iu, L⟩
  dsimp only at U Iu L ⊢
  have dl : ((pairsP (T.bt (2 * i)) l r ul ur).take (T.cap i)).length ≤ T.cap i := by rw [List.length_take]; omega
  have ol := Iu.len
  refine ⟨pt, U.env, fun r hr => ?_, (outSub ou fun r hr => ?_).trans (outSub U.chg fun r hr => ?_), U.at_, Zt, U.node, ?_, U.s10, U.arr, Iu.nodup ((nodup_pairsP ndL ndR).sublist (List.take_sublist _ _)),
    fun j hj => Iu.lt hj, L, by have := Iu.size; omega, by omega⟩
  · by_cases g : r ∈ [Reg.x3, .x4]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at g
      rcases g with rfl | rfl <;> exact (U.reg _ (by decide)).trans (ku _ (by decide))
    · cases r <;> first | rfl | exact absurd (by decide) hr | exact absurd (by decide) g | exact U.env.sp.trans hE.sp.symm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨(Tab.sa i, Tab.sa i + 16), by simp, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨(0x118000, 0x190000), by simp, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨(0x118000, 0x190000), by simp, by dsimp only; omega, by dsimp only; omega⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(0x1000, 0x1060), by simp, le_rfl, le_rfl⟩
    · exact ⟨(T.F + 112, T.F + 144), by simp, le_rfl, le_rfl⟩
    · exact ⟨(Tab.sa i, Tab.sa i + 16), by simp, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨(0x118000, 0x190000), by simp, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨(0x118000, 0x190000), by simp, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨(T.eb i, T.eb i + 24 * T.room i), by simp, le_rfl, le_rfl⟩
  · exact (outB U.chg (by omega) (by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)).trans w8

/-- **`m2_full` to `m2_lists`.** -/
theorem use_stmt (joinHash : JoinHashAt image b T 53) (hc : BatchAt image b patch) : UseStmt image b T :=
  fun c i k x rd l r nl nr ul ur F st q s plain small hT =>
    use_stmtI joinHash.toI hc (fun _ => trivial) c i k x rd l r nl nr ul ur F st q s plain small hT (tabM_any T)

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrBatchX
