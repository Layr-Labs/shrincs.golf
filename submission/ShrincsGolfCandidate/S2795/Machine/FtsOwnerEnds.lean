import ShrincsGolfCandidate.S2795.Machine.FtsOwnerTop

/-! # `bgs_build_owner`: entry and return -/

namespace ShrincsGolfCandidate.S2795.Machine.FtsOwn

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {s t : MachineState}

/-- Stack slots of the saved registers. -/
def savedL : List (Nat × Reg) := [(0, .x1), (8, .x8), (16, .x9), (24, .x18), (32, .x19), (40, .x20), (48, .x21), (56, .x22), (64, .x23), (72, .x24), (80, .x25),
  (88, .x26), (96, .x27)]

/-- The registers of `s` are saved at `F`. -/
def Saved (s : MachineState) (F : Nat) (t : MachineState) : Prop := ∀ q ∈ savedL, t.getMem (BitVec.ofNat 64 (F + q.1)) = s.getReg q.2

theorem wrap144 {F n : Nat} (h : 18446744073709551472 ≤ n) (h' : n < 18446744073709551616) :
    BitVec.ofNat 64 (F + 144) + BitVec.ofNat 64 n = BitVec.ofNat 64 (F + (n - 18446744073709551472)) := by
  apply BitVec.eq_of_toNat_eq; rw [bv_ofNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

theorem off_inj {F a b : Nat} (hF : F + 144 ≤ 2 ^ 63) (ha : a < 144) (hb : b < 144) : BitVec.ofNat 64 (F + a) = BitVec.ofNat 64 (F + b) ↔ a = b := by
  rw [ofNat_inj (by omega) (by omega)]; omega

bbo_block eA 0 19
bbo_block eB 19 13
bbo_block eC 262 8
shrincs_block eD := symRun {} CODE_restore SG_PC_restore 40

theorem eA_run {F dst : Nat} (hpc : s.pc = pcO 0) (hF8 : F % 8 = 0) (hF1 : F + 144 ≤ 0x1000000) (h2 : s.getReg .x2 = BitVec.ofNat 64 (F + 144))
    (h14 : s.getReg .x14 = BitVec.ofNat 64 dst) :
    ∃ t, Steps signImage s 19 19 t ∧ t.pc = pcO 19 ∧ t.getReg .x2 = BitVec.ofNat 64 F ∧ t.getReg .x8 = s.getReg .x10 ∧ t.getReg .x9 = s.getReg .x11 ∧
      t.getReg .x18 = s.getReg .x12 ∧ t.getReg .x19 = s.getReg .x13 ∧ t.getReg .x3 = s.getReg .x3 ∧ t.getReg .x4 = s.getReg .x4 ∧ Saved s F t ∧
      t.getMem (BitVec.ofNat 64 (F + 104)) = BitVec.ofNat 64 dst ∧ MemEqOutside [(F, F + 112)] s t := by
  have hF : F + 144 ≤ 2 ^ 63 := by omega
  have hm : ∀ x, (eA.res.toState s).getMem x = memEval s eA.res.st.mem x := fun _ => rfl
  refine ⟨eA.res.toState s, blk eA (by decide) hpc ?_, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · ev [eA.res, h2, wrap144, Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceLT, Nat.add_zero]
    repeat' apply And.intro
    all_goals exact av8 (by omega) (by omega)
  · ev [eA.res, h2, wrap144, Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceLT, Nat.add_zero]
  · intro q hq
    simp only [savedL, List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [hm]
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [eA.res, memEval, Addr.eval, E.eval, h2, wrap144, Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceLT, off_inj hF, Nat.reduceEqDiff, if_true, if_false]
  · rw [hm]
    simp only [eA.res, memEval, Addr.eval, E.eval, h2, h14, wrap144, Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceLT, off_inj hF, Nat.reduceEqDiff, if_true, if_false]
  · refine SymState.memEqOutside s _ fun kv hkv a ha => ?_
    have h0 := ha _ (List.mem_singleton.mpr rfl)
    have hn : ∀ k, k < 112 → a ≠ BitVec.ofNat 64 (F + k) := by
      rintro k hk rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h0; simp only at h0; omega
    simp only [eA.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval, h2, wrap144, Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceLT] <;> exact hn _ (by decide)

theorem eB_run {F r ow pos : Nat} (hpc : s.pc = pcO 19) (hF8 : F % 8 = 0) (hF0 : 0x200000 ≤ F) (hF1 : F + 144 ≤ 0xfffb20) (hr : r < 15) (how : ow < 2 ^ 16) (hp : pos < 2 ^ 40)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h8 : s.getReg .x8 = BitVec.ofNat 64 r) (h9 : s.getReg .x9 = BitVec.ofNat 64 ow)
    (hpos : s.getMem 0x10e0#64 = BitVec.ofNat 64 pos) (hrow : s.getMem (BitVec.ofNat 64 (0xfffdc0 + 8 * r)) = rowW r) :
    ∃ t, Steps signImage s 13 13 t ∧ t.pc = (if r = 14 then pcO 32 else pcO 110) ∧ t.getReg .x20 = BitVec.ofNat 64 (bgsWord1 pos 0 ow) ∧
      (r ≠ 14 → t.getReg .x21 = BitVec.ofNat 64 (roundL r)) ∧ t.getMem (BitVec.ofNat 64 (F + 112)) = BitVec.ofNat 64 (0xfffdc0 + 8 * r) ∧
      Fr [.x5, .x6, .x7, .x20, .x21] [(F + 112, F + 120)] s t := by
  have hA : r * 8 + 0xfffdc0 = 0xfffdc0 + 8 * r := by omega
  have hw : BitVec.ofNat 64 pos ||| BitVec.ofNat 64 ow <<< 48 = BitVec.ofNat 64 (bgsWord1 pos 0 ow) := by
    rw [bv_or_shift_eq_add (by omega) (by decide) (by omega)]; congr 1; unfold bgsWord1; omega
  have hm : ∀ x, (eB.res.toState s).getMem x = if x = BitVec.ofNat 64 (F + 112) then BitVec.ofNat 64 (0xfffdc0 + 8 * r) else s.getMem x := fun x => by
    rw [Result.toState_getMem]; ev [eB.res, memEval, h2, h8, shl_nat, bv_ofNat_add, hA]
  refine ⟨eB.res.toState s, blk eB (by decide) hpc ?_, ?_, ?_, fun h14 => ?_, by rw [hm, if_pos rfl], SymState.regsPreserved rfl s _, fun x hx => ?_⟩
  · ev [eB.res, h2, h8, shl_nat, bv_ofNat_add]
    repeat' apply And.intro
    all_goals first | omega | (rw [Ne, ofNat_inj (by omega) (by omega)]; omega) | exact av1 (by omega) | exact av8 (by omega) (by omega)
  · ev [eB.res, h8]
    by_cases h : r = 14
    · subst h; rfl
    · rw [if_neg h, if_pos (by simpa using fun e => h ((ofNat_inj (a := r) (b := 14) (by omega) (by omega)).mp e))]; rfl
  · ev [eB.res, h9, hpos]; exact hw
  · ev [eB.res, h8, shl_nat, bv_ofNat_add, hA, hrow]; exact (row_facts r hr).2.1 h14
  · have hx := hx _ (List.mem_singleton.mpr rfl)
    rw [hm, if_neg]
    rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hx; simp only at hx; omega

theorem end_run {u : MachineState} {F p dst : Nat} {nd : Node} (hpc : u.pc = pcO 262) (hF8 : F % 8 = 0) (hF1 : F + 144 ≤ 0x1000000) (hF0 : 0x200000 ≤ F)
    (h2 : u.getReg .x2 = BitVec.ofNat 64 F) (h5 : u.getReg .x5 = BitVec.ofNat 64 p) (h29 : u.getReg .x29 = BitVec.ofNat 64 dst) (hp : p = 0x5c200 ∨ p = 0x5c400)
    (hd8 : dst % 8 = 0) (hd : dst + 24 ≤ 0x200000) (hn : Nd u p nd) (hs : Saved s F u) :
    ∃ t, Steps signImage u 23 23 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x2 = BitVec.ofNat 64 (F + 144) ∧ t.getReg .x3 = u.getReg .x3 ∧
      t.getReg .x4 = u.getReg .x4 ∧ (∀ q ∈ savedL, t.getReg q.2 = s.getReg q.2) ∧ Nd t dst nd ∧ MemEqOutside [(dst, dst + 24)] u t := by
  have hm := store3 (s := u) (t := eC.res.toState u) (a := dst) (nd := nd) (fun _ => rfl) (by omega)
    (by ev [h29]; simp) (by ev [h29, bv_ofNat_add]) (by ev [h29, bv_ofNat_add])
    (by ev [h5]; exact hn.1) (by ev [h5, bv_ofNat_add]; exact hn.2.1) (by ev [h5, bv_ofNat_add]; exact hn.2.2)
  have s1 := blk eC (by decide) hpc (by
    ev [eC.res, h5, h29, bv_ofNat_add, BitVec.add_zero]
    repeat' apply And.intro
    all_goals exact av8 (by omega) (by omega))
  have a2 : (eC.res.toState u).getReg .x2 = BitVec.ofNat 64 F := h2
  have a5 : (eC.res.toState u).getReg .x5 = BitVec.ofNat 64 (F + 144) := by ev [eC.res, h2, bv_ofNat_add]
  have p1 : (eC.res.toState u).pc = SG_PC_restore := rfl
  have sv : Saved s F (eC.res.toState u) := fun q hq => by
    have hq' : q.1 < 112 := by revert q; decide
    exact (mem_nat hm.2 (by omega) (by simp; omega)).trans (hs q hq)
  have a3 : (eC.res.toState u).getReg .x3 = u.getReg .x3 := rfl
  have a4 : (eC.res.toState u).getReg .x4 = u.getReg .x4 := rfl
  generalize eC.res.toState u = t1 at *
  have s2 := symRun_sound eD codeAt_SG_restore t1 p1 (by
    ev [eD.res, a2, bv_ofNat_add, BitVec.add_zero]
    repeat' apply And.intro
    all_goals exact av8 (by omega) (by omega))
  refine ⟨eD.res.toState t1, (s1.trans s2).of_eq rfl rfl, ?_, a5, a3, a4, fun q hq => ?_, hm.1, hm.2⟩
  · ev [eD.res, a2]
    have h := sv (0, .x1) (by decide)
    simp only [Nat.add_zero] at h
    rw [h]; rfl
  · have h := sv q hq
    simp only [savedL, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      ev [eD.res, a2, bv_ofNat_add] <;> exact h

end ShrincsGolfCandidate.S2795.Machine.FtsOwn
