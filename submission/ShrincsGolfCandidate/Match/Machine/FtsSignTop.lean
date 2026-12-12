import ShrincsGolfCandidate.Match.Machine.FtsSignAll
import ShrincsGolfCandidate.Match.Machine.FtsSignPath
import ShrincsGolfCandidate.Match.Machine.HtSignPath
import ShrincsGolfCandidate.Match.Machine.SgSave

/-! # `bgs_sign`: prologue, rounds, the search of the top, both outcomes
 -/

namespace ShrincsGolfCandidate.S2769.Machine.FtsSignP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

shrincs_block bP := symRun {} ((CODE_bgs_sign.drop 2).take 3) 0x3004#64 40
shrincs_block bI := symRun {} ((CODE_bgs_sign.drop 42).take 13) 0x3100#64 40
shrincs_block bQ := symRun {} ((CODE_bgs_sign.drop 55).take 2) 0x3134#64 40
shrincs_block bN := symRun {} ((CODE_bgs_sign.drop 57).take 6) 0x313c#64 40
shrincs_block bE := symRun {} ((CODE_bgs_sign.drop 63).take 6) 0x3154#64 40

/-- Words 2 to 4 of `bgs_sign` (inlined directly into `hs_pre0`, no prologue). -/
theorem runP (s : MachineState) (hpc : s.pc = SG_PC_bgs_sign_0) :
    ∃ t, Steps signImage s 3 3 t ∧ t.pc = 0x3010#64 ∧ t.getReg .x8 = BitVec.ofNat 64 0xa0000 ∧
      t.getReg .x9 = BitVec.ofNat 64 0xa8000 ∧ t.getReg .x22 = BitVec.ofNat 64 14 ∧ RegsPreserved [.x8, .x9, .x22] s t ∧
      ∀ b, t.getMem b = s.getMem b :=
  ⟨_, symRun_sound bP (bsAt 2 3 (by decide)) s hpc trivial, rfl, rfl, rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

/-! ### A found tree -/

/-- From the return of `ms_search` with a tree to `SG_PC_hs_pre0_tail`: nonce, path (via `hs_path + 20`) and the two top nodes. -/
theorem runFound (s : MachineState) (hpc : s.pc = 0x313c#64) {hp j n : Nat} {t : Tr} {p : VT × VT} (hn : n < 6) (hf : full t (n + 1) = true) (hj : j / 2 ^ (n + 1) = 1)
    (h8 : hp % 8 = 0) (h5 : 0x50000 ≤ hp) (hh : hp ≤ 0x100000) (h : PairAt s (BitVec.ofNat 64 hp) t p)
    (h16 : s.getReg .x16 = 1#64) (h18 : s.getReg .x18 = BitVec.ofNat 64 j) (h23 : s.getReg .x23 = BitVec.ofNat 64 hp) :
    ∃ v, Steps signImage s (6 + (8 + 12 * (n + 1)) + 6) (6 + (8 + 12 * (n + 1)) + 6) v ∧ v.pc = SG_PC_hs_pre0_tail ∧ v.getReg .x16 = 1#64 ∧
      NodeRegs v .x10 .x11 .x12 p.1.val ∧ NodeRegs v .x13 .x14 .x15 p.2.val ∧ RegsPreserved (.x18 :: callerClob) s v ∧
      MemEqOutside [(0x1a40, 0x1a48), (mnodeA 0, mnodeA (n + 1))] s v ∧ NonceAt v 4 (openPair p (route (n + 1) j)).2 ∧
      ∀ k < n + 1, NodeAt v (BitVec.ofNat 64 (mnodeA k)) ((openPair p (route (n + 1) j)).1.getD k 0) := by
  have ho := opens_pair hf h hj
  have hj2 : j < 128 := by
    have h := Nat.lt_mul_div_succ j (Nat.two_pow_pos (n + 1))
    rw [hj] at h
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show n + 1 ≤ 6 by omega)
    omega
  have hh' : hp + 0x1000 ≤ 0x110000 := by omega
  have s1 := symRun_sound bN (bsAt 57 6 (by decide)) s hpc trivial
  have r1 : RegsPreserved [.x6, .x10, .x11, .x12, .x29] s (bN.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ b, (bN.res.toState s).getMem b = s.getMem b := SymState.memEq_of_nil rfl s _
  have p1 : (bN.res.toState s).pc = HtS.haP 5 := by simp only [Result.toState_pc, bN.res, E.eval]; decide
  have a29 : (bN.res.toState s).getReg .x29 = 0x3154#64 := by simp only [Result.toState_getReg, RegFile.get, bN.res, E.eval]
  have a10 : (bN.res.toState s).getReg .x10 = BitVec.ofNat 64 4 := rfl
  have a11 : (bN.res.toState s).getReg .x11 = BitVec.ofNat 64 hp := h23
  have a12 : (bN.res.toState s).getReg .x12 = BitVec.ofNat 64 j := h18
  have a6 : (bN.res.toState s).getReg .x6 = BitVec.ofNat 64 (mnodeA 0) := rfl
  generalize bN.res.toState s = u at *
  have hmer : ∀ x ∈ (openPair p (route (n + 1) j)).1, InMerkle x := fun x hx => by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
    rw [ho.2.1] at hk
    have := (ho.2.2 k hk).2
    rwa [List.getD_eq_getElem _ _ (by rw [ho.2.1]; exact hk)] at this
  have hv0 : u.getMem (BitVec.ofNat 64 (hp + 32 * j + 24)) = BitVec.ofNat 64 (openPair p (route (n + 1) j)).2 := by
    rw [m1, ← ho.1, bv_ofNat_add, Nat.add_assoc]
  have hsib : ∀ i < n + 1, NodeAt u (BitVec.ofNat 64 (hp + 32 * (j / 2 ^ i ^^^ 1))) ((openPair p (route (n + 1) j)).1.getD i 0) := fun i hi => by
    have := (ho.2.2 i hi).1
    rw [bv_ofNat_add] at this
    exact NodeAt.same m1 this
  obtain ⟨v, s2, p2, nd, wn, _, r2, m2⟩ := HtS.pathRaw_run (l := 4) (H := hp) (D := mnodeA 0) (e := j) (N := n + 1)
    (o := (openPair p (route (n + 1) j)).1) (v := BitVec.ofNat 64 (openPair p (route (n + 1) j)).2)
    (by decide) h8 h5 (by omega) (by unfold mnodeA; omega) (by unfold mnodeA; omega) (by omega) (by unfold mnodeA; omega)
    (by omega) hj hmer ho.2.1 p1 a10 a11 a12 a6 hv0 hsib
  rw [a29, show (0x3154#64 : Word) &&& ~~~1#64 = 0x3154#64 from rfl] at p2
  have hME : mnodeA 0 + 32 * (n + 1) = mnodeA (n + 1) := by unfold mnodeA; ring
  have hN4 : 0x1a20 + 8 * 4 = 0x1a40 := rfl
  rw [hN4, hME] at m2
  rw [hN4] at wn
  have v23 : v.getReg .x23 = BitVec.ofNat 64 hp := (r2 _ (by decide)).trans ((r1 _ (by decide)).trans h23)
  have top : ∀ k z, k < 128 → NodeAt s (BitVec.ofNat 64 hp + BitVec.ofNat 64 (32 * k)) z → NodeAt v (BitVec.ofNat 64 (hp + 32 * k)) z := fun k z hk h => by
    rw [bv_ofNat_add] at h
    exact node_frame m2 (by omega) (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; unfold mnodeA; omega) (NodeAt.same m1 h)
  have t1 := top 2 _ (by decide) (vt_node h.left)
  have t2 := top 3 _ (by decide) (vt_node h.right)
  have i1 : InMerkle p.1.val ∧ InMerkle p.2.val := by
    have := h.fit
    cases t with
    | tip _ => exact this.elim
    | join _ _ _ _ => exact ⟨fit_val this.1, fit_val this.2⟩
  have o3 : bE.res.obligs v := by
    simp only [Result.obligs, bE.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    have w : ∀ j, j % 8 = 0 → j ≤ 104 → accessValid (v.getReg .x23 + BitVec.ofNat 64 j) 8 = true := fun j a b => by
      rw [v23, bv_ofNat_add]; refine valid8 ?_ ?_ <;> (try unfold MEMORY_BYTES) <;> omega
    exact ⟨w 104 rfl (by decide), w 96 rfl (by decide), w 72 rfl (by decide), w 64 rfl (by decide)⟩
  have e : ∀ j, v.getMem (v.getReg .x23 + BitVec.ofNat 64 j) = v.getMem (BitVec.ofNat 64 (hp + j)) := fun j => by rw [v23, bv_ofNat_add]
  have b1 := t1.2.1
  have b2 := t2.2.1
  rw [bv_ofNat_add _ 8] at b1 b2
  refine ⟨_, (s1.trans s2).trans (symRun_sound bE (bsAt 63 6 (by decide)) v p2 o3), by simp [Result.toState_pc, bE.res, E.eval],
    (SymState.regsPreserved (clob := [.x10, .x11, .x12, .x13, .x14, .x15]) rfl v _ .x16 (by decide)).trans ((r2 .x16 (by decide)).trans ((r1 .x16 (by decide)).trans h16)),
    ⟨(e 64).trans t1.1, (e 72).trans b1, ?_⟩, ⟨(e 96).trans t2.1, (e 104).trans b2, ?_⟩, ?_, ?_, ?_, fun k hk => ?_⟩
  · rw [hiBit_zero i1.1]; rfl
  · rw [hiBit_zero i1.2]; rfl
  · exact (r1.trans r2 (c := .x18 :: callerClob) (by decide) (by decide)).trans (SymState.regsPreserved rfl v _ : RegsPreserved callerClob v _) (fun _ h => h) (by decide)
  · intro b hb; exact (m2 b hb).trans (m1 b)
  · exact wn
  · have hmk : mnodeA 0 + 32 * k = mnodeA k := by unfold mnodeA; ring
    have := nd k hk; rw [hmk] at this
    exact NodeAt.same (fun _ => rfl) this

end ShrincsGolfCandidate.S2769.Machine.FtsSignP
