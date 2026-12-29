-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Decode one row at a time, consume the row displacement and prove the resulting digit sequence. Simplify the predecessor and the one-time row adjustment. Prove the reflected scan, the skipped zeros and the displacement to each predecessor.
import ShrincsGolfCandidate.Match.Machine.WotsDpMath
namespace ShrincsGolfCandidate.S2769.Machine.WDp
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.WotsCode ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
def halfSg : List (BitVec 32) := ((Survive.halfCode.set 23 0x00556e63#32).set 28 0x00556463#32).set 38 0xf60714e3#32
def halfProgram (vf : Bool) := if vf then Survive.halfCodeVf else halfSg
private def vfV := (Survive.halfCodeVf.drop 22).take 2
shrincs_block vfVs := symRun {} vfV 0x1000#64 30
private theorem vfVi : allPcIndep vfV = true := rfl
private def vfB := (Survive.halfCodeVf.drop 27).take 2
shrincs_block vfBs := symRun {} vfB 0x1000#64 30
private theorem vfBi : allPcIndep vfB = true := rfl
private def vfD := (Survive.halfCodeVf.drop 29).take 9
shrincs_block vfDs := symRun {} vfD 0x1000#64 30
private theorem vfDi : allPcIndep vfD = true := rfl
private def uhA : List (BitVec 32) := (halfSg.drop 0).take 17
private def uhZ : List (BitVec 32) := (halfSg.drop 17).take 1
private def uhSkip : List (BitVec 32) := (halfSg.drop 18).take 2
private def uhM : List (BitVec 32) := (halfSg.drop 20).take 2
private def uhV : List (BitVec 32) := (halfSg.drop 22).take 2
private def uhC : List (BitVec 32) := (halfSg.drop 24).take 3
private def uhB : List (BitVec 32) := (halfSg.drop 27).take 2
private def uhE : List (BitVec 32) := (halfSg.drop 29).take 1
private def uhD : List (BitVec 32) := (halfSg.drop 30).take 9
shrincs_block uhAs := symRun {} uhA 0x1000#64 30
shrincs_block uhZs := symRun {} uhZ 0x1000#64 30
shrincs_block uhSkips := symRun {} uhSkip 0x1000#64 30
shrincs_block uhMs := symRun {} uhM 0x1000#64 30
shrincs_block uhVs := symRun {} uhV 0x1000#64 30
shrincs_block uhCs := symRun {} uhC 0x1000#64 30
shrincs_block uhBs := symRun {} uhB 0x1000#64 30
shrincs_block uhEs := symRun {} uhE 0x1000#64 30
shrincs_block uhDs := symRun {} uhD 0x1000#64 30
private theorem uhAi : allPcIndep uhA = true := rfl
private theorem uhZi : allPcIndep uhZ = true := rfl
private theorem uhSkipi : allPcIndep uhSkip = true := rfl
private theorem uhMi : allPcIndep uhM = true := rfl
private theorem uhVi : allPcIndep uhV = true := rfl
private theorem uhCi : allPcIndep uhC = true := rfl
private theorem uhBi : allPcIndep uhB = true := rfl
private theorem uhEi : allPcIndep uhE = true := rfl
private theorem uhDi : allPcIndep uhD = true := rfl
private def rowD (a w c : Word) : Word :=
  (a + 18446744073709551615#64) * w - (if (0#64).ult c then 1 else 0)
private def rowBytes (d : Word) : Word :=
  (((d >>> 1) + 1#64) <<< 3) + ((0#64 - (d >>> 9)) &&& 1424#64)
section
variable {image : Image} {b : Word} {vf : Bool} (hc : CodeAt image b (halfProgram vf)) (s : MachineState)
include hc
private theorem uhA_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 0)) :
    ∃ t, Steps image s 17 20 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 17) ∧
    t.getReg .x11 = s.getReg .x11 - rowBytes (rowD (s.getReg .x14) (s.getReg .x31) (s.getReg .x30)) ∧
    t.getReg .x28 = s.getReg .x11 - rowBytes (rowD (s.getReg .x14) (s.getReg .x31) (s.getReg .x30)) ∧
    t.getReg .x16 = (s.getReg .x16 - rowBytes (rowD (s.getReg .x14) (s.getReg .x31) (s.getReg .x30))) ∧
    t.getReg .x12 = ((s.getReg .x16 - rowBytes (rowD (s.getReg .x14) (s.getReg .x31) (s.getReg .x30))) + ((rowD (s.getReg .x14) (s.getReg .x31) (s.getReg .x30)) <<< 3)) ∧
    t.getReg .x15 = ((s.getReg .x16 - rowBytes (rowD (s.getReg .x14) (s.getReg .x31) (s.getReg .x30))) + ((rowD (s.getReg .x14) (s.getReg .x31) (s.getReg .x30)) <<< 3)) + (s.getReg .x16 - rowBytes (rowD (s.getReg .x14) (s.getReg .x31) (s.getReg .x30))) ∧
    RegsPreserved [.x5, .x6, .x7, .x11, .x12, .x15, .x16, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uhAs uhAi (by cases vf <;> exact CodeAt.sub hc 0 17 (by decide)) s hpc
    (by simp [Result.obligs, uhAs.res, Oblig.all])
  exact ⟨_, h, bv_reloc_off b _ _ _ (by simp [uhAs.res, E.eval]),
    rfl, rfl, rfl, rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
private theorem uhZ_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 17)) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = (if (!((s.getReg .x12).ult (s.getReg .x11))) = true then
      b + BitVec.ofNat 64 (4 * 20) else b + BitVec.ofNat 64 (4 * 18)) ∧
    RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uhZs uhZi (by cases vf <;> exact CodeAt.sub hc 17 1 (by decide)) s hpc
    (by simp [Result.obligs, uhZs.res, Oblig.all])
  exact ⟨_, h, br_pc (x := 4108#64) (y := 4100#64) rfl (by decide) (by decide),
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
private theorem uhSkip_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 18)) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 17) ∧
    t.getReg .x11 = s.getReg .x11 - 8#64 ∧
    RegsPreserved [.x11] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uhSkips uhSkipi (by cases vf <;> exact CodeAt.sub hc 18 2 (by decide)) s hpc
    (by simp [Result.obligs, uhSkips.res, Oblig.all])
  exact ⟨_, h, bv_reloc_off b _ _ _ (by simp [uhSkips.res, E.eval]),
    sub_imm _ _ 18446744073709551608#64 (by decide), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
private theorem uhM_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 20)) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = (if (!((s.getReg .x15 - s.getReg .x11).ult (s.getReg .x11))) = true then
      b + BitVec.ofNat 64 (4 * 27) else b + BitVec.ofNat 64 (4 * 22)) ∧
    t.getReg .x5 = s.getReg .x15 - s.getReg .x11 ∧
    RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uhMs uhMi (by cases vf <;> exact CodeAt.sub hc 20 2 (by decide)) s hpc
    (by simp [Result.obligs, uhMs.res, Oblig.all])
  exact ⟨_, h, br_pc (x := 4124#64) (y := 4104#64) rfl (by decide) (by decide),
    rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
private theorem uhV_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 22)) (hv : accessValid (s.getReg .x5) 8 = true) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = (if (s.getReg .x10).ult (s.getMem (s.getReg .x5)) = true then
      b + BitVec.ofNat 64 (4 * (if vf then 29 else 30)) else b + BitVec.ofNat 64 (4 * 24)) ∧
    t.getReg .x5 = s.getMem (s.getReg .x5) ∧
    RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  cases vf
  · have h := symRun_reloc uhVs uhVi (CodeAt.sub hc 22 2 (by decide)) s hpc
      (by simpa [Result.obligs, uhVs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval] using hv)
    exact ⟨_, h, br_pc (x := 4128#64) (y := 4104#64) rfl (by decide) (by decide),
      rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · have h := symRun_reloc vfVs vfVi (CodeAt.sub hc 22 2 (by decide)) s hpc
      (by simpa [Result.obligs, vfVs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval] using hv)
    exact ⟨_, h, br_pc (x := 4124#64) (y := 4104#64) rfl (by decide) (by decide),
      rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
private theorem uhC_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 24)) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 20) ∧
    t.getReg .x10 = s.getReg .x10 - s.getReg .x5 ∧
    t.getReg .x11 = s.getReg .x11 - 8#64 ∧
    RegsPreserved [.x10, .x11] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uhCs uhCi (by cases vf <;> exact CodeAt.sub hc 24 3 (by decide)) s hpc
    (by simp [Result.obligs, uhCs.res, Oblig.all])
  exact ⟨_, h, bv_reloc_off b _ _ _ (by simp [uhCs.res, E.eval]),
    rfl, sub_imm _ _ 18446744073709551608#64 (by decide), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
private theorem uhB_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 27)) (hv : accessValid (s.getReg .x11) 8 = true) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = (if (s.getReg .x10).ult (s.getMem (s.getReg .x11)) = true then
      b + BitVec.ofNat 64 (4 * (if vf then 29 else 30)) else b + BitVec.ofNat 64 (4 * (if vf then 24 else 29))) ∧
    t.getReg .x5 = s.getMem (s.getReg .x11) ∧
    RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  cases vf
  · have h := symRun_reloc uhBs uhBi (CodeAt.sub hc 27 2 (by decide)) s hpc
      (by simpa [Result.obligs, uhBs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval] using hv)
    exact ⟨_, h, br_pc (x := 4108#64) (y := 4104#64) rfl (by decide) (by decide),
      rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · have h := symRun_reloc vfBs vfBi (CodeAt.sub hc 27 2 (by decide)) s hpc
      (by simpa [Result.obligs, vfBs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval] using hv)
    refine ⟨_, h, ?_,
      rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
    have hp := br_pc (b := b) (off := BitVec.ofNat 64 (4 * 27)) (x := 4084#64) (y := 4104#64)
      (dx := BitVec.ofNat 64 (4*24)) (dy := BitVec.ofNat 64 (4*29))
      (C := !(s.getReg .x10).ult (s.getMem (s.getReg .x11))) rfl (by decide) (by decide)
    refine hp.trans ?_
    cases (s.getReg .x10).ult (s.getMem (s.getReg .x11)) <;> rfl
private theorem uhE_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * (if vf then 24 else 29))) :
    ∃ t, Steps image s (if vf then 3 else 4) (if vf then 3 else 4) t ∧ t.pc = b + BitVec.ofNat 64 (4 * 20) ∧
    t.getReg .x10 = s.getReg .x10 - s.getReg .x5 ∧
    t.getReg .x11 = s.getReg .x11 - 8#64 ∧
    RegsPreserved [.x10, .x11] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  cases vf
  · have h1 := symRun_reloc uhEs uhEi (CodeAt.sub hc 29 1 (by decide)) s hpc
      (by simp [Result.obligs, uhEs.res, Oblig.all])
    obtain ⟨t, ht, pt, v10, v11, rt, mt⟩ := uhC_run hc
      (uhEs.res.st.toState s (uhEs.res.pc.eval s + ((b + BitVec.ofNat 64 (4 * 29)) - 0x1000#64)))
      (bv_reloc_off b (BitVec.ofNat 64 (4 * 29)) (uhEs.res.pc.eval s) (BitVec.ofNat 64 (4 * 24)) (by simp only [uhEs.res, E.eval]; decide))
    have rt' : RegsPreserved [.x10, .x11] s t :=
      (SymState.regsPreserved (clob := [.x10, .x11]) rfl s _).trans rt (fun r hr => hr) (fun r hr => hr)
    exact ⟨t, h1.trans ht, pt, v10, v11, rt', fun a => (mt a).trans (SymState.memEq_of_nil rfl s _ a)⟩
  · have h := symRun_reloc uhCs uhCi (CodeAt.sub hc 24 3 (by decide)) s hpc
      (by simp [Result.obligs, uhCs.res, Oblig.all])
    exact ⟨_, h, bv_reloc_off b _ _ _ (by simp [uhCs.res, E.eval]),
      rfl, sub_imm _ _ 18446744073709551608#64 (by decide), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
private theorem uhD_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * (if vf then 29 else 30))) (hv : accessValid (s.getReg .x13) 8 = true) : ∃ t, Steps image s 9 9 t ∧
    t.pc = (if (s.getReg .x14 - 1#64 != 0#64) = true then b + BitVec.ofNat 64 (4 * 0) else b + BitVec.ofNat 64 (4 * (if vf then 38 else 39))) ∧
    t.getReg .x13 = s.getReg .x13 + 8#64 ∧ t.getReg .x14 = s.getReg .x14 - 1#64 ∧
    t.getReg .x11 = s.getReg .x11 - s.getReg .x30 ∧ t.getReg .x16 = s.getReg .x16 - s.getReg .x30 ∧ t.getReg .x30 = 0#64 ∧
    RegsPreserved [.x6, .x11, .x13, .x14, .x16, .x30] s t ∧
    ∀ a, t.getMem a = if a = s.getReg .x13 then (s.getReg .x28 - s.getReg .x11) >>> 3 else s.getMem a := by
  cases vf
  · have h := symRun_reloc uhDs uhDi (CodeAt.sub hc 30 9 (by decide)) s hpc
      (by simpa [Result.obligs, uhDs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval] using hv)
    refine ⟨_, h, ?_, rfl, ?_, rfl, rfl, rfl, SymState.regsPreserved rfl s _, fun a => ?_⟩
    · exact br_pc (x := 3976#64) (y := 4132#64) (congrArg (· != 0#64) (sub_imm (s.getReg .x14) 1#64 18446744073709551615#64 (by decide))) (by decide) (by decide)
    · exact sub_imm _ _ 18446744073709551615#64 (by decide)
    · simp only [SymState.toState_getMem, uhDs.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]
      rfl
  · have h := symRun_reloc vfDs vfDi (CodeAt.sub hc 29 9 (by decide)) s hpc
      (by simpa [Result.obligs, vfDs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval] using hv)
    refine ⟨_, h, ?_, rfl, ?_, rfl, rfl, rfl, SymState.regsPreserved rfl s _, fun a => ?_⟩
    · exact br_pc (x := 3980#64) (y := 4132#64) (congrArg (· != 0#64) (sub_imm (s.getReg .x14) 1#64 18446744073709551615#64 (by decide))) (by decide) (by decide)
    · exact sub_imm _ _ 18446744073709551615#64 (by decide)
    · simp only [SymState.toState_getMem, vfDs.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]
      rfl
end
open Survive (dpDegree dpSpan dpStart)
def Shape (w plain tbl : Nat) : Prop :=
  (w = 43 ∨ w = 54) ∧
    ((w = 43 ∧ plain = 9 ∧ tbl = Survive.RO_DP_43_CUT2) ∨
      (10 ≤ plain ∧ tbl ≠ Survive.RO_DP_43_CUT2))
private theorem row_arith {w plain tbl k : Nat} (shape : Shape w plain tbl) (hk : k ≤ 10) :
    let d := rowD (BitVec.ofNat 64 (k+1)) (BitVec.ofNat 64 (w-1))
      (BitVec.ofNat 64 (slide tbl k))
    rowBytes d = BitVec.ofNat 64 (8 * dpSpan w plain k) ∧
    (d <<< 3) = BitVec.ofNat 64 (8 * dpDegree w plain k) := by
  rcases shape with ⟨hw, ⟨rfl,rfl,rfl⟩ | ⟨hp,ht⟩⟩
  · interval_cases k <;> decide
  · have hs : slide tbl k = 0 := by simp [slide, Survive.dpSlide, ht]
    have hd : dpDegree w plain k = dpDegree w 10 k := by
      unfold dpDegree
      rw [show k-plain = 0 by omega, show k-10 = 0 by omega]
    have hl : dpSpan w plain k = dpSpan w 10 k := by unfold dpSpan; rw [hd]
    dsimp only
    rw [hs, hl, hd]
    rcases hw with rfl|rfl <;> interval_cases k <;> decide
private theorem addr_prev (w plain base k x : Nat) :
    BitVec.ofNat 64 (ent w plain base (k+1) x) - BitVec.ofNat 64 (8 * dpSpan w plain k) =
      BitVec.ofNat 64 (ent w plain base k x) := by
  rw [show ent w plain base (k+1) x = ent w plain base k x + 8 * dpSpan w plain k by
    unfold ent
    rw [dpStart]
    omega, BitVec.ofNat_add, BitVec.add_sub_cancel]
private theorem degree_le {w k : Nat} (plain : Nat) (hw : w ≤ 54) (hk : k ≤ 10) :
    dpDegree w plain k ≤ 530 := by
  have h := Nat.mul_le_mul hk (show w-1 ≤ 53 by omega)
  unfold dpDegree
  omega
private theorem ent_add (w plain base k x : Nat) :
    ent w plain base k 0 + 8*x = ent w plain base k x := by unfold ent; omega
private theorem col_prev {base w plain k sm d : Nat} (h : d+1 ≤ sm)
    (hb : ent w plain base k (sm-d) < 2^64) :
    BitVec.ofNat 64 (ent w plain base k (sm-d)) - 8#64 =
      BitVec.ofNat 64 (ent w plain base k (sm-(d+1))) := by
  rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_sub (by unfold ent; omega) hb]
  congr 1
  unfold ent; omega
private theorem read_column {image : Image} {b : Word} {vf : Bool} (hc : CodeAt image b (halfProgram vf))
    {tbl w plain n V k x : Nat} (hw' : 1 < w) (hw : w ≤ 54) (hk : k ≤ 10)
    (hkn : k < n) (hx : x ≤ V) (hd : x ≤ dpDegree w plain k) (hV : V ≤ 443)
    (ht8 : tbl % 8 = 0) (htb : tbl + 16704 ≤ 2 ^ 24)
    (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4*20))
    (tblAt : Table s tbl w plain n V)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 (ent w plain (page tbl k) k x))
    (h15 : s.getReg .x15 = BitVec.ofNat 64 (ent w plain (page tbl k) k (dpDegree w plain k)
      + ent w plain (page tbl k) k 0)) :
    ∃ t, Steps image s 4 4 t ∧
      (if (s.getReg .x10).ult (BitVec.ofNat 64 (count w plain k x)) = true then
        t.pc = b + BitVec.ofNat 64 (4 * (if vf then 29 else 30))
       else t.pc = b + BitVec.ofNat 64 (4*24) ∨ t.pc = b + BitVec.ofNat 64 (4 * (if vf then 24 else 29))) ∧
      t.getReg .x5 = BitVec.ofNat 64 (count w plain k x) ∧
      RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  let base := page tbl k
  let D := dpDegree w plain k
  let a := ent w plain base k
  have hb : base ≤ tbl := (page_bounds tbl k).1
  have ha : base % 8 = 0 := (page_bounds tbl k).2.1 ht8
  have hs := start_bound hw plain (show k ≤ 11 by omega)
  have hD : D ≤ 530 := degree_le plain hw hk
  change x ≤ D at hd
  change s.getReg .x11 = BitVec.ofNat 64 (a x) at h11
  change s.getReg .x15 = BitVec.ofNat 64 (a D + a 0) at h15
  have valid (j : Nat) (hj : j ≤ V) : accessValid (BitVec.ofNat 64 (a j)) 8 = true := by
    unfold a ent
    exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)
  have flip : s.getReg .x15 - s.getReg .x11 = BitVec.ofNat 64 (a (D-x)) := by
    rw [h15,h11,bv_ofNat_sub (by unfold a ent; omega) (by unfold a ent; omega)]
    congr 1
    unfold a ent; omega
  obtain ⟨u, su, pu, u5, ru, mu⟩ := uhM_run hc s hpc
  rw [flip] at u5
  rw [flip,h11,ofNat_ult (by unfold a ent; omega) (by unfold a ent; omega)] at pu
  by_cases lo : 2*x ≤ D
  · have e : ¬a (D-x) < a x := by unfold a ent; omega
    rw [decide_eq_false e] at pu
    obtain ⟨t, st, pt, t5, rt, mt⟩ := uhB_run hc u (by simpa using pu)
      (by rw [ru .x11 (by decide), h11]; exact valid _ hx)
    have load : u.getMem (u.getReg .x11) = BitVec.ofNat 64 (count w plain k x) := by
      rw [mu, ru .x11 (by decide), h11]
      exact tblAt k hkn.le x hx (.inr lo)
    rw [load, ru .x10 (by decide)] at pt
    rw [load] at t5
    refine ⟨t, su.trans st, ?_, t5, ru.trans rt (by decide) (by decide),
      fun z => (mt z).trans (mu z)⟩
    split at pt <;> rename_i hlt <;> simp only [hlt, ↓reduceIte]
    · exact pt
    · exact Or.inr pt
  · have e : a (D-x) < a x := by unfold a ent; omega
    rw [decide_eq_true e] at pu
    obtain ⟨t, st, pt, t5, rt, mt⟩ := uhV_run hc u (by simpa using pu)
      (by rw [u5]; exact valid _ (by omega))
    have load : u.getMem (u.getReg .x5) = BitVec.ofNat 64 (count w plain k x) := by
      rw [mu, u5, count_reflect hw' plain k x hd]
      exact tblAt k hkn.le (D-x) (by omega) (.inr (by change 2*(D-x) ≤ D; omega))
    rw [load, ru .x10 (by decide)] at pt
    rw [load] at t5
    refine ⟨t, su.trans st, ?_, t5, ru.trans rt (by decide) (by decide),
      fun z => (mt z).trans (mu z)⟩
    split at pt <;> rename_i hlt <;> simp only [hlt, ↓reduceIte]
    · exact pt
    · exact Or.inl pt
private theorem failed_column {image : Image} {b : Word} {vf : Bool} (hc : CodeAt image b (halfProgram vf))
    (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4*24) ∨ s.pc = b + BitVec.ofNat 64 (4 * (if vf then 24 else 29))) :
    ∃ t j, j ≤ (if vf then 3 else 4) ∧ Steps image s j j t ∧ t.pc = b + BitVec.ofNat 64 (4*20) ∧
      t.getReg .x10 = s.getReg .x10 - s.getReg .x5 ∧ t.getReg .x11 = s.getReg .x11 - 8#64 ∧
      RegsPreserved [.x10, .x11] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  rcases hpc with h | h
  · obtain ⟨t, ht, pt, v10, v11, rt, mt⟩ := uhC_run hc s h
    exact ⟨t, 3, by cases vf <;> decide, ht, pt, v10, v11, rt, mt⟩
  · obtain ⟨t, ht, pt, v10, v11, rt, mt⟩ := uhE_run hc s h
    exact ⟨t, _, le_rfl, ht, pt, v10, v11, rt, mt⟩
private theorem scan_run {image : Image} {b : Word} {vf : Bool} (hc : CodeAt image b (halfProgram vf))
    {tbl w plain n V k sm : Nat} (hw' : 1 < w) (hw : w ≤ 54) (hk : k ≤ 10) (hkn : k < n)
    (hsm : sm ≤ V) (hV : V ≤ 443) (ht8 : tbl % 8 = 0) (htb : tbl + 16704 ≤ 2 ^ 24) :
    ∀ (fuel d r : Nat) (s : MachineState), s.pc = b + BitVec.ofNat 64 (4 * 20) →
    Table s tbl w plain n V → r < ∑ j ∈ Finset.range fuel, dc w plain k sm (d + j) → r < 2 ^ 64 →
    s.getReg .x10 = BitVec.ofNat 64 r →
    s.getReg .x11 = BitVec.ofNat 64 (ent w plain (page tbl k) k (sm - d)) →
    s.getReg .x15 = BitVec.ofNat 64 (ent w plain (page tbl k) k (dpDegree w plain k)
      + ent w plain (page tbl k) k 0) → sm-d ≤ dpDegree w plain k →
    let x := find (dc w plain k sm) fuel d r
    ∃ t j, j ≤ (if vf then 7 else 8) * (x.1 - d) + 4 ∧ Steps image s j j t ∧
      t.pc = b + BitVec.ofNat 64 (4 * (if vf then 29 else 30)) ∧ t.getReg .x10 = BitVec.ofNat 64 x.2 ∧
      t.getReg .x11 = BitVec.ofNat 64 (ent w plain (page tbl k) k (sm - x.1)) ∧
      RegsPreserved [.x5, .x10, .x11] s t ∧ ∀ a, t.getMem a = s.getMem a
  | 0, _, _, _, _, _, hr, _, _, _, _, _ => by simp at hr
  | fuel+1,d,r,s,hpc,hdp,hr,hr64,h10,h11,h15,hs => by
    have hd := dc_le hr
    have hp0 := (page_bounds tbl k).1
    have hb := start_bound hw plain (show k ≤ 11 by omega)
    obtain ⟨t1,s1,p1,v1,r1,m1⟩ :=
      read_column hc hw' hw hk hkn (Nat.sub_le sm d |>.trans hsm) hs hV ht8 htb s hpc hdp h11 h15
    have hmem : count w plain k (sm-d) = dc w plain k sm d := by rw [dc, if_pos hd]
    have hlt : dc w plain k sm d < 2 ^ 64 := by rw [← hmem]; exact count_lt64 hw (by omega) plain _
    rw [hmem, h10, BitVec.ult, bv_ofNat_toNat_of_lt hr64, bv_ofNat_toNat_of_lt hlt] at p1
    rw [hmem] at v1
    simp only [decide_eq_true_eq] at p1
    dsimp only
    rw [find]
    by_cases hit : r < dc w plain k sm d
    · rw [if_pos hit] at p1 ⊢
      exact ⟨t1, 4, by omega, s1, p1, (r1 _ (by decide)).trans h10,
        (r1 _ (by decide)).trans h11, r1.mono (by decide), m1⟩
    · rw [if_neg hit] at p1 ⊢
      have hr' := sum_shift hr hit
      have hd' := dc_le hr'
      obtain ⟨t2,k2,hk2,s2,p2,v10,v11,r2,m2⟩ := failed_column hc t1 p1
      have hf := find_spec (dc w plain k sm) fuel (d + 1) _ hr'
      obtain ⟨t3,k3,hk3,s3,p3,w10,w11,r3,m3⟩ := scan_run hc hw' hw hk hkn hsm hV ht8 htb
        fuel (d+1) (r - dc w plain k sm d) t2 p2
        (fun i hi x hx => by rw [m2, m1]; exact hdp i hi x hx) hr' (by omega)
        (by rw [v10, r1 .x10 (by decide), h10, v1, bv_ofNat_sub (by omega) hr64])
        (by rw [v11, r1 .x11 (by decide), h11, col_prev hd' (by unfold ent; omega)])
        (by rw [r2 .x15 (by decide), r1 .x15 (by decide), h15]) (by omega)
      have hdx : d + 1 ≤ (find (dc w plain k sm) fuel (d + 1) (r - dc w plain k sm d)).1 := hf.1
      refine ⟨t3, _, by cases vf <;> simp at hk2 hk3 ⊢ <;> omega, (s1.trans s2).trans s3, p3, w10, w11,
        ?_, fun a => by rw [m3, m2, m1]⟩
      exact ((r1.trans r2 (c := [.x5, .x10, .x11]) (by decide) (by decide)).trans r3 (by decide) (by decide))
private theorem enter_run {image : Image} {b : Word} {vf : Bool} (hc : CodeAt image b (halfProgram vf))
    {tbl w plain n V k sm : Nat} (hw' : 1 < w) (hw : w ≤ 54) (hk : k ≤ 10) (hkn : k < n)
    (hsm : sm ≤ V) (hV : V ≤ 443) (ht8 : tbl % 8 = 0) (htb : tbl + 16704 ≤ 2 ^ 24) :
    ∀ (fuel d r : Nat) (s : MachineState), s.pc = b + BitVec.ofNat 64 (4 * 17) →
    Table s tbl w plain n V → r < ∑ j ∈ Finset.range fuel, dc w plain k sm (d + j) → r < 2 ^ 64 →
    s.getReg .x10 = BitVec.ofNat 64 r →
    s.getReg .x11 = BitVec.ofNat 64 (ent w plain (page tbl k) k (sm - d)) →
    s.getReg .x12 = BitVec.ofNat 64 (ent w plain (page tbl k) k (dpDegree w plain k)) →
    s.getReg .x15 = BitVec.ofNat 64 (ent w plain (page tbl k) k (dpDegree w plain k)
      + ent w plain (page tbl k) k 0) →
    let x := find (dc w plain k sm) fuel d r
    ∃ t j, j ≤ (if vf then 7 else 8) * (x.1 - d) + 5 ∧ Steps image s j j t ∧
      t.pc = b + BitVec.ofNat 64 (4 * (if vf then 29 else 30)) ∧ t.getReg .x10 = BitVec.ofNat 64 x.2 ∧
      t.getReg .x11 = BitVec.ofNat 64 (ent w plain (page tbl k) k (sm - x.1)) ∧
      RegsPreserved [.x5, .x10, .x11] s t ∧ ∀ a, t.getMem a = s.getMem a
  | 0, _, _, _, _, _, hr, _, _, _, _, _ => by simp at hr
  | fuel+1,d,r,s,hpc,hdp,hr,hr64,h10,h11,h12,h15 => by
    have hd := dc_le hr
    have hp0 := (page_bounds tbl k).1
    have hb := start_bound hw plain (show k ≤ 11 by omega)
    have hD := degree_le plain hw hk
    obtain ⟨u, su, pu, ru, mu⟩ := uhZ_run hc s hpc
    rw [h12,h11,ofNat_ult (by unfold ent; omega) (by unfold ent; omega)] at pu
    by_cases inside : sm-d ≤ dpDegree w plain k
    · rw [decide_eq_false (by unfold ent; omega)] at pu
      obtain ⟨t, kt, hkt, st, pt, t10, t11, rt, mt⟩ := scan_run hc hw' hw hk hkn hsm hV ht8 htb
        (fuel+1) d r u (by simpa using pu) (fun i hi x hx => by rw [mu]; exact hdp i hi x hx)
        hr hr64 ((ru _ (by decide)).trans h10) ((ru _ (by decide)).trans h11)
        ((ru _ (by decide)).trans h15) inside
      exact ⟨t, _, by omega, su.trans st, pt, t10, t11, ru.trans rt (by decide) (by decide),
        fun a => (mt a).trans (mu a)⟩
    · rw [decide_eq_true (by unfold ent; omega)] at pu
      have hz : dc w plain k sm d = 0 := by
        rw [dc, if_pos hd, count_outside hw' plain k _ (by omega)]
      have miss : ¬r < dc w plain k sm d := by omega
      have hr' := sum_shift hr miss
      have hd' := dc_le hr'
      have hf := find_spec (dc w plain k sm) fuel (d+1) _ hr'
      obtain ⟨v, sv, pv, v11, rv, mv⟩ := uhSkip_run hc u (by simpa using pu)
      obtain ⟨t, j, hj, st, pt, t10, t11, rt, mt⟩ := enter_run hc hw' hw hk hkn hsm hV ht8 htb
        fuel (d+1) (r-dc w plain k sm d) v pv
        (fun i hi x hx => by rw [mv,mu]; exact hdp i hi x hx) hr' (by omega)
        (by rw [rv .x10 (by decide), ru .x10 (by decide), h10, hz, Nat.sub_zero])
        (by rw [v11, ru .x11 (by decide), h11, col_prev hd' (by unfold ent; omega)])
        (by rw [rv .x12 (by decide), ru .x12 (by decide), h12])
        (by rw [rv .x15 (by decide), ru .x15 (by decide), h15])
      dsimp only
      rw [find, if_neg miss]
      refine ⟨t, _, by cases vf <;> simp at hj ⊢ <;> omega, (su.trans sv).trans st, pt, t10, t11, ?_,
        fun a => by rw [mt, mv, mu]⟩
      exact ((ru.trans rv (c := [.x5,.x10,.x11]) (by decide) (by decide)).trans rt (by decide) (by decide))
def halfClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x30]
theorem digits_run {image : Image} {b : Word} {vf : Bool} (hc : CodeAt image b (halfProgram vf)) {tbl w plain n V : Nat} (hw : w ≤ 54)
    (shape : Shape w plain tbl) (hn : n ≤ 11) (hV : V ≤ 443) (ht8 : tbl % 8 = 0) (htb : tbl + 16704 ≤ 2 ^ 24) (htl : 0x10000 ≤ tbl) : ∀ (k sm r p : Nat) (s : MachineState), s.pc = b + BitVec.ofNat 64 (4 * 0) →
    k ≤ 10 → k < n → sm ≤ V → Table s tbl w plain n V → r < count w plain (k + 1) sm → p % 8 = 0 → p + 8 * (k + 1) ≤ 0x10000 → s.getReg .x31 = BitVec.ofNat 64 (w-1) → s.getReg .x30 = BitVec.ofNat 64 (slide tbl k) →
    s.getReg .x10 = BitVec.ofNat 64 r → s.getReg .x11 = BitVec.ofNat 64 (ent w plain (page tbl k) (k + 1) sm) → s.getReg .x13 = BitVec.ofNat 64 p →
    s.getReg .x14 = BitVec.ofNat 64 (k + 1) →
      s.getReg .x16 = BitVec.ofNat 64 (ent w plain (page tbl k) (k+1) 0) →
    ∃ t j, j ≤ 31 * (k + 1) + (if vf then 7 else 8) * sm ∧ Steps image s j (j + 3*(k+1)) t ∧ t.pc = b + BitVec.ofNat 64 (4 * (if vf then 38 else 39)) ∧
      t.getReg .x13 = BitVec.ofNat 64 (p + 8 * (k + 1)) ∧ t.getReg .x30 = 0#64 ∧ RegsPreserved halfClob s t ∧ MemEqOutside [(p, p + 8 * (k + 1))] s t ∧
      ∀ i < k + 1, t.getMem (BitVec.ofNat 64 (p + 8 * i)) = BitVec.ofNat 64 ((digits w plain (k + 1) sm r).getD i 0) := by
  intro k
  have key : ∀ (k sm r p : Nat) (s : MachineState), s.pc = b + BitVec.ofNat 64 (4 * 0) →
      k ≤ 10 → k < n → sm ≤ V → Table s tbl w plain n V → r < count w plain (k + 1) sm → p % 8 = 0 → p + 8 * (k + 1) ≤ 0x10000 → s.getReg .x31 = BitVec.ofNat 64 (w-1) → s.getReg .x30 = BitVec.ofNat 64 (slide tbl k) →
      s.getReg .x10 = BitVec.ofNat 64 r → s.getReg .x11 = BitVec.ofNat 64 (ent w plain (page tbl k) (k + 1) sm) → s.getReg .x13 = BitVec.ofNat 64 p →
      s.getReg .x14 = BitVec.ofNat 64 (k + 1) →
      s.getReg .x16 = BitVec.ofNat 64 (ent w plain (page tbl k) (k+1) 0) →
      let x := choice w plain k sm r
      x.1 ≤ sm ∧ x.2 < count w plain k (sm - x.1) ∧ ∃ t j, j ≤ 31 + (if vf then 7 else 8) * x.1 ∧ Steps image s j (j+3) t ∧
        t.pc = (if k = 0 then b + BitVec.ofNat 64 (4 * (if vf then 38 else 39)) else b + BitVec.ofNat 64 (4 * 0)) ∧ t.getReg .x10 = BitVec.ofNat 64 x.2 ∧
        t.getReg .x11 = BitVec.ofNat 64 (ent w plain (page tbl (k-1)) k (sm - x.1)) ∧ t.getReg .x13 = BitVec.ofNat 64 (p + 8) ∧ t.getReg .x14 = BitVec.ofNat 64 k ∧ t.getReg .x30 = 0#64 ∧
        t.getReg .x16 = BitVec.ofNat 64 (ent w plain (page tbl (k-1)) k 0) ∧
        RegsPreserved halfClob s t ∧ ∀ a, t.getMem a = if a = BitVec.ofNat 64 p then BitVec.ofNat 64 x.1 else s.getMem a := by
    intro k sm r p s hpc hk hkn hsm hdp hr hp hpe h7 h30 h10 h11 h13 h14 h16 x
    have hp0 := (page_bounds tbl k).1
    have hs := start_bound hw plain (show k ≤ 11 by omega)
    have hw' : 1 < w := by have := shape.1; omega
    have hxe : x = find (dc w plain k sm) (widthAt w plain k) 0 r := rfl
    have hr' : r < ∑ j ∈ Finset.range (widthAt w plain k), dc w plain k sm (0 + j) := by simpa only [Nat.zero_add, count_succ] using hr
    obtain ⟨-, -, f3, -⟩ := find_spec _ _ _ _ hr'
    rw [← hxe] at f3
    have hx1 : x.1 ≤ sm := by by_contra h; rw [dc, if_neg h] at f3; omega
    rw [dc, if_pos hx1] at f3
    obtain ⟨t1,s1,p1,a11,a28,a16,a12,a15,r1,m1⟩ := uhA_run hc s hpc
    obtain ⟨ud,ue⟩ := row_arith shape hk
    rw [h14, h7, h30, ud, h11, addr_prev] at a11 a28
    rw [h14, h7, h30, ud, h16, addr_prev] at a16
    rw [h14, h7, h30, ud, ue, h16, addr_prev, ofNat_add, ent_add] at a12 a15
    rw [ofNat_add] at a15
    obtain ⟨t2,j2,hj2,s2,p2,b10,b11,r2,m2⟩ :=
      enter_run hc hw' hw hk hkn hsm hV ht8 htb (widthAt w plain k) 0 r t1 p1
        (fun i hi y hy => by rw [m1]; exact hdp i hi y hy) hr'
        (hr.trans (count_lt64 hw (by omega) plain _)) ((r1 _ (by decide)).trans h10) a11 a12 a15
    rw [← hxe] at hj2 b10 b11
    obtain ⟨t3, s3, p3, c13, c14, c11, c16, c30, r3, m3⟩ := uhD_run hc t2 p2 (by
      rw [r2 .x13 (by decide), r1 .x13 (by decide), h13]; exact valid8 hp (by unfold MEMORY_BYTES; omega))
    rw [r2 .x14 (by decide), r1 .x14 (by decide), h14, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_sub (by omega) (by omega), Nat.add_sub_cancel] at c14 p3
    rw [r2 .x13 (by decide), r1 .x13 (by decide), h13] at c13 m3
    have he : ent w plain (page tbl k) k (sm - x.1) =
        ent w plain (page tbl (k-1)) k (sm - x.1) + slide tbl k := by
      rw [page_step tbl k]; unfold ent; omega
    rw [b11, r2 .x30 (by decide), r1 .x30 (by decide), h30, he, BitVec.ofNat_add,
        BitVec.add_sub_cancel] at c11
    have he0 : ent w plain (page tbl k) k 0 =
        ent w plain (page tbl (k-1)) k 0 + slide tbl k := by
      rw [page_step tbl k]; unfold ent; omega
    rw [r2 .x16 (by decide), a16, r2 .x30 (by decide), r1 .x30 (by decide), h30,
        he0, BitVec.ofNat_add, BitVec.add_sub_cancel] at c16
    refine ⟨hx1, f3, t3, 17+j2+9, by cases vf <;> simp at hj2 ⊢ <;> omega, ((s1.trans s2).trans s3).of_eq rfl (by omega), ?_, (r3 _ (by decide)).trans b10, c11,
      c13.trans (ofNat_add p 8), c14, c30, c16, (r1.trans r2 (c := halfClob) (by decide) (by decide)).trans r3 (by decide) (by decide), fun a => ?_⟩
    · rw [p3]
      by_cases h0 : k = 0
      · subst h0; rfl
      · rw [if_neg h0, if_pos (bne_iff_ne.2 (ofNat_ne (b := 0) (by omega) (by omega) h0))]
    · rw [m3, m2, m1]
      congr 1
      rw [r2 .x28 (by decide), a28, b11, bv_ofNat_sub (by unfold ent; omega) (by unfold ent; omega)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by unfold ent; omega), bv_ofNat_toNat_of_lt (by omega)]
      unfold ent; omega
  induction k with
  | zero =>
    intro sm r p s hpc hk hkn hsm hdp hr hp hpe h7 h30 h10 h11 h13 h14 h16
    obtain ⟨h1, h2, t, j1, hj1, s1, p1, -, -, c13, -, c30, -, r1, m1⟩ := key 0 sm r p s hpc hk hkn hsm hdp hr hp hpe h7 h30 h10 h11 h13 h14 h16
    generalize hx : choice w plain 0 sm r = x at *
    have hsx : sm = x.1 := by
      simp only [count, Nat.zero_sub, cntCut, cntW] at h2
      split_ifs at h2 <;> omega
    refine ⟨t, j1, by cases vf <;> simp at hj1 ⊢ <;> omega, s1.of_eq rfl (by omega), p1, c13, c30, r1, fun a ha => ?_, fun i hi => ?_⟩
    · rw [m1, if_neg]
      rintro rfl
      have := ha _ List.mem_cons_self
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
    · obtain rfl : i = 0 := by omega
      rw [Nat.mul_zero, Nat.add_zero, m1, if_pos rfl, digits_succ, hx]; rfl
  | succ k ih =>
    intro sm r p s hpc hk hkn hsm hdp hr hp hpe h7 h30 h10 h11 h13 h14 h16
    obtain ⟨h1, h2, t, j1, hj1, s1, p1, c10, c11, c13, c14, c30, c16, r1, m1⟩ := key (k + 1) sm r p s hpc hk hkn hsm hdp hr hp hpe h7 h30 h10 h11 h13 h14 h16
    generalize hx : choice w plain (k + 1) sm r = x at *
    obtain ⟨u, j2, hj2, s2, p2, d13, d30, r2, m2, dg⟩ := ih (sm - x.1) x.2 (p + 8) t p1 (by omega) (by omega) (by omega)
      (fun i hi y hy => by
        have hpi := (page_bounds tbl i).1
        have hsi := start_bound hw plain (show i ≤ 11 by omega)
        have hpl := (page_bounds tbl i).2.2 htl
        unfold ent
        rw [m1, if_neg (ofNat_ne (by omega) (by omega) (by omega))]; exact hdp i hi y hy) h2 (by omega) (by omega)
      ((r1 _ (by decide)).trans h7)
      (by rw [c30, slide, if_neg (by omega)]) c10 c11 c13 c14 c16
    refine ⟨u, j1+j2, by cases vf <;> simp at hj1 hj2 ⊢ <;> omega, (s1.trans s2).of_eq rfl (by omega), p2, d13.trans (by congr 1; omega), d30, r1.trans r2 (fun _ h => h) (fun _ h => h), fun a ha => ?_, fun i hi => ?_⟩
    · have := ha _ List.mem_cons_self
      simp only at this
      rw [m2 a (fun q hq => by rw [List.mem_singleton.1 hq]; simp only; omega), m1, if_neg]
      rintro rfl
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
    · rw [digits_succ, hx]
      rcases i with _ | i
      · rw [Nat.mul_zero, Nat.add_zero, m2 _ (fun q hq => by rw [List.mem_singleton.1 hq, bv_ofNat_toNat_of_lt (by omega)]; simp only; omega), m1, if_pos rfl]; rfl
      · rw [show p + 8 * (i + 1) = p + 8 + 8 * i by omega, dg i (by omega)]; rfl
theorem half_run {image : Image} {b : Word} {vf : Bool} (hc : CodeAt image b (halfProgram vf)) {tbl w plain n V : Nat} (hw : w ≤ 54)
    (shape : Shape w plain tbl) (hn : n ≤ 11) (hV : V ≤ 443) (ht8 : tbl % 8 = 0) (htb : tbl + 16704 ≤ 2 ^ 24) (htl : 0x10000 ≤ tbl) (k sm r p : Nat) (s : MachineState) (hpc : s.pc = b)
    (hk : 0 < k) (hk' : k ≤ 11) (hkn : k ≤ n) (hsm : sm ≤ V) (hdp : Table s tbl w plain n V) (hr : r < count w plain k sm) (hp : p % 8 = 0) (hpe : p + 8 * k ≤ 0x10000)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 r) (h11 : s.getReg .x11 = BitVec.ofNat 64 (ent w plain tbl k sm)) (h13 : s.getReg .x13 = BitVec.ofNat 64 p)
    (h14 : s.getReg .x14 = BitVec.ofNat 64 k)
    (h16 : s.getReg .x16 = BitVec.ofNat 64 (ent w plain tbl k 0))
    (hpge : page tbl (k-1) = tbl)
    (h30 : s.getReg .x30 = BitVec.ofNat 64 (slide tbl (k-1)))
    (h31 : s.getReg .x31 = BitVec.ofNat 64 (w-1)) :
    ∃ t j, j ≤ 31 * k + (if vf then 7 else 8) * sm + 1 ∧ Steps image s j (j+3*k) t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x13 = BitVec.ofNat 64 (p + 8 * k) ∧ t.getReg .x30 = 0#64 ∧ RegsPreserved halfClob s t ∧ MemEqOutside [(p, p + 8 * k)] s t ∧
      ∀ i < k, t.getMem (BitVec.ofNat 64 (p + 8 * i)) = BitVec.ofNat 64 ((digits w plain k sm r).getD i 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.succ_sub_one] at hpge h30
  obtain ⟨t2, j2, hj2, s2, p2, b13, b30, r2, m2, dg⟩ := digits_run hc hw shape hn hV ht8 htb htl k sm r p s
    (by rw [hpc]; exact (BitVec.add_zero b).symm) (by omega) (by omega) hsm hdp hr hp hpe h31 h30
    h10 (by rw [hpge]; exact h11) h13 h14 (by rw [hpge]; exact h16)
  have s3 := Steps.of_ret hc (if vf then 38 else 39) (by cases vf <;> rfl) t2 p2
  refine ⟨_, j2+1, by omega, (s2.trans s3).of_eq rfl (by omega), ?_, MachineState.getReg_setPC.trans b13,
    MachineState.getReg_setPC.trans b30, fun r h => MachineState.getReg_setPC.trans (r2 r h),
    fun a ha => m2 a ha, dg⟩
  change t2.getReg .x1 &&& ~~~1#64 = _
  rw [r2 .x1 (by decide)]
end ShrincsGolfCandidate.S2769.Machine.WDp
