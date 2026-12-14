import ShrincsGolfCandidate.Match.Machine.HtVerPath
import ShrincsGolfCandidate.Match.Machine.PkWords

namespace ShrincsGolfCandidate.S2769.Machine.HtVer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
abbrev joinClob : List Reg := [.x6,.x7,.x10,.x11,.x12,.x17]
abbrev jp (i : Nat) := if i < 5 then PC_vf_join + BitVec.ofNat 64 (4 * i) else PC_vf_tail + BitVec.ofNat 64 (4 * (i - 5))
def js (i n : Nat) := (CODE_vf_join.drop i).take n

theorem jstep {r : Result} {i n : Nat} (hr : symRun ⟨true⟩ (js i n) (jp i) 60 = some r)
    (h : (i = 0 ∧ n = 3) ∨ (i = 3 ∧ n = 2) ∨ (i = 5 ∧ n = 28)) (s : MachineState) (hpc : s.pc = jp i) (ho : r.obligs s) :
    Steps verifyImage s r.steps r.cycles (r.toState s) :=
by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact symRun_sound hr (CodeAt.sub codeAt_vf_join 0 3 (by decide)) s hpc ho
  · exact symRun_sound hr (CodeAt.sub codeAt_vf_join 3 2 (by decide)) s hpc ho
  · exact symRun_sound hr codeAt_vf_tail s hpc ho

shrincs_block j0 := symRun ⟨true⟩ (js 0 3) (jp 0) 60
shrincs_block j3 := symRun ⟨true⟩ (js 3 2) (jp 3) 60
shrincs_block j5 := symRun ⟨true⟩ (js 5 28) (jp 5) 60
shrincs_block j176 := symRun ⟨true⟩ (sl 171 1) (pcv 171) 60
shrincs_block j177 := symRun ⟨true⟩ (sl 172 4) (pcv 172) 60

theorem join_top (s : MachineState) (x : Node) (u : Nat) (hx : nodeHiBit x = 0)
    (hpc : s.pc = jp 5) (h5 : s.getReg .x5 = BitVec.ofNat 64 (mnodeA 36))
    (h20 : s.getReg .x20 = nodeLo0 x) (h21 : s.getReg .x21 = nodeLo1 x)
    (ht : TopSlot s u) (hu : u * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX) :
    let t := j5.res.toState s
    let y := topJoin (pkSumIn s) u x
    Steps verifyImage s 28 52 t ∧ t.pc = pcv 176 ∧ t.getReg .x6 = nodeLo0 y ∧
      t.getReg .x7 = nodeLo1 y ∧ nodeHiBit y = 0 := by
  intro t y
  have st := jstep j5 (by decide) s hpc (by
    simp only [Result.obligs, j5.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5]; decide)
  let r := (pkSumIn s % 5 + 5 - x.toNat / 2^19 % 5) % 5
  have h := Pk.join_limbs u r ((topSlot_range u).mp hu) (Nat.mod_lt _ (by decide)) x
  have e : s.getMem (BitVec.ofNat 64 (mnodeA 36) + 8#64) = BitVec.ofNat 64 (u * 2^19 / 2^64) := ht.hi
  have d : s.getMem (BitVec.ofNat 64 (mnodeA 36)) = BitVec.ofNat 64 (u * 2^19) := ht.lo
  have m := Pk.missing (s.getMem 32#64) (s.getMem 40#64) x hx
  change _ = BitVec.ofNat 64 (r * 2^19) at m
  unfold Pk.curRem Pk.rem5 at m
  refine ⟨st, rfl, ?_, ?_, h.2.2⟩
  · refine Eq.trans ?_ h.1
    simp only [t, Result.toState_getReg, j5.res, RegFile.get, E.eval, BinOp.eval, h5, h20, h21,
      BitVec.reduceToNat, Nat.reduceMod, BitVec.add_zero, d, e, m]
  · refine Eq.trans ?_ h.2.1
    simp only [t, Result.toState_getReg, j5.res, RegFile.get, E.eval, BinOp.eval, h5, h20, h21,
      BitVec.reduceToNat, Nat.reduceMod, BitVec.add_zero, d, e, m, Pk.carry]

theorem join_run {s : MachineState} {A : Nat} {cur sib : Node}
    (hpc : s.pc = pcv 171) (h5 : s.getReg .x5 = BitVec.ofNat 64 A)
    (h20 : s.getReg .x20 = nodeLo0 cur) (h21 : s.getReg .x21 = nodeLo1 cur)
    (hx : nodeHiBit cur = 0) (h8 : A % 8 = 0) (hA : A + 32 ≤ 0x1000000)
    (hs : Sib s A cur sib) :
    ∃ t n c, n ≤ 32 ∧ c ≤ (if A = mnodeA 36 then 56 else 10) ∧
      Steps verifyImage s n c t ∧ t.pc = pcv 176 ∧ t.getReg .x6 = nodeLo0 sib ∧
      t.getReg .x7 = nodeLo1 sib ∧ nodeHiBit sib = 0 ∧ RegsPreserved joinClob s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have idr : ∀ r ∈ joinClob, r ∈ joinClob := fun _ h => h
  have st := stp j176 (by decide) s hpc trivial
  have b := jstep j0 (by decide) (j176.res.toState s) rfl trivial
  let u := j0.res.toState (j176.res.toState s)
  have r0 : RegsPreserved joinClob s (j176.res.toState s) := SymState.regsPreserved rfl s _
  have ru : RegsPreserved joinClob s u := r0.trans (SymState.regsPreserved (clob := joinClob) rfl _ _) idr idr
  have mu : ∀ a, u.getMem a = s.getMem a := fun _ => rfl
  have u5 : u.getReg .x5 = BitVec.ofNat 64 A := h5
  have pc : u.pc = if A = mnodeA 36 then jp 5 else jp 3 := by
    change (if (13600#64 == s.getReg .x5) = true then jp 5 else jp 3) = _
    simp only [h5, beq_iff_eq]
    have eq : 13600#64 = BitVec.ofNat 64 A ↔ A = mnodeA 36 := by
      constructor
      · intro e
        have := congrArg BitVec.toNat e
        rw [bv_ofNat_toNat_of_lt (n := A) (by omega)] at this
        exact this.symm
      · rintro rfl; rfl
    simp only [eq]
  have su : Steps verifyImage s 4 4 u := st.trans b
  clear_value u
  unfold Sib at hs
  split_ifs at hs with ht
  · subst A
    rw [if_pos rfl] at pc ⊢
    obtain ⟨z, h, hz, rfl⟩ := hs
    have eq : pkSumIn u = pkSumIn s := by simp only [pkSumIn, mu]
    have top : TopSlot u z := ⟨(mu _).trans h.lo, (mu _).trans h.hi, (mu _).trans h.mask⟩
    obtain ⟨st', p, l, r, hi⟩ := join_top u cur z hx pc u5 ((ru _ (by decide)).trans h20)
      ((ru _ (by decide)).trans h21) top hz
    rw [eq] at l r hi
    exact ⟨_,_,_, by decide, by decide, su.trans st', p,l,r,hi,
      ru.trans (SymState.regsPreserved (clob := joinClob) rfl u _) idr idr,
      fun a => (SymState.memEq_of_nil rfl u _ a).trans (mu a)⟩
  · rw [if_neg ht] at pc ⊢
    have v0 := ofNat_valid (a := A) h8 (by omega)
    have v8 := ofNat_valid (a := A+8) (by omega) (by omega)
    have v24 := ofNat_valid (a := A+24) (by omega) (by omega)
    have s3 := jstep j3 (by decide) u pc (by simp [Result.obligs, j3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u5, v0])
    have e8 : BitVec.ofNat 64 A + 8#64 = BitVec.ofNat 64 (A+8) := bv_ofNat_add _ _
    have e24 : BitVec.ofNat 64 A + 24#64 = BitVec.ofNat 64 (A+24) := bv_ofNat_add _ _
    have s4 := stp j177 (by decide) (j3.res.toState u) rfl (by
      simp [Result.obligs, j177.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        Result.toState_getReg, j3.res, RegFile.get, u5, e8, e24, v8, v24])
    have r3 : RegsPreserved joinClob u (j3.res.toState u) := SymState.regsPreserved rfl u _
    have m3 : ∀ a, (j3.res.toState u).getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
    have t6 : (j3.res.toState u).getReg .x6 = s.getMem (BitVec.ofNat 64 A) := by
      simp only [Result.toState_getReg, j3.res, RegFile.get, E.eval, u5, mu]
    have t5 := (r3 .x5 (by decide)).trans u5
    have t20 := (r3 .x20 (by decide)).trans ((ru _ (by decide)).trans h20)
    generalize j3.res.toState u = v at *
    refine ⟨_,_,_, by decide, by decide, (su.trans s3).trans s4, rfl, ?_, ?_, hs.2.2,
      (ru.trans r3 idr idr).trans (SymState.regsPreserved (clob := joinClob) rfl _ _) idr idr,
      fun a => (SymState.memEq_of_nil rfl _ _ a).trans ((m3 a).trans (mu a))⟩
    · rw [← hs.1]
      simp only [Result.toState_getReg, j177.res, t5, t6, t20, RegFile.get, E.eval, BinOp.eval,
        e24, m3, mu]
    · rw [← hs.2.1]
      simp only [Result.toState_getReg, j177.res, t5, t6, t20, RegFile.get, E.eval, BinOp.eval, e8, m3, mu]

end ShrincsGolfCandidate.S2769.Machine.HtVer
