import ShrincsGolfCandidate.Match.Machine.SrChain

/-! The shared lookups take exactly as many steps as the direct lookups. For
the first one the link in x26 selects the root return. For the second the
root sets x11 to the link, below the entry area. In the loop x11 still holds
the right child address. Each aligned LWU reads the low half of a bucket. -/
namespace ShrincsGolfCandidate.S2769.Machine.Sr
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option Elab.async false

def loadedBucket (q : Bool) (x : Word) : Word := if q then x <<< 32 >>> 32 else x
def bucketLow (q : Bool) (x : Word) : Word := if q then x else x <<< 32 >>> 32
theorem bucket_eq (q : Bool) (x : Word) : bucketLow q (loadedBucket q x) = x <<< 32 >>> 32 := by
  cases q <;> rfl

variable {image : Image} {b : Word}

shrincs_block pair200 := symRun { noAlias := true } lookup200 (ad 0x1378#64 200) 32
shrincs_block pair208 := symRun { noAlias := true } lookup208 (ad 0x1378#64 208) 32
shrincs_block pair219 := symRun { noAlias := true } lookup219 (ad 0x1378#64 219) 32
shrincs_block pair229 := symRun { noAlias := true } lookup229 (ad 0x1378#64 229) 32
shrincs_block pair230 := symRun { noAlias := true } lookup230 (ad 0x1378#64 230) 32
shrincs_block pair313 := symRun { noAlias := true } lookup313 (ad 0x1378#64 313) 32
shrincs_block pair202 := symRun { noAlias := true } lookup202 (ad 0x1378#64 202) 32
shrincs_block pair325 := symRun { noAlias := true } lookup325 (ad 0x1378#64 325) 32
shrincs_block pair223 := symRun { noAlias := true } lookup223 (ad 0x1378#64 223) 32
shrincs_block pair338 := symRun { noAlias := true } lookup338 (ad 0x1378#64 338) 32

private theorem addEval (a b : Word) : BinOp.add.eval a b = a + b := rfl
private theorem andEval (a b : Word) : BinOp.and.eval a b = a &&& b := rfl
private theorem orEval (a b : Word) : BinOp.or.eval a b = a ||| b := rfl
private theorem shiftEval (x y : Word) : BinOp.sll.eval x y = x <<< (y.toNat % 64) := rfl
private theorem to1 : (1#64 : Word).toNat % 64 = 1 := rfl
private theorem to3 : (3#64 : Word).toNat % 64 = 3 := rfl

theorem shared_u200 (hc : SharedLookups image b) (s : MachineState) (hpc : s.pc = ad b 200) (h0 : Ok ((((s.getReg .x8) <<< 1) <<< ((s.getMem (s.getReg .x9 + 104#64)).toNat % 64)) + s.getMem (s.getReg .x9 + 120#64))) (h1 : Ok (s.getReg .x9 + 120#64)) (h2 : Ok (s.getReg .x9 + 104#64)) :
    ∃ t, Stp image b 9 209 [.x5, .x6, .x26, .x27] s t ∧
      t.getReg .x5 = (((s.getReg .x8) <<< 1) <<< ((s.getMem (s.getReg .x9 + 104#64)).toNat % 64)) + s.getMem (s.getReg .x9 + 120#64) ∧
      t.getReg .x6 = s.getMem (s.getReg .x9 + 120#64) ∧
      t.getReg .x26 = 0#64 ∧
      t.getReg .x27 = ((s.getMem ((((s.getReg .x8) <<< 1) <<< ((s.getMem (s.getReg .x9 + 104#64)).toNat % 64)) + s.getMem (s.getReg .x9 + 120#64))) <<< 32) >>> 32 ∧
      ∀ a, t.getMem a = s.getMem a := by
  obtain rfl := hc.base
  have a := symRun_safe_sound pair200 hc.at200 s hpc (by
    simp only [Result.obligsSafe, Result.toState_getReg, Result.toState_getMem, Result.toState_pc, SymState.toState_getMem, SymState.toState_pc, pair200.res, Oblig.allSafe, Oblig.holdsSafe, memEval, Addr.eval, E.eval, addEval, andEval, orEval, shiftEval, to1, to3, BitVec.add_zero, lookup_low]
    exact ⟨(lookup_ok h0).1, (lookup_ok h0).2, h1, h2⟩)
  let u := pair200.res.toState s
  have c := symRun_safe_sound pair208 hc.at208 u rfl trivial
  have f : RegsPreserved [.x5, .x6, .x26, .x27] s u := SymState.regsPreserved rfl s _
  have g : RegsPreserved [.x5, .x6, .x26, .x27] u (pair208.res.toState u) := SymState.regsPreserved rfl u _
  refine ⟨_, ⟨a.trans c, rfl, f.trans g (fun _ h => h) (fun _ h => h)⟩, rfl, rfl, rfl, ?_, fun _ => rfl⟩
  exact lookup_low _

theorem shared_u219 (hc : SharedLookups image b) (s : MachineState) (hpc : s.pc = ad b 219) (h0 : Ok (((s.getReg .x5 ||| 1#64) <<< ((s.getMem (s.getReg .x9 + 104#64)).toNat % 64)) + s.getMem (s.getReg .x9 + 120#64) + ((s.getMem (s.getReg .x10) &&& s.getReg .x31) <<< 3))) (h1 : Ok (s.getReg .x9 + 120#64)) (h2 : Ok (s.getReg .x9 + 104#64)) (h3 : Ok (s.getReg .x10)) :
    ∃ t, Stp image b 10 229 [.x5, .x6, .x30] s t ∧
      t.getReg .x5 = loadedBucket true (s.getMem (((s.getReg .x5 ||| 1#64) <<< ((s.getMem (s.getReg .x9 + 104#64)).toNat % 64)) + s.getMem (s.getReg .x9 + 120#64) + ((s.getMem (s.getReg .x10) &&& s.getReg .x31) <<< 3))) ∧
      t.getReg .x6 = s.getMem (s.getReg .x9 + 120#64) ∧
      t.getReg .x30 = (s.getMem (s.getReg .x10) &&& s.getReg .x31) <<< 3 ∧
      ∀ a, t.getMem a = s.getMem a := by
  obtain rfl := hc.base
  have a := symRun_safe_sound pair219 hc.at219 s hpc (by
    simp only [Result.obligsSafe, Result.toState_getReg, Result.toState_getMem, Result.toState_pc, SymState.toState_getMem, SymState.toState_pc, pair219.res, Oblig.allSafe, Oblig.holdsSafe, memEval, Addr.eval, E.eval, addEval, andEval, orEval, shiftEval, to1, to3, BitVec.add_zero, lookup_low]
    exact ⟨(lookup_ok h0).1, (lookup_ok h0).2, h1, h2, h3⟩)
  exact ⟨_, ⟨a, rfl, SymState.regsPreserved rfl s _⟩, lookup_low _, rfl, rfl, fun _ => rfl⟩

theorem shared_u229 (hc : SharedLookups image b) (s : MachineState) (mark : (s.getReg .x22).toNat ≤ (s.getReg .x11).toNat) (hpc : s.pc = ad b 229) (h0 : Ok (s.getReg .x2 + 112#64)) :
    ∃ t, Stp image b 3 232 [.x5] s t ∧
      t.getReg .x5 = bucketLow true (s.getReg .x5) ∧
      ∀ a, t.getMem a = if a = s.getReg .x2 + 112#64 then bucketLow true (s.getReg .x5) else s.getMem a := by
  obtain rfl := hc.base
  have a := symRun_safe_sound pair229 hc.at229 s hpc trivial
  let u := pair229.res.toState s
  have pc : u.pc = ad 0x1378#64 230 := by
    simp only [Result.obligsSafe, Result.toState_getReg, Result.toState_getMem, Result.toState_pc, SymState.toState_getMem, SymState.toState_pc, u, pair229.res, Oblig.allSafe, Oblig.holdsSafe, memEval, Addr.eval, E.eval, addEval, andEval, orEval, shiftEval, to1, to3, BitVec.add_zero, lookup_low]
    change (if BitVec.ult (s.getReg .x11) (s.getReg .x22) = true then 6336#64 else 5904#64) = _
    rw [if_neg (mt (cU _ _).mp (Nat.not_lt.mpr mark))]
    rfl
  have c := symRun_safe_sound pair230 hc.at230 u pc (by simp only [Result.obligsSafe, Result.toState_getReg, Result.toState_getMem, Result.toState_pc, SymState.toState_getMem, SymState.toState_pc, pair230.res, Oblig.allSafe, Oblig.holdsSafe, memEval, Addr.eval, E.eval, addEval, andEval, orEval, shiftEval, to1, to3, BitVec.add_zero, lookup_low]; exact h0)
  have f : RegsPreserved [.x5] s u := SymState.regsPreserved rfl s _
  have g : RegsPreserved [.x5] u (pair230.res.toState u) := SymState.regsPreserved rfl u _
  exact ⟨_, ⟨a.trans c, rfl, f.trans g (fun _ h => h) (fun _ h => h)⟩, rfl, fun _ => rfl⟩

theorem shared_tQ0 (hc : SharedLookups image b) (s : MachineState) (hpc : s.pc = ad b 313) (h1 : Ok (s.getReg .x9 + 120#64)) (h2 : Ok (BinOp.sll.eval (s.getReg .x8 <<< 1) (s.getReg .x6) + s.getMem (s.getReg .x9 + 120#64))) :
    ∃ t, Stp image b 7 320 [.x5, .x6, .x26, .x27] s t ∧
      t.getReg .x27 = (s.getMem (BinOp.sll.eval (s.getReg .x8 <<< 1) (s.getReg .x6) + s.getMem (s.getReg .x9 + 120#64)) <<< 32) >>> 32 ∧
      ∀ a, t.getMem a = s.getMem a := by
  obtain rfl := hc.base
  have a := symRun_safe_sound pair313 hc.at313 s hpc trivial
  let u := pair313.res.toState s
  have c := symRun_safe_sound pair202 hc.at202 u rfl (by
    simp only [Result.obligsSafe, Result.toState_getReg, Result.toState_getMem, Result.toState_pc, SymState.toState_getMem, SymState.toState_pc, u, pair313.res, pair202.res, Oblig.allSafe, Oblig.holdsSafe, memEval, Addr.eval, E.eval, addEval, andEval, orEval, shiftEval, to1, to3, BitVec.add_zero, lookup_low]
    exact ⟨(lookup_ok h2).1, (lookup_ok h2).2, h1⟩)
  have f : RegsPreserved [.x5, .x6, .x26, .x27] s u := SymState.regsPreserved rfl s _
  have g : RegsPreserved [.x5, .x6, .x26, .x27] u (pair202.res.toState u) := SymState.regsPreserved rfl u _
  exact ⟨_, ⟨a.trans c, rfl, f.trans g (fun _ h => h) (fun _ h => h)⟩, lookup_low _, fun _ => rfl⟩

theorem shared_tQ3 (hc : SharedLookups image b) (s : MachineState) (mark : s.getReg .x22 = 0x110000#64) (hpc : s.pc = ad b 325) (h0 : Ok (s.getReg .x10)) (h1 : Ok (s.getReg .x9 + 88#64)) (h2 : Ok (s.getReg .x9 + 104#64)) (h3 : Ok (s.getReg .x9 + 120#64)) (h4 : Ok ((BinOp.sll.eval 3#64 (s.getMem (s.getReg .x9 + 104#64)) + s.getMem (s.getReg .x9 + 120#64) + (s.getMem (s.getReg .x10) &&& s.getMem (s.getReg .x9 + 88#64)) <<< 3))) :
    ∃ t, Stp image b 14 339 [.x5, .x6, .x11, .x30, .x31] s t ∧
      t.getReg .x5 = (s.getMem (BinOp.sll.eval 3#64 (s.getMem (s.getReg .x9 + 104#64)) + s.getMem (s.getReg .x9 + 120#64) + (s.getMem (s.getReg .x10) &&& s.getMem (s.getReg .x9 + 88#64)) <<< 3) <<< 32) >>> 32 ∧
      t.getReg .x11 = (s.getMem (BinOp.sll.eval 3#64 (s.getMem (s.getReg .x9 + 104#64)) + s.getMem (s.getReg .x9 + 120#64) + (s.getMem (s.getReg .x10) &&& s.getMem (s.getReg .x9 + 88#64)) <<< 3) <<< 32) >>> 32 + 18446744073709551615#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  obtain rfl := hc.base
  have a := symRun_safe_sound pair325 hc.at325 s hpc (by
    simp only [Result.obligsSafe, Result.toState_getReg, Result.toState_getMem, Result.toState_pc, SymState.toState_getMem, SymState.toState_pc, pair325.res, Oblig.allSafe, Oblig.holdsSafe, memEval, Addr.eval, E.eval, addEval, andEval, orEval, shiftEval, to1, to3, BitVec.add_zero, lookup_low]
    exact ⟨h1,h0⟩)
  let u := pair325.res.toState s
  have c := symRun_safe_sound pair223 hc.at223 u rfl (by
    simp only [Result.obligsSafe, Result.toState_getReg, Result.toState_getMem, Result.toState_pc, SymState.toState_getMem, SymState.toState_pc, u, pair325.res, pair223.res, Oblig.allSafe, Oblig.holdsSafe, memEval, Addr.eval, E.eval, addEval, andEval, orEval, shiftEval, to1, to3, BitVec.add_zero, lookup_low]
    exact ⟨(lookup_ok h4).1, (lookup_ok h4).2, h3, h2⟩)
  let v := pair223.res.toState u
  have pc : v.pc = ad 0x1378#64 338 := by
    change (if CmpOp.ltu.eval 6308#64 (s.getReg .x22) = true then 6336#64 else 5904#64) = _
    rw [mark]; rfl
  have d := symRun_safe_sound pair338 hc.at338 v pc trivial
  have f : RegsPreserved [.x5, .x6, .x11, .x30, .x31] s u := SymState.regsPreserved rfl s _
  have g : RegsPreserved [.x5, .x6, .x11, .x30, .x31] u v := SymState.regsPreserved rfl u _
  have k : RegsPreserved [.x5, .x6, .x11, .x30, .x31] v (pair338.res.toState v) := SymState.regsPreserved rfl v _
  refine ⟨_, ⟨(a.trans c).trans d, rfl, (f.trans g (c := [.x5, .x6, .x11, .x30, .x31]) (fun _ h => h) (fun _ h => h)).trans k (fun _ h => h) (fun _ h => h)⟩, lookup_low _, ?_, fun _ => rfl⟩
  exact congrArg (fun a : Word => a + 18446744073709551615#64) (lookup_low _)

end ShrincsGolfCandidate.S2769.Machine.Sr
