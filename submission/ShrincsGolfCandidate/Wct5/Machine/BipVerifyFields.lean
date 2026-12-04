import ShrincsGolfCandidate.Wct5.Machine.BipVerifyWords
import ShrincsGolfCandidate.Wct5.BipWire
import Mathlib.Data.BitVec

namespace ShrincsGolfCandidate.Wct5.Machine.BipVerifyFields

open ShrincsGolf RiscvZkvm.Rv64 BipVerifyWords
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 30000

private theorem slice {w : Nat} (v : BitVec w) (s n t k : Nat) (hk : t+k ≤ n) :
    (v.extractLsb' s n).extractLsb' t k = v.extractLsb' (s+t) k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi,show t+i<n by omega,Nat.add_assoc]

private theorem bytesPrefix {x : Bytes 3423} {y : Bytes 3424}
    (hp : x.extractLsb' 0 27200 = y.extractLsb' 0 27200)
    (i : Nat) (hi : i<3400) : x.extractLsb' (8*i) 8 = y.extractLsb' (8*i) 8 := by
  have e := congrArg (fun v : BitVec 27200 => v.extractLsb' (8*i) 8) hp
  simpa only [slice _ _ _ _ 8 (show 8*i+8≤27200 by omega),Nat.zero_add] using e

private theorem byteFromWord (s : MachineState) (y : Bytes 3424) (i k j : Nat) (a : Word)
    (ha : alignToDword (BitVec.ofNat 64 (80+i)) = a)
    (hj : byteOffset (BitVec.ofNat 64 (80+i)) = j) (jlt : j<8)
    (hw : s.getMem a = y.extractLsb' k 64) (eqb : k+j*8=8*i) :
    s.getByte (BitVec.ofNat 64 (80+i)) = y.extractLsb' (8*i) 8 := by
  unfold MachineState.getByte
  rw [ha,hj,hw]
  change (y.extractLsb' k 64).extractLsb' (j*8) 8 = _
  rw [slice _ _ _ _ _ (by omega),eqb]

/-- The compact input ends after seven bytes of the last source word.
    All eight bytes of its replacement are checked against the expanded signature. -/
theorem restoredBytes (s : MachineState) (short : Bytes 3423) (old : Bytes 3424)
    (hp : short.extractLsb' 0 27200 = old.extractLsb' 0 27200)
    (hb : ∀ i < 3400, s.getByte (BitVec.ofNat 64 (80+i)) = short.extractLsb' (8*i) 8)
    (w1 : s.getMem 0xd98#64 = old.extractLsb' 27200 64)
    (w2 : s.getMem 0xda0#64 = old.extractLsb' 27264 64)
    (w3 : s.getMem 0xda8#64 = old.extractLsb' 27328 64) :
    ∀ i < 3424, s.getByte (BitVec.ofNat 64 (80+i)) = old.extractLsb' (8*i) 8 := by
  intro i hi
  by_cases early : i<3400
  · exact (hb i early).trans (bytesPrefix hp i early)
  · have low : 3400 ≤ i := by omega
    interval_cases i <;> first
      | exact byteFromWord s old _ _ _ _ rfl rfl (by decide) w1 (by decide)
      | exact byteFromWord s old _ _ _ _ rfl rfl (by decide) w2 (by decide)
      | exact byteFromWord s old _ _ _ _ rfl rfl (by decide) w3 (by decide)

private theorem sourceWindow (s : MachineState) (v : Bytes 3423) (first count : Nat) (a : Word)
    (hb : ∀ i < 3423, s.getByte (BitVec.ofNat 64 (80+i)) = v.extractLsb' (8*i) 8)
    (bound : first+count ≤ 3423) (_size : count ≤ 8)
    (address : ∀ j < count, alignToDword (BitVec.ofNat 64 (80+(first+j))) = a)
    (lane : ∀ j < count, byteOffset (BitVec.ofNat 64 (80+(first+j))) = j) :
    (s.getMem a).extractLsb' 0 (8*count) = v.extractLsb' (8*first) (8*count) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hbnd : i/8<count := by omega
  have hm := hb (first+i/8) (by omega)
  unfold MachineState.getByte at hm
  rw [address _ hbnd,lane _ hbnd] at hm
  change (s.getMem a).extractLsb' ((i/8)*8) 8 = _ at hm
  have hit := congrArg (fun b : BitVec 8 => b.getLsbD (i%8)) hm
  simpa only [BitVec.getLsbD_extractLsb',hi,Nat.mod_lt _ (by decide : 0<8),decide_true,
    Bool.true_and,Nat.zero_add,show i/8*8+i%8=i by omega,
    show 8*(first+i/8)+i%8=8*first+i by omega] using hit

/-- Source loads follow from the public bytes alone, including the partial final word. -/
theorem sourceWords (s : MachineState) (v : Bytes 3423)
    (hb : ∀ i < 3423, s.getByte (BitVec.ofNat 64 (80+i)) = v.extractLsb' (8*i) 8) :
    s.getMem 0xd98#64 = v.extractLsb' 27200 64 ∧
    s.getMem 0xda0#64 = v.extractLsb' 27264 64 ∧
    (s.getMem 0xda8#64).extractLsb' 0 56 = v.extractLsb' 27328 56 := by
  refine ⟨?_,?_,?_⟩
  · simpa using sourceWindow s v 3400 8 0xd98#64 hb (by decide) (by decide)
      (by intro j hj; interval_cases j <;> rfl) (by intro j hj; interval_cases j <;> rfl)
  · simpa using sourceWindow s v 3408 8 0xda0#64 hb (by decide) (by decide)
      (by intro j hj; interval_cases j <;> rfl) (by intro j hj; interval_cases j <;> rfl)
  · exact sourceWindow s v 3416 7 0xda8#64 hb (by decide) (by decide)
      (by intro j hj; interval_cases j <;> rfl) (by intro j hj; interval_cases j <;> rfl)

open BipWire

/-- The source pointer is aligned, but its final high byte lies outside the public wire. -/
private theorem lowR (r : Word) (s : Short)
    (hr : r.extractLsb' 0 56 = s.extractLsb' 27328 56) (off width : Nat) (hb : off+width ≤ 56) :
    r.extractLsb' off width = s.extractLsb' (27328+off) width := by
  have eq := congrArg (fun x : BitVec 56 => x.extractLsb' off width) hr
  simpa only [slice _ _ _ _ _ hb,Nat.zero_add] using eq

private theorem short_layout (a : Packed) : shortLayout a =
    (((((((((a.rank ++ a.lo4) ++ a.lo3) ++ a.lo2) ++ a.lo1) ++ a.lo0) ++ a.f) ++ a.lastHi) ++ a.middle) ++ a.front) := rfl

private theorem old_layout (a : Packed) (ages : Fin 5 → Nat) :
    fullLayout (restoreFields a (ages 0) (ages 1) (ages 2) (ages 3) (ages 4)) =
    ((((((((((a.f ++ (BitVec.ofNat 7 (ages 4) ++ a.lo4)) ++ (BitVec.ofNat 7 (ages 3) ++ a.lo3)) ++ (BitVec.ofNat 7 (ages 2) ++ a.lo2)) ++ (BitVec.ofNat 7 (ages 1) ++ a.lo1)) ++ (BitVec.ofNat 7 (ages 0) ++ a.lo0)) ++ a.lastHi) ++ 0#1) ++ a.middle) ++ 0#1) ++ a.front) := rfl

private theorem restored_layout {s : Short} {old : Old}
    (he : expand s = some old) :
    let ages := fun i : Fin 5 => (BipGrid.unrank 5 142 (short s).rank.toNat)[4-i.val]!
    old = fullLayout (restoreFields (short s) (ages 0) (ages 1) (ages 2) (ages 3) (ages 4)) := by
  unfold expand expandFields at he
  dsimp only
  split at he
  next =>
    split at he
    next a b c d e heq =>
      split at he
      next =>
        rw [Option.map_some,Option.some.injEq] at he
        rw [← he,heq]
        rfl
      next => simp only [Option.map_none,reduceCtorEq] at he
    next => simp only [Option.map_none,reduceCtorEq] at he
  next => simp only [Option.map_none,reduceCtorEq] at he

private theorem structural_words (a : Packed) (ages : Fin 5 → Nat) (p q r g : Word)
    (hp : p = (shortLayout a).extractLsb' 27200 64)
    (hq : q = (shortLayout a).extractLsb' 27264 64)
    (hr : r.extractLsb' 0 56 = (shortLayout a).extractLsb' 27328 56)
    (hg : ∀ i : Fin 5, g.extractLsb' (8*i.val) 7 = BitVec.ofNat 7 (ages i)) :
    let old := fullLayout (restoreFields a (ages 0) (ages 1) (ages 2) (ages 3) (ages 4))
    word1 p q r g = old.extractLsb' 27200 64 ∧
    word2 p q r g = old.extractLsb' 27264 64 ∧
    word3 p q r g = old.extractLsb' 27328 64 := by
  dsimp only
  have g0 : g.extractLsb' 0 7 = BitVec.ofNat 7 (ages 0) := hg 0
  have g1 : g.extractLsb' 8 7 = BitVec.ofNat 7 (ages 1) := hg 1
  have g2 : g.extractLsb' 16 7 = BitVec.ofNat 7 (ages 2) := hg 2
  have g3 : g.extractLsb' 24 7 = BitVec.ofNat 7 (ages 3) := hg 3
  have g4 : g.extractLsb' 32 7 = BitVec.ofNat 7 (ages 4) := hg 4
  rw [word1_slices,word2_slices,word3_slices,hp,hq,g0,g1,g2,g3,g4,
    lowR r _ hr 0 2 (by decide),lowR r _ hr 11 16 (by decide),lowR r _ hr 2 9 (by decide),
    old_layout,short_layout]
  refine ⟨?_,?_,?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [BitVec.getLsbD_append,BitVec.getLsbD_extractLsb'] <;>
    interval_cases i <;> simp

/-- The three executed OR/shift formulas agree with the precise successful public decoder. -/
theorem words (s : Short) (old : Old) (p q r g : Word) (he : expand s = some old)
    (hp : p = s.extractLsb' 27200 64) (hq : q = s.extractLsb' 27264 64)
    (hr : r.extractLsb' 0 56 = s.extractLsb' 27328 56)
    (hg : ∀ i : Fin 5, g.extractLsb' (8*i.val) 7 =
      BitVec.ofNat 7 (BipGrid.unrank 5 142 (short s).rank.toNat)[4-i.val]!) :
    word1 p q r g = old.extractLsb' 27200 64 ∧
    word2 p q r g = old.extractLsb' 27264 64 ∧
    word3 p q r g = old.extractLsb' 27328 64 := by
  rw [restored_layout he]
  apply structural_words (short s) _ _ _ _ _ _ _ _ hg
  all_goals simpa only [short,Equiv.apply_symm_apply] using ‹_›

theorem unchangedPrefix (s : Short) (old : Old) (he : expand s = some old) :
    s.extractLsb' 0 27200 = old.extractLsb' 0 27200 := by
  let ages := fun i : Fin 5 => (BipGrid.unrank 5 142 (short s).rank.toNat)[4-i.val]!
  rw [restored_layout he,old_layout (short s) ages]
  conv_lhs => rw [← shortLayout.apply_symm_apply s,short_layout]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and,Nat.zero_add,
    BitVec.getLsbD_append,show i<27205 by omega,if_true,short]

end ShrincsGolfCandidate.Wct5.Machine.BipVerifyFields
