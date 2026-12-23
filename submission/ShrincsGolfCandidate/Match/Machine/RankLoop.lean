-- Modified 2026-12-16 by PiHiker. Induction on compressed runs with overlapping input and output.
import ShrincsGolfCandidate.Match.Machine.RankEmit
set_option debug.skipKernelTC true

namespace ShrincsGolfCandidate.S2769.Machine.RankBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

variable {im : Image} {pc : Word} {s : MachineState}

open Pairs

/-- The compressed input may end above the last written cell. Both pointers
are available to the next stage. -/
theorem run_to (h : Loop im pc) (xs : List Token) {a d e b : Nat}
    (hp : s.pc = if a=e then pc+72 else pc) (r : Cursor s a e d)
    (ha : a%2=0) (hd : d%4=0) (hs : a+2*xs.length=e)
    (hb : d+4*(plain xs).length=b) (be : b+8 ≤ e) (he : e+256 ≤ MEMORY_BYTES) (even : e%2=0)
    (src : Source s a xs) (dict : Table s e) :
    let k := 14*xs.length+4*(plain xs).length
    ∃ t, Steps im s k k t ∧ t.pc = pc+72 ∧ Stream t d (plain xs) ∧ Frame d b s t ∧ Cursor t e e b := by
  induction xs generalizing a d s with
  | nil =>
    simp only [plain,List.flatMap_nil,List.length_nil,Nat.mul_zero,Nat.add_zero] at hs hb ⊢
    rw [if_pos hs] at hp
    refine ⟨s, Steps.refl _, hp, ?_, ?_, ?_⟩
    · intro i hi; simp at hi
    · rw [hb]; exact Frame.unchanged (fun _ => rfl)
    · rw [hs,hb] at r; exact r
  | cons x xs ih =>
    have parts : plain (x::xs) = copies x ++ plain xs := List.flatMap_cons
    rw [parts,List.length_append] at hb
    rw [List.length_cons] at hs
    rw [if_neg (by omega : a ≠ e)] at hp
    obtain ⟨front,tail⟩ := src.cons
    have bound := expand_le xs
    have safe : d+4*(copies x).length+8 ≤ a+2 := by omega
    obtain ⟨u,su,up,ur,ud,um⟩ := one h hp r ha hd even (by omega) safe he front dict
    have more := tail.keep um safe (by omega)
    have keep := dict.keep um (by omega) he
    obtain ⟨t,ut,tp,td,tm,tr⟩ := ih up ur (by omega) (by omega) (by omega) (by omega) more keep
    dsimp only
    rw [parts,List.length_append,List.length_cons,
      show 14*(xs.length+1)+4*((copies x).length+(plain xs).length) =
        14+4*(copies x).length+(14*xs.length+4*(plain xs).length) by omega]
    exact ⟨t,su.trans ut,tp,(ud.keep tm hd (by omega) (.inl le_rfl)).append td rfl,
      um.link tm (by omega) (by omega),tr⟩

end ShrincsGolfCandidate.S2769.Machine.RankBoot
