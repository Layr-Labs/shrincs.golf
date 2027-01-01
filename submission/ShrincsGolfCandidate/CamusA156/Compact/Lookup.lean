-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Digits

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 45000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign
namespace Root
open A156.Fts
open A156.VerifyWalk.Ranks (foldDigits)
open A156.Sign.Unpack (divN remN)
variable {im : Image} {s : MachineState} {b z i : Nat}

def scales : Code := [.LUI .x11 2,.ADDI .x11 .x11 0xfb0,.LUI .x12 2,.ADDI .x12 .x12 1249]

def seed : Code :=
  [.DIVU .x6 .x3 .x11,.REMU .x5 .x3 .x11,
   .ADDI .x13 .x0 45,.MUL .x13 .x6 .x13,
   .SUB .x13 .x12 .x13,.MUL .x5 .x5 .x13,.DIVU .x5 .x5 .x11,.ADDI .x6 .x6 32]
def init : Code :=
  [.ADDI .x7 .x0 0,.ADDI .x8 .x0 0,.ADDI .x9 .x0 0,.ADDI .x10 .x0 0,
   .ADDI .x11 .x0 10,.ADDI .x12 .x0 2,.ADDI .x14 .x4 0,.ADDI .x15 .x0 24]
def lookup : Code := scales ++ (seed ++ (init ++ digits))

def rank (i : Nat) := (i%8112)*rootCount 0 6 16 (i/8112)/8112

theorem count_eq (hi : i < 16224) :
    rootCount 0 6 16 (i/8112) = 9441 - (i/8112)*45 := by
  rcases show i/8112=0 ∨ i/8112=1 by omega with k|k
  · rw [k,root_class_sizes.1]
  · rw [k,root_class_sizes.2]

theorem rank_lt (hi : i < 16224) : rank i ≤ 9441 := by
  rw [rank,count_eq hi]
  have h := Nat.mul_le_mul_left (i%8112) (Nat.sub_le 9441 (i/8112*45))
  omega

theorem scales_ok (loc : Located im b scales) (s : MachineState) :
    Goes im b (b+4) s (run s scales) 4 ∧ Stable s (run s scales) ∧
    (run s scales).getReg .x11 = w 8112 ∧ (run s scales).getReg .x12 = w 9441 := by
  refine ⟨straight loc rfl ⟨rfl,rfl,rfl,rfl,trivial⟩,⟨⟨rfl,?_⟩,rfl⟩,?_,?_⟩
  · intro x hx
    cases x <;> first | contradiction | rfl
  · change BitVec.signExtend 64 ((2#32) <<< 12) + signExtend12 0xfb0 = w 8112
    decide +kernel
  · change BitVec.signExtend 64 ((2#32) <<< 12) + signExtend12 1249 = w 9441
    decide +kernel

theorem seed_ok (loc : Located im b seed) (hi : i < 16224) (index : s.getReg .x3 = w i)
    (u : s.getReg .x11 = w 8112) (v : s.getReg .x12 = w 9441) :
    Goes im b (b+8) s (run s seed) 23 ∧ Stable s (run s seed) ∧
    (run s seed).getReg .x5 = w (rank i) ∧ (run s seed).getReg .x6 = w (32+i/8112) := by
  refine ⟨straight loc rfl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩,
    ⟨⟨rfl,?_⟩,rfl⟩,?_,?_⟩
  · intro x hx
    cases x <;> first | contradiction | rfl
  · change rv64_divu (rv64_remu (s.getReg .x3) (s.getReg .x11) *
      (s.getReg .x12 - rv64_divu (s.getReg .x3) (s.getReg .x11) * w 45)) (s.getReg .x11) = _
    have h := Nat.mul_le_mul_left (i%8112) (Nat.sub_le 9441 (i/8112*45))
    rw [index,u,v,remN (by omega) (by decide) (by decide),divN (by omega) (by decide) (by decide),
      w_mul,minus (by omega),w_mul,divN (by omega) (by decide) (by decide),rank,count_eq hi]
  · change rv64_divu (s.getReg .x3) (s.getReg .x11) + w 32 = _
    rw [index,u,divN (by omega) (by decide) (by decide),w_add,Nat.add_comm]

theorem init_ok (loc : Located im b init) (hi : i < 16224) (table : Table s z)
    (base : s.getReg .x4 = w z) (low : s.getReg .x5 = w (rank i))
    (key : s.getReg .x6 = w (32+i/8112)) :
    Goes im b (b+8) s (run s init) 8 ∧ Stable s (run s init) ∧
    Trial (run s init) z 0 0 16 (i/8112) 0 (rank i) := by
  refine ⟨straight loc rfl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩,
    ⟨⟨rfl,?_⟩,rfl⟩,⟨table.copy rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl⟩,low,?_,rfl,rank_lt hi,by decide⟩
  · intro x hx
    cases x <;> first | contradiction | rfl
  · change s.getReg .x4 + (0:Word) = w z
    rw [add_zero,base]
  · change s.getReg .x6 = _
    rw [key,parity,ite_self,Nat.add_zero,Nat.mod_eq_of_lt (show i/8112 < 2 by omega)]

theorem lookup_ok (loc : Located im b lookup) (hi : i < 16224) (table : Table s z)
    (index : s.getReg .x3 = w i) (base : s.getReg .x4 = w z) :
    ∃ t, Goes im b (b+38) s t 773 ∧ Stable s t ∧ t.getReg .x8 = w (value i) := by
  unfold lookup at loc
  obtain ⟨g0,k0,c1,c2⟩ := scales_ok (front loc) s
  have l := after loc
  obtain ⟨g,k,r,q⟩ := seed_ok (front l) hi ((k0.get (x:=.x3) rfl).trans index) c1 c2
  have st := k0.trans k
  obtain ⟨gg,kk,h⟩ := init_ok (front (after l)) hi (table.copy st.memory)
    (by exact (st.get (x:=.x4) rfl).trans base) r q
  obtain ⟨t,ggg,kkk,out⟩ := loop (n:=6) (after (after l)) rfl (by decide) h
  refine ⟨t,((g0.trans g).trans gg).trans ggg,(st.trans kk).trans kkk,?_⟩
  simpa only [value,rootWord,Nat.mod_eq_of_lt (show i/8112<2 by omega),rank,
    Nat.mul_zero,pow_zero,one_mul,Nat.zero_add] using out

end Root
end A156.Compact
