-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Select

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign
namespace Root
open A156.Fts
open A156.VerifyWalk.Ranks (foldDigits fold_lt)
variable {im : Image} {s : MachineState} {b j z acc a p r n i : Nat}

theorem unrank_step (hj : j+n+1 = 6) (a p r : Nat) :
    unrankRootFull j (n+1) a p r =
      let v := pickDigit (choices j a p) (min 10 a) 0 r
      v.1 :: unrankRootFull (j+1) n (a-v.1) (parity j p v.1) v.2 := by
  unfold choices
  rw [show 5-j=n by omega,unrankRootFull]
  rfl

theorem loop (loc : Located im b digits) (hj : j+n=6) (ha : a ≤ 16)
    (h : Trial s z j acc a p 0 r) :
    ∃ t, Goes im (if n=0 then b+18 else b) (b+18) s t (123*n) ∧ Stable s t ∧
      t.getReg .x8 = w (acc+2^(4*j)*foldDigits (unrankRootFull j n a p r)) := by
  induction n generalizing s j acc a p r with
  | zero =>
    simp only [unrankRootFull,foldDigits,Nat.mul_zero,Nat.add_zero,↓reduceIte]
    exact ⟨s,.refl,.refl,h.base.sum⟩
  | succ n ih =>
    unfold digits at loc
    have L : Located im (b+11) (rotate ++ [.BNE .x9 .x15 (bOff 17 0)]) := after loc
    let v := pickDigit (choices j a p) (min 10 a) 0 r
    obtain ⟨t,step,st,test⟩ := select (fuel:=min 10 a) (front loc) (by omega) ha h rfl
    obtain ⟨rot,st',next⟩ := rotate_step (front L) test (by omega)
    have tail := neStep (b:=b) (i:=17) (j:=0) (x:=.x9) (y:=.x15) (after L).head rfl (run t rotate)
    have ne : w (4*(j+1)) ≠ w 24 ↔ n ≠ 0 := by
      simp only [ne_eq,w_eq (a:=4*(j+1)) (b:=24) (by omega) (by decide)]
      omega
    simp only [next.base.shift,next.base.stop,ne,ite_not,Nat.add_zero] at tail
    obtain ⟨u,g,stable,out⟩ := ih (by omega) ((Nat.sub_le ..).trans ha) next
    refine ⟨u,((step.trans rot).trans tail |>.trans g).relax (by omega), (st.trans st').trans stable,?_⟩
    rw [unrank_step (by omega)]
    simp only [foldDigits]
    rw [out]
    congr 1
    rw [show 4*(j+1) = 4*j+4 by omega,pow_add]
    ring

def value (i : Nat) : Nat := foldDigits (rootWord (i/8112) (i%8112))

theorem small (_hi : i < 16224) : value i < 2^32 := by
  have h := rootWord_spec (i/8112) ⟨i%8112,by omega⟩
  have e : value i < 16^6 :=
    fold_lt ⟨h.1,fun k hk => (h.2.2.2 k (hk.trans_eq h.1)).trans_lt (by decide)⟩
  omega

theorem datum (hi : i < 16224) : value i = Alphabet.datum i := by
  have hp : i/8112 < 2 := by omega
  have e : rootFullList (i/8112) = Frozen.roots (i/8112) := by
    unfold rootFullList Frozen.roots
    rw [lexWords_eq_frozen_words,guardWord_eq_frozen,Nat.mod_eq_of_lt hp]
  have f : rootWord (i/8112) (i%8112) = Alphabet.row i := by
    have eq := rootWord_eq_getD (i/8112) ⟨i%8112,by omega⟩
    rw [e] at eq
    simp only [Alphabet.row,if_pos hi]
    exact eq
  rw [Alphabet.datum,← f,← value,Nat.mod_eq_of_lt (small hi)]

end Root
end A156.Compact
