import ShrincsGolfCandidate.Bgs4.Machine.WidthScatter
import ShrincsGolfCandidate.Bgs4.WidthPrefix
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthEmit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base WidthBits

def Highs (mem : Mem) (flags : List Bool) (p : BitVec 119) : Prop :=
  ∀ i < 184, atBit mem 3040 i = (scatter flags p.toNat).testBit i

private theorem suffix (a b : List Bool) (p j : Nat) :
    (scatter (a++b) p).testBit (a.length+j) =
    (scatter b (p/2^lanes a)).testBit j := by
  induction a generalizing p with
  | nil => simp [lanes]
  | cons x xs ih =>
    rw [List.cons_append,List.length_cons,show xs.length+1+j=(xs.length+j)+1 by omega,Nat.testBit_add_one]
    cases x
    · simp only [scatter,lanes]
      rw [show (p%2+2*scatter (xs++b) (p/2))/2=scatter (xs++b) (p/2) by omega, ih, Nat.div_div_eq_div_mul,pow_succ]
      rw [Nat.mul_comm 2]
    · simp only [scatter,lanes,Nat.mul_div_cancel_left _ (by decide : 0<2)]
      exact ih _

theorem append_highs (n : Nat) (mem : Mem) (fs : List Bool) (m : Word) (p : BitVec 119)
    (budget : fs.length+n ≤184) (hc : (counter mem).toNat=lanes fs) (hp : Packed mem p) (hi : Highs mem fs p) :
    let out := runMem n mem (BitVec.ofNat 64 fs.length) m
    Packed out p ∧ (counter out).toNat=lanes (fs++maskList n m) ∧ Highs out (fs++maskList n m) p := by
  obtain ⟨hpacked,hcnt,hbits⟩ := runMem_bits n mem _ (lanes fs) m p budget (lanes_le_length _) hc hp
  refine ⟨hpacked, ?_, ?_⟩
  · simpa only [WidthFlags.lanes_append] using hcnt
  · intro j hj
    rw [hbits j hj]
    by_cases inside : fs.length ≤ j ∧ j < fs.length+n
    · rw [if_pos inside,←suffix fs (maskList n m)]
      congr 1;omega
    · rw [if_neg inside,hi j hj]
      by_cases before : j < fs.length
      · exact (WidthPublic.scatter_prefix fs (maskList n m) p.toNat j before).symm
      · rw [show j=fs.length+(j-fs.length) by omega, suffix fs (maskList n m)]
        have any (x : List Bool) (v : Nat) : scatter x v < 2^x.length := by
          induction x generalizing v with
          | nil => simp [scatter]
          | cons b x ih =>
            cases b <;> simp only [scatter,List.length_cons,pow_succ]
            · have h := ih (v/2);omega
            · have h := ih v;omega
        have h0 := any (maskList n m) (p.toNat/2^lanes fs)
        have hlen : (maskList n m).length=n := by simp [maskList]
        rw [hlen] at h0
        rw [Nat.testBit_lt_two_pow ((any fs p.toNat).trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
            Nat.testBit_lt_two_pow (h0.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]


end ShrincsGolfCandidate.Bgs4.Machine.WidthEmit
