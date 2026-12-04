import ShrincsGolfCandidate.Bgs4.Machine.WidthEmitBits
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthEmit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base WidthBits
set_option maxHeartbeats 1600000

def maskList (n : Nat) (m : Word) : List Bool := List.ofFn fun i : Fin n => m.getLsbD i.val

theorem maskList_succ (n : Nat) (m : Word) :
    maskList (n+1) m=m.getLsbD 0 :: maskList n (m>>>1) := by
  rw [maskList,List.ofFn_succ]
  congr 1
  unfold maskList
  congr 1
  funext i
  simp [Nat.add_comm]

private theorem count_head (b : Bool) (bs : List Bool) :
    lanes (b::bs)=(!b).toNat+lanes bs := by cases b <;> simp [lanes,Nat.add_comm]

private theorem scatter_head (b : Bool) (bs : List Bool) (p : BitVec 119) (c : Nat) :
    (scatter (b::bs) (p.toNat/2^c)).testBit 0 = (!b && p.getLsbD c) := by
  cases b
  · simp only [scatter,Nat.testBit_zero,Bool.not_false,Bool.true_and]
    change decide ((_+2*_)%2=1) = p.toNat.testBit c
    rw [Nat.testBit_eq_decide_div_mod_eq]
    simp [Nat.add_mod]
  · simp [scatter,Nat.testBit_zero]

private theorem scatter_tail (b : Bool) (bs : List Bool) (v c j : Nat) :
    (scatter (b::bs) (v/2^c)).testBit (j+1) =
    (scatter bs (v/2^(c + (!b).toNat))).testBit j := by
  rw [Nat.testBit_add_one]
  cases b
  · simp only [scatter,Bool.not_false,Bool.toNat_true,pow_succ,←Nat.div_div_eq_div_mul]
    congr 2;omega
  · simp [scatter]

theorem runMem_bits (n : Nat) (mem : Mem) (i c : Nat) (m : Word) (p : BitVec 119)
    (budget : i + n ≤ 184) (before : c ≤ i) (hc : (counter mem).toNat = c) (hp : Packed mem p) :
    let out := runMem n mem (BitVec.ofNat 64 i) m
    Packed out p ∧ (counter out).toNat = c + lanes (maskList n m) ∧
    ∀ j < 184,atBit out 3040 j =
      if i ≤ j ∧ j < i + n then (scatter (maskList n m) (p.toNat/2^c)).testBit (j - i)
      else atBit mem 3040 j := by
  dsimp only
  induction n generalizing mem i c m with
  | zero => simp [runMem,maskList,lanes,hc,hp]
  | succ n ih =>
    let b := m.getLsbD 0
    let nxt := stepMem mem (BitVec.ofNat 64 i) m
    have hin : (BitVec.ofNat 64 i).toNat=i := by rw [BitVec.toNat_ofNat];omega
    have wi : (wid m).toNat=(!b).toNat := by unfold b;rw [wid_bit];generalize m.getLsbD 0=z;cases z <;> rfl
    have cn : (counter nxt).toNat = c + (!b).toNat := by
      rw [show nxt=stepMem mem (BitVec.ofNat 64 i) m from rfl,counter_step _ _ _ (by omega) (by omega),wi,hc]
    have cb : c + (!b).toNat ≤ i + 1 := by cases b <;> simp <;> omega
    have pn : Packed nxt p := packed_step mem _ _ (by omega) hp
    obtain ⟨packed,count,bits⟩ := ih nxt (i + 1) (c + (!b).toNat) (m>>>1) (by omega) cb cn pn
    rw [runMem,bv_ofNat_add,maskList_succ]
    refine ⟨packed,?_,?_⟩
    · rw [count,count_head,Nat.add_assoc]
    · intro j hj
      rw [bits j hj]
      have chosen := atBit_step mem i j m (by omega) hj (by omega) hp
      change atBit nxt 3040 j = _ at chosen
      by_cases eq : j=i
      · subst j
        rw [if_neg (by omega),if_pos (by omega),Nat.sub_self,scatter_head,chosen,if_pos rfl,hc]
      · by_cases use : i ≤ j ∧ j < i + (n+1)
        · rw [if_pos (by omega),if_pos use]
          rw [show j - i=(j-(i + 1))+1 by omega,scatter_tail]
        · rw [if_neg (by omega),if_neg use,chosen,if_neg eq]

end ShrincsGolfCandidate.Bgs4.Machine.WidthEmit
#print axioms ShrincsGolfCandidate.Bgs4.Machine.WidthEmit.runMem_bits
