import ShrincsGolfCandidate.Bgs4.Machine.WidthTailRank
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthTail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base
set_option maxRecDepth 16000
set_option maxHeartbeats 800000

private theorem one_test (p : Prop) [Decidable p] :
    ((if p then 1#64 else 0#64) ^^^ 1#64)=0#64 ↔ p := by by_cases h:p <;> simp [h]

theorem fits_mask (k f a b c d : Nat) (hk : k≤184) (hf : f<2^26) (ha : a<2^23)
    (hb : b<2^23) (hc : c<2^24) (hd : d<2^24) :
    let w := BitVec.ofNat 64
    failMask (w k) 0 (w f) (w a) (w b) (w c) (w d) = 0 ↔
    k≤119 ∧ f<2^25 ∧ (CompactColex.bars (WidthCounter.high a b c d)).sum≤12 := by
  let n := d/1048576+(c/524288+(b/524288+a/524288))+3
  have bar : topBar (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) (BitVec.ofNat 64 c) (BitVec.ofNat 64 d)=BitVec.ofNat 64 n := by
    dsimp only [topBar]
    simp only [down a 19 (by omega),down b 19 (by omega),down c 19 (by omega),down d 20 (by omega),
      show (3:Word)=BitVec.ofNat 64 3 by rfl,add_const]
    rfl
  have test (g bound : Nat) (hg : g<2^64) (hbnd : bound<2^64) :
      ((BitVec.ofNat 64 g).ult (BitVec.ofNat 64 bound))=true ↔ g<bound := by
    simp only [BitVec.ult_eq_decide,decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hg,Nat.mod_eq_of_lt hbnd]
  have kcheck := test k 120 (by omega) (by decide)
  have bcheck := test n 16 (by dsimp [n];omega) (by decide)
  have fcheck : BitVec.ofNat 64 f >>> 25 = 0#64 ↔ f < 2^25 := by
    rw [down f 25 (by omega),←BitVec.toNat_inj]
    simp only [BitVec.toNat_ofNat,BitVec.toNat_zero]
    omega
  dsimp only
  unfold failMask
  rw [bar]
  change (((0#64 ||| ((if (BitVec.ofNat 64 k).ult 120#64 then 1#64 else 0#64) ^^^ 1#64)) ||| (BitVec.ofNat 64 f >>> 25)) ||| ((if (BitVec.ofNat 64 n).ult 16#64 then 1#64 else 0#64) ^^^ 1#64))=0#64 ↔ _
  simp only [BitVec.zero_or,BitVec.or_eq_zero_iff,one_test]
  change ((((BitVec.ofNat 64 k).ult 120#64=true) ∧ (BitVec.ofNat 64 f >>> 25=0#64)) ∧
    ((BitVec.ofNat 64 n).ult 16#64=true)) ↔ _
  rw [kcheck,bcheck,fcheck]
  dsimp only [n,CompactColex.bars,WidthCounter.high,List.sum_cons,List.sum_nil]
  omega

theorem status (x : Word) : (if (0#64).ult x then 1#64 else 0#64)=(if x=0 then 0 else 1) := by
  by_cases zero : x=0
  · subst x;decide
  · have : 0<x.toNat := by
      have hn : x.toNat≠0 := by intro h;apply zero;exact BitVec.eq_of_toNat_eq h
      omega
    rw [if_neg zero];simp [BitVec.ult_eq_decide,this]
#print axioms fits_mask
end ShrincsGolfCandidate.Bgs4.Machine.WidthTail
