import ShrincsGolfCandidate.Wct5.Machine.BipSignWords
import ShrincsGolfCandidate.Wct5.BipWire

namespace ShrincsGolfCandidate.Wct5.Machine.BipSignBuffer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open BipWire BipSignWords
set_option maxRecDepth 20000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false

abbrev raw (s : MachineState) : Old := readBuffer s LAYOUT_SIG 3424
def wbit (a b c : Word) (j : Nat) : Bool :=
  if j<64 then a.getLsbD j else if j<128 then b.getLsbD (j-64) else c.getLsbD (j-128)
def inPos (j : Nat) : Nat :=
  if j<5 then j else if j<16 then j+1 else if j<50 then j+2 else if j<75 then 167+(j-50)
  else 52+23*((j-75)/16)+(j-75)%16

theorem raw_tail (s : MachineState) (i : Nat) (h : i<192) :
    (raw s).getLsbD (27200+i) = wbit (A s) (B s) (C s) i := by
  rw [raw,buffer_bit _ _ _ (by omega) (by decide)]
  unfold wbit
  split_ifs with h1 h2
  · rw [show (27200+i)/64=425 by omega,show (27200+i)%64=i by omega]
  · rw [show (27200+i)/64=426 by omega,show (27200+i)%64=i-64 by omega]
  · rw [show (27200+i)/64=427 by omega,show (27200+i)%64=i-128 by omega]

theorem blocked_raw (s : MachineState) :
    blocked (A s) = ((raw s).getLsbD 27205 || (raw s).getLsbD 27217) := by
  rw [blocked_bits,raw_tail s 5 (by decide),raw_tail s 17 (by decide)]
  rfl

private theorem hpart (s : MachineState) (i : Fin 5) :
    high (raw s) i = (todo (B s) (C s))[i.val]'(by simpa [todo] using i.isLt) := by
  unfold high
  have hf (x : BitVec 23) : x.toNat/65536 = (x.extractLsb' 16 7).toNat := by
    rw [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
    have := x.isLt
    rw [Nat.mod_eq_of_lt (by omega)]
  rw [hf]
  fin_cases i <;> unfold todo <;> change _ = (BitVec.extractLsb' _ 7 _).toNat
  all_goals congr 1; apply BitVec.eq_of_getLsbD_eq; intro j hj
  all_goals simp only [rawHt,BitVec.getLsbD_extractLsb',show j < 7 by omega,show 16+j < 23 by omega,
      decide_true,Bool.true_and]
  all_goals first
    | rw [show 27252+23*(0:Nat)+(16+j)=27200+(68+j) by omega,raw_tail s (68+j) (by omega)]
    | rw [show 27252+23*(1:Nat)+(16+j)=27200+(91+j) by omega,raw_tail s (91+j) (by omega)]
    | rw [show 27252+23*(2:Nat)+(16+j)=27200+(114+j) by omega,raw_tail s (114+j) (by omega)]
    | rw [show 27252+23*(3:Nat)+(16+j)=27200+(137+j) by omega,raw_tail s (137+j) (by omega)]
    | rw [show 27252+23*(4:Nat)+(16+j)=27200+(160+j) by omega,raw_tail s (160+j) (by omega)]
  all_goals unfold wbit; split_ifs <;> first | omega | congr 1 <;> omega

theorem full_ages_local (s : MachineState) :
    (full (raw s)).ages = (todo (B s) (C s)).reverse := by
  rw [full_ages,hpart s 0,hpart s 1,hpart s 2,hpart s 3,hpart s 4]; rfl

theorem written_prefix (s t : MachineState) (r : Word) (hm : Written s t r) (i : Nat) (hi : i<27200) :
    (readBuffer t LAYOUT_SIG 3423).getLsbD i = (raw s).getLsbD i := by
  rw [buffer_bit t _ _ (by omega) (by decide),raw,buffer_bit s _ _ (by omega) (by decide)]
  have small : 80+8*(i/64)<3480 := by omega
  have un {k : Nat} (hk : 3480≤k) (hb : k<2^64) :
      BitVec.ofNat 64 (80+8*(i/64)) ≠ BitVec.ofNat 64 k := by
    intro he
    have := congrArg BitVec.toNat he
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt (show 80+8*(i/64)<2^64 by omega)] at this
    omega
  rw [hm, if_neg (un (k:=3496) (by decide) (by decide)),
    if_neg (un (k:=3488) (by decide) (by decide)),if_neg (un (k:=3480) (by decide) (by decide))]

private theorem write_bits (a b c r : Word) (j : Nat) (h : j<184) :
    wbit (output1 a b c r) (output2 a b c r) (output3 a b c r) j =
    if j<155 then wbit a b c (inPos j) else r.getLsbD (j-155) := by
  interval_cases j <;> simp [wbit,output1,output2,output3,inPos]

theorem written_tail (s t : MachineState) (r : Word) (hm : Written s t r) (j : Nat) (hj : j<184) :
    (readBuffer t LAYOUT_SIG 3423).getLsbD (27200+j) =
      if j<155 then (raw s).getLsbD (27200+inPos j) else r.getLsbD (j-155) := by
  rw [buffer_bit t _ _ (by omega) (by decide)]
  have hpos : j<155 → inPos j<192 := by
    intro h; unfold inPos; split_ifs <;> omega
  have hs := write_bits (A s) (B s) (C s) r j hj
  trans wbit (output1 (A s) (B s) (C s) r) (output2 (A s) (B s) (C s) r)
      (output3 (A s) (B s) (C s) r) j
  swap
  · rw [hs]; split_ifs with q
    · exact (raw_tail s _ (hpos q)).symm
    · rfl
  all_goals unfold wbit; split_ifs with h1 h2
  all_goals first
    | rw [show (27200+j)/64=425 by omega,show (27200+j)%64=j by omega]; change (t.getMem 3480#64).getLsbD _ = _
    | rw [show (27200+j)/64=426 by omega,show (27200+j)%64=j-64 by omega]; change (t.getMem 3488#64).getLsbD _ = _
    | rw [show (27200+j)/64=427 by omega,show (27200+j)%64=j-128 by omega]; change (t.getMem 3496#64).getLsbD _ = _
  all_goals rw [hm]; rfl


theorem fits_iff (s : MachineState) : Fits (raw s) ↔
    blocked (A s)=false ∧ (todo (B s) (C s)).sum≤142 := by
  rw [← full_fits,Full.fits,full_ages_local,List.sum_reverse,blocked_raw]
  have z (w : BitVec 1) : (w=0) ↔ w.getLsbD 0=false := by
    constructor
    · rintro rfl; rfl
    · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi; have : i=0 := by omega
      subst i; exact h
  rw [z,z,BipWire.full_skip0,BipWire.full_skip1]
  simp [Bool.or_eq_false_iff, and_assoc]

private theorem reindex (f g : Nat → Bool) (j : Nat) (hj : j<184) :
    (if j<155 then f (27200+inPos j) else g (j-155)) =
    if 27200+j<27205 then f (27200+j) else if 27200+j<27216 then f (27200+j+1)
    else if 27200+j<27250 then f (27200+j+2)
    else if 27200+j<27275 then f (27367+(27200+j-27250))
    else if 27200+j<27355 then f (27252+23*((27200+j-27275)/16)+(27200+j-27275)%16)
    else g (27200+j-27355) := by
  interval_cases j <;> rfl

private theorem wideRank (n : Nat) (f : Nat → Bool) (j : Nat) (hj : j<184) :
    (if j<155 then f j else (BitVec.ofNat 64 n).getLsbD (j-155)) =
      (if j<155 then f j else (BitVec.ofNat 29 n).getLsbD (j-155)) := by
  by_cases h : j<155
  · rw [if_pos h,if_pos h]
  · rw [if_neg h,if_neg h,BitVec.getLsbD_ofNat,BitVec.getLsbD_ofNat]
    simp only [show j-155<64 by omega,show j-155<29 by omega,decide_true,Bool.true_and]

theorem packed_buffer (s t : MachineState)
    (hm : Written s t (BitVec.ofNat 64 (BipGrid.rank (todo (B s) (C s)).reverse))) :
    readBuffer t LAYOUT_SIG 3423 = shortLayout (packFields (full (raw s))) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [bit_packFields _ k hk]
  by_cases h : k<27200
  · rw [if_pos (show k<27205 by omega)]; exact written_prefix _ _ _ hm k h
  · let j := k-27200
    have hj : j<184 := by change k-27200<184; change k<27384 at hk; omega
    have e : k=27200+j := by dsimp [j]; omega
    rw [e,written_tail _ _ _ hm _ hj,full_ages_local]
    change (if j<155 then (raw s).getLsbD (27200+inPos j) else
      (BitVec.ofNat 64 _).getLsbD (j-155)) = _
    rw [wideRank _ (fun j => (raw s).getLsbD (27200+inPos j)) _ hj]
    exact reindex _ _ j hj

end ShrincsGolfCandidate.Wct5.Machine.BipSignBuffer
