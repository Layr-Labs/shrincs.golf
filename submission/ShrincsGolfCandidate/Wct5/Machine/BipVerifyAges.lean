import ShrincsGolfCandidate.Wct5.Machine.GridUnrankMath
import ShrincsGolfCandidate.Wct5.BipWire
import ShrincsGolf

namespace ShrincsGolfCandidate.Wct5.Machine.BipVerifyAges
open ShrincsGolf RiscvZkvm.Rv64 BipGrid GridUnrankMath
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

private theorem toNat_append8 {n : Nat} (x : BitVec n) (y : BitVec 8) :
    (x ++ y).toNat = x.toNat*256+y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

private theorem mask_bits (x : Word) :
    x &&& 0x8080808080#64 = 0#64 ↔ x.getLsbD 39=false ∧ x.getLsbD 31=false ∧
    x.getLsbD 23=false ∧ x.getLsbD 15=false ∧ x.getLsbD 7=false := by
  constructor
  · intro h
    have bits (i : Nat) (hi : (0x8080808080#64).getLsbD i = true) : x.getLsbD i = false := by
      have hb := congrArg (fun v : Word => v.getLsbD i) h
      simpa only [BitVec.getLsbD_and,hi,Bool.and_true,BitVec.getLsbD_zero] using hb
    exact ⟨bits 39 (by decide),bits 31 (by decide),bits 23 (by decide),bits 15 (by decide),bits 7 (by decide)⟩
  · rintro ⟨a,b,c,d,e⟩
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    interval_cases j <;> simp [BitVec.getLsbD_and] <;> assumption

private theorem low_byte (v : BitVec 8) : v.getLsbD 7=false ↔ v<128#8 := by
  change v.msb=false ↔ v.toNat<128
  rw [BitVec.msb_eq_false_iff_two_mul_lt]
  omega

private theorem mask (x : Word) (d4 d3 d2 d1 d0 : BitVec 8)
    (hx : x.setWidth 40 = d4 ++ d3 ++ d2 ++ d1 ++ d0) :
    x &&& 0x8080808080#64 = 0#64 ↔ d4 < 128#8 ∧ d3 < 128#8 ∧
      d2 < 128#8 ∧ d1 < 128#8 ∧ d0 < 128#8 := by
  rw [mask_bits,← low_byte,← low_byte,← low_byte,← low_byte,← low_byte]
  have hb (j : Nat) (hj : j<40) :
      x.getLsbD j = (d4 ++ d3 ++ d2 ++ d1 ++ d0).getLsbD j := by
    simpa [hj] using congrArg (fun v : BitVec 40 => v.getLsbD j) hx
  rw [hb 39 (by decide),hb 31 (by decide),hb 23 (by decide),hb 15 (by decide),hb 7 (by decide)]
  (repeat rw [BitVec.getLsbD_append]) <;> simp

private theorem lanes (x : Word) (d4 d3 d2 d1 d0 : BitVec 8)
    (hx : x.setWidth 40 = d4 ++ d3 ++ d2 ++ d1 ++ d0) :
    x.extractLsb' 0 7 = d0.setWidth 7 ∧ x.extractLsb' 8 7 = d1.setWidth 7 ∧
    x.extractLsb' 16 7 = d2.setWidth 7 ∧ x.extractLsb' 24 7 = d3.setWidth 7 ∧
    x.extractLsb' 32 7 = d4.setWidth 7 := by
  have hb (j : Nat) (hj : j<40) :
      x.getLsbD j = (d4 ++ d3 ++ d2 ++ d1 ++ d0).getLsbD j := by
    simpa [hj] using congrArg (fun v : BitVec 40 => v.getLsbD j) hx
  refine ⟨?_,?_,?_,?_,?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj <;>
    simp only [BitVec.getLsbD_extractLsb',BitVec.getLsbD_setWidth,hj,decide_true,Bool.true_and] <;>
    rw [hb _ (by omega)] <;> interval_cases j <;> (repeat rw [BitVec.getLsbD_append]) <;> simp

def agesWord (r : Nat) : Word :=
  let p := BitVec.ofNat 64 (appendBars 0 (bars 5 142 r))
  p - (p <<< 8) - 0x0101010100#64

theorem ages_spec (s : BipWire.Short) (hr : (BipWire.short s).rank.toNat < 534017484) :
    let r := (BipWire.short s).rank.toNat
    let g := agesWord r
    ((g &&& 0x8080808080#64 = 0#64) ↔ (BipWire.expand s).isSome) ∧
    (∀ i : Fin 5, g.extractLsb' (8*i.val) 7 =
      BitVec.ofNat 7 (unrank 5 142 r)[4-i.val]!) := by
  dsimp only
  let r := (BipWire.short s).rank.toNat
  obtain ⟨a,b,c,d,e,he,hg⟩ := finish_five r hr
  have hs := unrank_sum_le 5 142 r
  rw [he] at hs
  simp only [List.sum_cons,List.sum_nil] at hs
  have ha : a<256 := by omega
  have hb : b<256 := by omega
  have hc : c<256 := by omega
  have hd : d<256 := by omega
  have he' : e<256 := by omega
  have hcode : (agesWord r).setWidth 40 =
      (BitVec.ofNat 8 e ++ BitVec.ofNat 8 d ++ BitVec.ofNat 8 c ++ BitVec.ofNat 8 b ++ BitVec.ofNat 8 a) := by
    change _ = _ at hg
    rw [show (agesWord r).setWidth 40 = BitVec.ofNat 40 (pack5 a b c d e) from hg]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat,toNat_append8,pack5,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,
      Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt hd,Nat.mod_eq_of_lt he']
    omega
  have hmask := mask _ _ _ _ _ _ hcode
  have hlane := lanes _ _ _ _ _ _ hcode
  change ((agesWord r &&& 0x8080808080#64 = 0#64) ↔ (BipWire.expand s).isSome) ∧ _
  constructor
  · have hcount : r < BipWire.rankCount := by
      simpa only [BipWire.rankCount,show Nat.choose 147 5=534017484 by rw [Nat.choose_eq_descFactorial_div_factorial]; decide] using hr
    change r < BipWire.rankCount at hcount
    rw [hmask]
    simp only [BitVec.lt_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,
      Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt hd,Nat.mod_eq_of_lt he']
    unfold BipWire.expand BipWire.expandFields
    change (_ ↔ (Option.map _ (if r<BipWire.rankCount then _ else _)).isSome)
    rw [if_pos hcount,he]
    by_cases valid : e<128 ∧ d<128 ∧ c<128 ∧ b<128 ∧ a<128 <;> simp [valid]
  · change ∀ i : Fin 5, (agesWord r).extractLsb' (8*i.val) 7 = BitVec.ofNat 7 (unrank 5 142 r)[4-i.val]!
    rw [he]
    intro i
    fin_cases i
    · simpa [getElem!_def] using hlane.1
    · simpa [getElem!_def] using hlane.2.1
    · simpa [getElem!_def] using hlane.2.2.1
    · simpa [getElem!_def] using hlane.2.2.2.1
    · simpa [getElem!_def] using hlane.2.2.2.2

theorem rank_bad (s : BipWire.Short) (hr : ¬ (BipWire.short s).rank.toNat < 534017484) :
    BipWire.expand s = none := by
  have hn : ¬ (BipWire.short s).rank.toNat < BipWire.rankCount := by
    simpa only [BipWire.rankCount,show Nat.choose 147 5=534017484 by rw [Nat.choose_eq_descFactorial_div_factorial]; decide] using hr
  simp [BipWire.expand,BipWire.expandFields,hn]

end ShrincsGolfCandidate.Wct5.Machine.BipVerifyAges
