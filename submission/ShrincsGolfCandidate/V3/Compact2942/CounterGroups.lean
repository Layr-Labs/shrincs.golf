import Mathlib.Data.BitVec

namespace ShrincsGolfCandidate.V3.Compact2942.CounterGroups

/-- Group indices for the four hypertree layers and the message digest. -/
structure Groups where
  layer0 : Nat
  layer1 : Nat
  layer2 : Nat
  layer3 : Nat
  message : Nat
  deriving DecidableEq

/-- The signer packs directly from the five group indices. All intermediates
in the high rank fit an RV64 register for the honest windows. -/
def highRank (g : Groups) : Nat :=
  g.layer0 / 4096 + 193 * (g.layer1 / 4096 + 230 * (g.layer2 / 4096 +
    229 * (g.layer3 / 4096 + 143 * (g.message / 4096))))

structure Fields where
  low0 : BitVec 12
  low1 : BitVec 12
  low2 : BitVec 12
  low3 : BitVec 12
  lowMessage : BitVec 12
  rank : BitVec 40
  deriving DecidableEq

def pack (g : Groups) : Fields :=
  ⟨BitVec.ofNat 12 g.layer0, BitVec.ofNat 12 g.layer1, BitVec.ofNat 12 g.layer2,
   BitVec.ofNat 12 g.layer3, BitVec.ofNat 12 g.message, BitVec.ofNat 40 (highRank g)⟩

def unpack (f : Fields) : Groups :=
  let r := f.rank.toNat
  ⟨f.low0.toNat + 4096*(r%193), f.low1.toNat + 4096*(r/193%230),
   f.low2.toNat + 4096*(r/193/230%229), f.low3.toNat + 4096*(r/193/230/229%143),
   f.lowMessage.toNat + 4096*(r/193/230/229/143)⟩

/-- Honest windows are sufficient conditions for lossless packing. -/
def Fits (g : Groups) : Prop :=
  g.layer0 < 4096*193 ∧ g.layer1 < 4096*230 ∧ g.layer2 < 4096*229 ∧
  g.layer3 < 4096*143 ∧ g.message < 4096*747

private theorem splitLow (lo base hi : Nat) (h : lo < base) :
    (lo + base*hi) % base = lo := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
private theorem splitHigh (lo base hi : Nat) (h : lo < base) :
    (lo + base*hi) / base = hi := by
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h, Nat.zero_add]

theorem unpack_pack (g : Groups) (h : Fits g) : unpack (pack g) = g := by
  rcases g with ⟨a,b,c,d,e⟩
  rcases h with ⟨ha,hb,hc,hd,he⟩
  dsimp only at ha hb hc hd he
  have a' : a/4096 < 193 := by omega
  have b' : b/4096 < 230 := by omega
  have c' : c/4096 < 229 := by omega
  have d' : d/4096 < 143 := by omega
  have e' : e/4096 < 747 := by omega
  have small : highRank ⟨a,b,c,d,e⟩ < 2^40 := by dsimp [highRank]; omega
  simp only [unpack,pack,BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  simp only [highRank, show 2^12 = 4096 by decide,
    splitLow _ _ _ a',splitHigh _ _ _ a',splitLow _ _ _ b',splitHigh _ _ _ b',
    splitLow _ _ _ c',splitHigh _ _ _ c',splitLow _ _ _ d',splitHigh _ _ _ d',
    Nat.mod_add_div]

/-- The top quotient uses every remaining rank. Even the last, partial
message-group row re-encodes to its exact 100 input bits. -/
theorem pack_unpack (f : Fields) : pack (unpack f) = f := by
  rcases f with ⟨a,b,c,d,e,r⟩
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  have he := e.isLt
  have hr := r.isLt
  simp only [pack,unpack,highRank,Fields.mk.injEq]
  repeat' apply And.intro
  all_goals
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
  all_goals first
    | exact splitLow _ _ _ ha
    | exact splitLow _ _ _ hb
    | exact splitLow _ _ _ hc
    | exact splitLow _ _ _ hd
    | exact splitLow _ _ _ he
    | simp only [splitHigh _ _ _ ha,splitHigh _ _ _ hb,splitHigh _ _ _ hc,
        splitHigh _ _ _ hd,splitHigh _ _ _ he,Nat.mod_add_div,Nat.mod_eq_of_lt hr]

/-- Every last trial of a decoded group stays within the donor counter width. -/
theorem expanded_widths (f : Fields) :
    8*(unpack f).layer0 + 7 < 2^23 ∧ 7*(unpack f).layer1 + 6 < 2^23 ∧
    7*(unpack f).layer2 + 6 < 2^23 ∧ 7*(unpack f).layer3 + 6 < 2^22 ∧
    7*(unpack f).message + 6 < 2^25 := by
  have h0 := f.low0.isLt
  have h1 := f.low1.isLt
  have h2 := f.low2.isLt
  have h3 := f.low3.isLt
  have hm := f.lowMessage.isLt
  have hr := f.rank.isLt
  simp only [unpack]
  omega

private def split (lo hi : Nat) : BitVec (hi+lo) ≃ BitVec lo × BitVec hi where
  toFun x := (x.extractLsb' 0 lo, x.extractLsb' lo hi)
  invFun v := v.2 ++ v.1
  left_inv _ := BitVec.extractLsb'_append_extractLsb'
  right_inv _ := Prod.ext BitVec.extractLsb'_append_eq_right BitVec.extractLsb'_append_eq_left

private def lowAndRest (bits : Nat) {α : Type} (rest : BitVec bits ≃ α) :
    BitVec (bits+12) ≃ BitVec 12 × α :=
  (split 12 bits).trans (Equiv.prodCongr (Equiv.refl _) rest)

def wire : BitVec 100 ≃ Fields :=
  (lowAndRest 88 (lowAndRest 76 (lowAndRest 64 (lowAndRest 52 (split 12 40))))).trans
    { toFun := fun ⟨a,b,c,d,e,r⟩ => ⟨a,b,c,d,e,r⟩
      invFun := fun f => ⟨f.low0,f.low1,f.low2,f.low3,f.lowMessage,f.rank⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end ShrincsGolfCandidate.V3.Compact2942.CounterGroups
