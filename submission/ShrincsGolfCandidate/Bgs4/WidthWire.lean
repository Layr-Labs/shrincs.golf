import ShrincsGolfCandidate.Bgs4.WidthBits
import ShrincsGolfCandidate.Bgs4.WidthRank

namespace ShrincsGolfCandidate.Bgs4.WidthWire
open ShrincsGolf WidthCounter
set_option exponentiation.threshold 30000
abbrev Long := Bytes S_BYTES
abbrev Short := Bytes 2989
abbrev Prefix := BitVec 23680

def long : Long ≃ Prefix × BitVec 184 × BitVec 120 :=
  (cut 23680 304).trans (Equiv.prodCongr (Equiv.refl _) (cut 184 120))

def short : Short ≃ Prefix × BitVec 119 × BitVec 113 :=
  (cut 23680 232).trans (Equiv.prodCongr (Equiv.refl _) (cut 119 113))

/-- The verifier consumes exactly the wide openings, checks every leftover bit is zero,
    and rejects counter indices outside the signing simplex. -/
def Readable (mask : List Bool) (s : Short) : Prop :=
  let (_,h,c) := short s
  mask.length=184 ∧ WidthBits.lanes mask ≤119 ∧ h.toNat < 2^WidthBits.lanes mask ∧ rankField c < 1820

def Packable (mask : List Bool) (s : Long) : Prop :=
  let (_,h,c) := long s
  mask.length=184 ∧ WidthBits.lanes mask ≤119 ∧ WidthBits.clean mask h.toNat ∧ FitsTail c

instance (m : List Bool) (s : Short) : Decidable (Readable m s) := by unfold Readable; infer_instance
instance (c : BitVec 120) : Decidable (FitsTail c) := by unfold FitsTail; infer_instance
instance (m : List Bool) (s : Long) : Decidable (Packable m s) := by unfold Packable; infer_instance

def compress (m : List Bool) (s : Long) : Short :=
  let (p,h,c) := long s
  short.symm (p,BitVec.ofNat 119 (WidthBits.gather m h.toNat),packTail c)

def expand (m : List Bool) (s : Short) : Long :=
  let (p,h,c) := short s
  long.symm (p,BitVec.ofNat 184 (WidthBits.scatter m h.toNat),longTail (decoded c))

def pack (m : List Bool) (s : Long) : Option Short := if Packable m s then some (compress m s) else none
def unpack (m : List Bool) (s : Short) : Option Long := if Readable m s then some (expand m s) else none

private theorem gather_fits (m : List Bool) (n : Nat) (ha : WidthBits.lanes m ≤ 119) :
    WidthBits.gather m n < 2^119 :=
  (WidthBits.gather_lt _ _).trans_le (Nat.pow_le_pow_right (by decide) ha)

private theorem scatter_fits (m : List Bool) (n : Nat) (ha : m.length = 184) :
    WidthBits.scatter m n < 2^184 := ha ▸ WidthBits.scatter_lt _ _

theorem read_compress (m : List Bool) (s : Long) (hs : Packable m s) : Readable m (compress m s) := by
  obtain ⟨⟨p,h,c⟩,rfl⟩ := long.symm.surjective s
  simp only [Packable,Equiv.apply_symm_apply] at hs
  obtain ⟨hm,hl,_,hc⟩ := hs
  simp only [Readable,compress,Equiv.apply_symm_apply,BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (gather_fits m h.toNat hl)]
  exact ⟨hm,hl,WidthBits.gather_lt _ _,pack_rank _ hc⟩

theorem write_expand (m : List Bool) (s : Short) (hs : Readable m s) : Packable m (expand m s) := by
  obtain ⟨⟨p,h,c⟩,rfl⟩ := short.symm.surjective s
  simp only [Readable,Equiv.apply_symm_apply] at hs
  obtain ⟨hm,hl,_,hc⟩ := hs
  simp only [Packable,expand,Equiv.apply_symm_apply,BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (scatter_fits m h.toNat hm)]
  exact ⟨hm,hl,WidthBits.clean_scatter _ _,(fit_decode _).mpr hc⟩

theorem expand_compress (m : List Bool) (s : Long) (hs : Packable m s) : expand m (compress m s) = s := by
  obtain ⟨⟨p,h,c⟩,rfl⟩ := long.symm.surjective s
  simp only [Packable,Equiv.apply_symm_apply] at hs
  obtain ⟨_,hl,hh,hc⟩ := hs
  simp only [expand,compress,Equiv.apply_symm_apply,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (gather_fits m h.toNat hl),WidthBits.scatter_gather _ _ hh,unpack_fit _ hc,
    BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem compress_expand (m : List Bool) (s : Short) (hs : Readable m s) : compress m (expand m s) = s := by
  obtain ⟨⟨p,h,c⟩,rfl⟩ := short.symm.surjective s
  simp only [Readable,Equiv.apply_symm_apply] at hs
  obtain ⟨hm,_,hh,_⟩ := hs
  simp only [expand,compress,Equiv.apply_symm_apply,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (scatter_fits m h.toNat hm),WidthBits.gather_scatter _ _ hh,join_decode,
    BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem roundtrip (m : List Bool) (s : Long) (h : Packable m s) : unpack m (compress m s) = some s := by
  rw [unpack,if_pos (read_compress _ _ h),expand_compress _ _ h]

theorem canonical (m : List Bool) (s : Short) (h : Readable m s) : pack m (expand m s) = some s := by
  rw [pack,if_pos (write_expand _ _ h),compress_expand _ _ h]

end ShrincsGolfCandidate.Bgs4.WidthWire
