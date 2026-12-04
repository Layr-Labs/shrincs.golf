import ShrincsGolf
import ShrincsGolfCandidate.V3.Compact2941.Counters

namespace ShrincsGolfCandidate.V3.Compact2941.Wire
open ShrincsGolf
set_option maxRecDepth 12000
set_option maxHeartbeats 800000
set_option exponentiation.threshold 30000
abbrev Long := Bytes 2944
abbrev Short := Bytes 2941
abbrev Prefix := BitVec 23296

def cut (lo hi : Nat) : BitVec (hi+lo) ≃ BitVec lo × BitVec hi where
  toFun x := (x.extractLsb' 0 lo,x.extractLsb' lo hi)
  invFun v := v.2 ++ v.1
  left_inv _ := BitVec.extractLsb'_append_extractLsb'
  right_inv _ := Prod.ext BitVec.extractLsb'_append_eq_right BitVec.extractLsb'_append_eq_left

def longSlices : BitVec 23552 ≃ BitVec 23296 × BitVec 41 × BitVec 23 × BitVec 44 × BitVec 23 × BitVec 23 × BitVec 22 × BitVec 16 × BitVec 55 × BitVec 9 :=
  ((cut 23296 256).trans (Equiv.prodCongr (Equiv.refl _) ((cut 41 215).trans (Equiv.prodCongr (Equiv.refl _) ((cut 23 192).trans (Equiv.prodCongr (Equiv.refl _) ((cut 44 148).trans (Equiv.prodCongr (Equiv.refl _) ((cut 23 125).trans (Equiv.prodCongr (Equiv.refl _) ((cut 23 102).trans (Equiv.prodCongr (Equiv.refl _) ((cut 22 80).trans (Equiv.prodCongr (Equiv.refl _) ((cut 16 64).trans (Equiv.prodCongr (Equiv.refl _) (cut 55 9)))))))))))))))))

def shortSlices : BitVec 23528 ≃ BitVec 23296 × BitVec 41 × BitVec 44 × BitVec 55 × BitVec 21 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 39 :=
  ((cut 23296 232).trans (Equiv.prodCongr (Equiv.refl _) ((cut 41 191).trans (Equiv.prodCongr (Equiv.refl _) ((cut 44 147).trans (Equiv.prodCongr (Equiv.refl _) ((cut 55 92).trans (Equiv.prodCongr (Equiv.refl _) ((cut 21 71).trans (Equiv.prodCongr (Equiv.refl _) ((cut 8 63).trans (Equiv.prodCongr (Equiv.refl _) ((cut 8 55).trans (Equiv.prodCongr (Equiv.refl _) ((cut 8 47).trans (Equiv.prodCongr (Equiv.refl _) (cut 8 39)))))))))))))))))

structure Parts where
  lowNodes : Prefix
  w02 : BitVec 41
  w13 : BitVec 44
  bgs : BitVec 55
  f : BitVec 25
  c0 : BitVec 23
  c1 : BitVec 23
  c2 : BitVec 23
  c3 : BitVec 22

def longView : Long ≃ Parts where
  toFun s := let (p,a,c0,b,c1,c2,c3,lo,t,hi) := longSlices s
             ⟨p,a,b,t,(cut 16 9).symm (lo,hi),c0,c1,c2,c3⟩
  invFun v := let (lo,hi) := cut 16 9 v.f
              longSlices.symm (v.lowNodes,v.w02,v.c0,v.w13,v.c1,v.c2,v.c3,lo,v.bgs,hi)
  left_inv s := by
    obtain ⟨⟨p,a,c0,b,c1,c2,c3,lo,t,hi⟩,rfl⟩ := longSlices.symm.surjective s
    simp only [Equiv.apply_symm_apply]
  right_inv v := by
    obtain ⟨x,a,b,t,f,c0,c1,c2,c3⟩ := v
    obtain ⟨⟨lo,hi⟩,rfl⟩ := (cut 16 9).symm.surjective f
    simp only [Equiv.apply_symm_apply]

structure ShortParts where
  lowNodes : Prefix
  w02 : BitVec 41
  w13 : BitVec 44
  bgs : BitVec 55
  group : BitVec 21
  counters : Counters.Packed

def compactView : Short ≃ ShortParts where
  toFun s := let (p,a,b,t,g,c0,c1,c2,c3,u) := shortSlices s
             ⟨p,a,b,t,g,⟨c0,c1,c2,c3,u⟩⟩
  invFun v := shortSlices.symm (v.lowNodes,v.w02,v.w13,v.bgs,v.group,
    v.counters.l0,v.counters.l1,v.counters.l2,v.counters.l3,v.counters.mixed)
  left_inv s := by
    obtain ⟨⟨p,a,b,t,g,c0,c1,c2,c3,u⟩,rfl⟩ := shortSlices.symm.surjective s
    simp only [Equiv.apply_symm_apply]
  right_inv v := by cases v;simp only [Equiv.apply_symm_apply]


structure Offsets where
  f : Fin 16
  c0 : Fin 16
  c1 : Fin 16
  c2 : Fin 16
  c3 : Fin 8

def Parts.grouped (p : Parts) : Counters.Raw :=
  ⟨p.c0.toNat/16,p.c1.toNat/16,p.c2.toNat/16,p.c3.toNat/8⟩

def inRange (r : Counters.Raw) : Prop :=
  16*(r.c0+1) ≤ 2^23 ∧ 16*(r.c1+1) ≤ 2^23 ∧
  16*(r.c2+1) ≤ 2^23 ∧ 8*(r.c3+1) ≤ 2^22
instance (r : Counters.Raw) : Decidable (inRange r) := by unfold inRange;infer_instance

def fits (p : Parts) : Prop :=
  p.f.toNat / 16 < 2^21 ∧ Counters.packable p.grouped ∧ inRange p.grouped
instance (p : Parts) : Decidable (fits p) := by unfold fits;infer_instance

def offsets (p : Parts) : Offsets :=
  ⟨⟨p.f.toNat % 16, Nat.mod_lt _ (by decide)⟩, ⟨p.c0.toNat % 16, Nat.mod_lt _ (by decide)⟩,
   ⟨p.c1.toNat % 16, Nat.mod_lt _ (by decide)⟩, ⟨p.c2.toNat % 16, Nat.mod_lt _ (by decide)⟩,
   ⟨p.c3.toNat % 8, Nat.mod_lt _ (by decide)⟩⟩

def packed (p : Parts) : ShortParts :=
  ⟨p.lowNodes,p.w02,p.w13,p.bgs,BitVec.ofNat 21 (p.f.toNat / 16),Counters.encode p.grouped⟩

def pack (w : Long) : Option Short :=
  let p := longView w
  if fits p then some (compactView.symm (packed p)) else none

def rebuild (q : ShortParts) (o : Offsets) : Parts :=
  let r := Counters.decode q.counters
  ⟨q.lowNodes,q.w02,q.w13,q.bgs,BitVec.ofNat 25 (16*q.group.toNat+o.f.val),
   BitVec.ofNat 23 (16*r.c0+o.c0.val),BitVec.ofNat 23 (16*r.c1+o.c1.val),
   BitVec.ofNat 23 (16*r.c2+o.c2.val),BitVec.ofNat 22 (8*r.c3+o.c3.val)⟩

def usable (q : ShortParts) : Prop := Counters.valid q.counters ∧ inRange (Counters.decode q.counters)
instance (q : ShortParts) : Decidable (usable q) := by unfold usable;infer_instance

def restore (s : Short) (o : Offsets) : Option Long :=
  let q := compactView s
  if usable q then some (longView.symm (rebuild q o)) else none

private theorem group_rebuild (q : ShortParts) (o : Offsets) :
    (rebuild q o).f.toNat / 16 = q.group.toNat := by
  have hg := q.group.isLt
  have ho := o.f.isLt
  have small : 16*q.group.toNat + o.f.val < 2^25 := by omega
  simp only [rebuild,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  omega

private theorem raw_rebuild (q : ShortParts) (o : Offsets) (hr : inRange (Counters.decode q.counters)) :
    (rebuild q o).grouped = Counters.decode q.counters := by
  obtain ⟨a,b,c,d⟩ := hr
  have x0 := o.c0.isLt
  have x1 := o.c1.isLt
  have x2 := o.c2.isLt
  have x3 := o.c3.isLt
  cases e : Counters.decode q.counters with
  | mk v0 v1 v2 v3 =>
    rw [e] at a b c d
    dsimp only at a b c d
    have s0 : 16*v0+o.c0.val < 2^23 := by omega
    have s1 : 16*v1+o.c1.val < 2^23 := by omega
    have s2 : 16*v2+o.c2.val < 2^23 := by omega
    have s3 : 8*v3+o.c3.val < 2^22 := by omega
    simp only [rebuild,Parts.grouped,e,BitVec.toNat_ofNat,Counters.Raw.mk.injEq,
      Nat.mod_eq_of_lt s0,Nat.mod_eq_of_lt s1,Nat.mod_eq_of_lt s2,Nat.mod_eq_of_lt s3]
    omega

theorem pack_restore (s : Short) (o : Offsets) (w : Long) (hw : restore s o = some w) : pack w = some s := by
  obtain ⟨q,rfl⟩ := compactView.symm.surjective s
  simp only [restore,Equiv.apply_symm_apply] at hw
  split at hw
  next ok =>
    obtain ⟨good,range⟩ := ok
    injection hw with he
    subst w
    have hf := group_rebuild q o
    have hw := raw_rebuild q o range
    have hab : fits (rebuild q o) := by
      unfold fits
      rw [hf,hw]
      exact ⟨q.group.isLt,Counters.packable_decode _ good,range⟩
    simp only [pack,Equiv.apply_symm_apply,if_pos hab]
    unfold packed
    rw [hf,hw,Counters.encode_decode q.counters good]
    cases q
    simp only [rebuild,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  next => contradiction

theorem fits_of_packable (p : Parts) (h : Counters.packable p.grouped) : fits p := by
  refine ⟨?_,h,?_⟩
  · have := p.f.isLt
    omega
  · have h0 := p.c0.isLt
    have h1 := p.c1.isLt
    have h2 := p.c2.isLt
    have h3 := p.c3.isLt
    unfold inRange Parts.grouped
    dsimp only
    omega

theorem fits_iff_grouped (p : Parts) : fits p ↔ Counters.packable p.grouped :=
  ⟨fun h => h.2.1, fits_of_packable p⟩

theorem restore_pack (w : Long) (good : fits (longView w)) :
    ∃ s, pack w = some s ∧ restore s (offsets (longView w)) = some w := by
  obtain ⟨p,rfl⟩ := longView.symm.surjective w
  simp only [Equiv.apply_symm_apply] at good ⊢
  obtain ⟨hf,hc,hr⟩ := good
  refine ⟨compactView.symm (packed p), ?_, ?_⟩
  · simp only [pack,Equiv.apply_symm_apply,if_pos (show fits p from ⟨hf,hc,hr⟩)]
  · have usableP : usable (packed p) := by
      change Counters.valid (Counters.encode p.grouped) ∧ inRange (Counters.decode (Counters.encode p.grouped))
      rw [Counters.decode_encode _ hc]
      exact ⟨Counters.valid_encode _ hc,hr⟩
    simp only [restore,Equiv.apply_symm_apply,if_pos usableP]
    apply congrArg (fun v => some (longView.symm v))
    unfold rebuild packed
    dsimp only
    rw [Counters.decode_encode _ hc]
    cases p with
    | mk nodeWords w02 w13 bgs f c0 c1 c2 c3 =>
      dsimp only at hf
      simp only [Parts.grouped,offsets,Parts.mk.injEq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hf]
      have hF := f.isLt
      have h0 := c0.isLt
      have h1 := c1.isLt
      have h2 := c2.isLt
      have h3 := c3.isLt
      repeat' constructor
      all_goals first | rfl | (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega)

end ShrincsGolfCandidate.V3.Compact2941.Wire
