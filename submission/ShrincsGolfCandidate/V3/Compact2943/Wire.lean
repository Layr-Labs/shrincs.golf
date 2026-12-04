import ShrincsGolf
import ShrincsGolfCandidate.V3.Compact2943.Counters

namespace ShrincsGolfCandidate.V3.Compact2943.Wire
open ShrincsGolf
set_option maxRecDepth 12000
set_option maxHeartbeats 800000
set_option exponentiation.threshold 30000
abbrev Long := Bytes 2944
abbrev Short := Bytes 2943
abbrev Prefix := BitVec 23296

def cut (lo hi : Nat) : BitVec (hi+lo) ≃ BitVec lo × BitVec hi where
  toFun x := (x.extractLsb' 0 lo,x.extractLsb' lo hi)
  invFun v := v.2 ++ v.1
  left_inv _ := BitVec.extractLsb'_append_extractLsb'
  right_inv _ := Prod.ext BitVec.extractLsb'_append_eq_right BitVec.extractLsb'_append_eq_left

def longSlices : BitVec 23552 ≃ BitVec 23296 × BitVec 41 × BitVec 23 × BitVec 44 × BitVec 23 × BitVec 23 × BitVec 22 × BitVec 16 × BitVec 55 × BitVec 9 :=
  ((cut 23296 256).trans (Equiv.prodCongr (Equiv.refl _) ((cut 41 215).trans (Equiv.prodCongr (Equiv.refl _) ((cut 23 192).trans (Equiv.prodCongr (Equiv.refl _) ((cut 44 148).trans (Equiv.prodCongr (Equiv.refl _) ((cut 23 125).trans (Equiv.prodCongr (Equiv.refl _) ((cut 23 102).trans (Equiv.prodCongr (Equiv.refl _) ((cut 22 80).trans (Equiv.prodCongr (Equiv.refl _) ((cut 16 64).trans (Equiv.prodCongr (Equiv.refl _) (cut 55 9)))))))))))))))))

def shortSlices : BitVec 23544 ≃ BitVec 23296 × BitVec 41 × BitVec 44 × BitVec 55 × BitVec 22 × BitVec 13 × BitVec 13 × BitVec 13 × BitVec 13 × BitVec 34 :=
  ((cut 23296 248).trans (Equiv.prodCongr (Equiv.refl _) ((cut 41 207).trans (Equiv.prodCongr (Equiv.refl _) ((cut 44 163).trans (Equiv.prodCongr (Equiv.refl _) ((cut 55 108).trans (Equiv.prodCongr (Equiv.refl _) ((cut 22 86).trans (Equiv.prodCongr (Equiv.refl _) ((cut 13 73).trans (Equiv.prodCongr (Equiv.refl _) ((cut 13 60).trans (Equiv.prodCongr (Equiv.refl _) ((cut 13 47).trans (Equiv.prodCongr (Equiv.refl _) (cut 13 34)))))))))))))))))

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
  group : BitVec 22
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

def Parts.raw (p : Parts) : Counters.Raw := ⟨p.c0.toNat,p.c1.toNat,p.c2.toNat,p.c3.toNat⟩
def packed (p : Parts) : ShortParts := ⟨p.lowNodes,p.w02,p.w13,p.bgs,
  (cut 3 22 p.f).2,Counters.encode p.raw⟩
def pack (w : Long) : Option Short :=
  let p := longView w
  if Counters.packable p.raw then some (compactView.symm (packed p)) else none

def inRange (r : Counters.Raw) : Prop := r.c0<2^23 ∧ r.c1<2^23 ∧ r.c2<2^23 ∧ r.c3<2^22
instance (r : Counters.Raw) : Decidable (inRange r) := by unfold inRange;infer_instance

def rebuild (q : ShortParts) (offset : BitVec 3) : Parts :=
  let r := Counters.decode q.counters
  ⟨q.lowNodes,q.w02,q.w13,q.bgs,(cut 3 22).symm (offset,q.group),
   BitVec.ofNat 23 r.c0,BitVec.ofNat 23 r.c1,BitVec.ofNat 23 r.c2,BitVec.ofNat 22 r.c3⟩

def usable (q : ShortParts) : Prop := Counters.valid q.counters ∧ inRange (Counters.decode q.counters)
instance (q : ShortParts) : Decidable (usable q) := by unfold usable;infer_instance

def restore (s : Short) (offset : BitVec 3) : Option Long :=
  let q := compactView s
  if usable q then some (longView.symm (rebuild q offset)) else none

private theorem inRange_raw (p : Parts) : inRange p.raw := ⟨p.c0.isLt,p.c1.isLt,p.c2.isLt,p.c3.isLt⟩

private theorem raw_rebuild (q : ShortParts) (offset : BitVec 3) (hr : inRange (Counters.decode q.counters)) :
    (rebuild q offset).raw = Counters.decode q.counters := by
  obtain ⟨a,b,c,d⟩ := hr
  simp only [Parts.raw,rebuild,BitVec.toNat_ofNat,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b,
    Nat.mod_eq_of_lt c,Nat.mod_eq_of_lt d]

theorem pack_restore (s : Short) (offset : BitVec 3) (w : Long) (hw : restore s offset=some w) : pack w=some s := by
  obtain ⟨q,rfl⟩ := compactView.symm.surjective s
  simp only [restore,Equiv.apply_symm_apply] at hw
  split at hw
  next hu =>
    obtain ⟨valid,range⟩ := hu
    injection hw with eq
    subst w
    have er := raw_rebuild q offset range
    have enc := Counters.encode_decode q.counters valid
    simp only [pack,Equiv.apply_symm_apply,er,if_pos (Counters.packable_decode q.counters valid)]
    unfold packed
    rw [er,enc]
    simp only [rebuild,Equiv.apply_symm_apply]
  next => contradiction

theorem restore_pack (w : Long) (good : Counters.packable (longView w).raw) :
    ∃ s, pack w = some s ∧ restore s ((cut 3 22 (longView w).f).1) = some w := by
  obtain ⟨p,rfl⟩ := longView.symm.surjective w
  simp only [Equiv.apply_symm_apply] at good ⊢
  refine ⟨compactView.symm (packed p), ?_, ?_⟩
  · simp only [pack,Equiv.apply_symm_apply,if_pos good]
  · have hp : usable (packed p) := by
      change Counters.valid (Counters.encode p.raw) ∧ inRange (Counters.decode (Counters.encode p.raw))
      exact ⟨Counters.valid_encode p.raw good,(Counters.decode_encode p.raw good).symm ▸ inRange_raw p⟩
    simp only [restore,Equiv.apply_symm_apply,if_pos hp]
    apply congrArg (fun v => some (longView.symm v))
    obtain ⟨x,a,b,t,f,c0,c1,c2,c3⟩ := p
    obtain ⟨⟨off,g⟩,rfl⟩ := (cut 3 22).symm.surjective f
    unfold rebuild packed
    dsimp only
    rw [Counters.decode_encode _ good]
    simp only [Parts.raw,Equiv.apply_symm_apply,BitVec.ofNat_toNat,BitVec.setWidth_eq]
end ShrincsGolfCandidate.V3.Compact2943.Wire
