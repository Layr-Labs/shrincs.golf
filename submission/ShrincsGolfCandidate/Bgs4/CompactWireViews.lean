import ShrincsGolfCandidate.Bgs4.CompactWire

namespace ShrincsGolfCandidate.Bgs4.CompactWire
open ShrincsGolf Scheme
set_option maxRecDepth 8000
set_option exponentiation.threshold 30000

private theorem low_bit {n m : Nat} (lo : BitVec n) (hi : BitVec m) (k : Nat) (hk : k<n) :
    (hi ++ lo).getLsbD k=lo.getLsbD k := by
  rw [BitVec.getLsbD_append,if_pos hk]

private theorem low_cut {n : Nat} (w : BitVec n) (k m : Nat) (hk : k<m) :
    (w.extractLsb' 0 m).getLsbD k=w.getLsbD k := by
  rw [BitVec.getLsbD_extractLsb',show decide (k<m)=true from decide_eq_true hk]
  simp

private theorem subcut {n : Nat} (w : BitVec n) (i sz j len : Nat) (le : j+len≤sz) :
    (w.extractLsb' i sz).extractLsb' j len = w.extractLsb' (i+j) len := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_extractLsb',hk,decide_true,Bool.true_and,
    show j+k<sz by omega,Nat.add_assoc]

theorem pack_prefix (w : Long) (k : Nat) (hk : k<23736) : (pack w).getLsbD k=w.getLsbD k := by
  change ((packTail ((cut 23736 120 w).2)) ++ w.extractLsb' 0 23736).getLsbD k=_
  exact (low_bit _ _ k hk).trans (low_cut _ k 23736 hk)

theorem expand_prefix (s : Short) (k : Nat) (hk : k<23736) : (expand s).getLsbD k=s.getLsbD k := by
  change (longTail (decoded ((cut 23736 112 s).2)) ++ s.extractLsb' 0 23736).getLsbD k=_
  exact (low_bit _ _ k hk).trans (low_cut _ k 23736 hk)

theorem raw_eq (w : Long) (p : ParsedSig) (dec : decodeSig w=some p) :
    raw ((cut 23736 120 w).2) = (p.ctrFts.toNat,(p.ctrsHt ⟨0,by decide⟩).toNat,(p.ctrsHt ⟨1,by decide⟩).toNat,
      (p.ctrsHt ⟨2,by decide⟩).toNat,(p.ctrsHt ⟨3,by decide⟩).toNat) := by
  unfold decodeSig at dec
  split at dec
  · simp at dec
  injection dec with hp
  subst p
  let V := w.extractLsb' 23736 120
  change raw V = ((w.extractLsb' 23736 26).toNat,
    ((w.extractLsb' 23762 23).setWidth 24).toNat,((w.extractLsb' 23785 23).setWidth 24).toNat,
    (w.extractLsb' 23808 24).toNat,(w.extractLsb' 23832 24).toNat)
  change (((w.extractLsb' 23736 120).extractLsb' 0 26).toNat,
    (((w.extractLsb' 23736 120).extractLsb' 26 94).extractLsb' 0 23).toNat,
    ((((w.extractLsb' 23736 120).extractLsb' 26 94).extractLsb' 23 71).extractLsb' 0 23).toNat,
    (((((w.extractLsb' 23736 120).extractLsb' 26 94).extractLsb' 23 71).extractLsb' 23 48).extractLsb' 0 24).toNat,
    (((((w.extractLsb' 23736 120).extractLsb' 26 94).extractLsb' 23 71).extractLsb' 23 48).extractLsb' 24 24).toNat) = _
  simp (disch:=decide) only [subcut]
  have ba : (w.extractLsb' 23762 23).toNat < 2^24 := (w.extractLsb' 23762 23).isLt.trans_le (by decide)
  have bb : (w.extractLsb' 23785 23).toNat < 2^24 := (w.extractLsb' 23785 23).isLt.trans_le (by decide)
  rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth,Nat.mod_eq_of_lt ba,Nat.mod_eq_of_lt bb]

theorem pack_tail_encoded (p : ParsedSig) (hp : Encodable p) :
    (pack (encodeSig p)).extractLsb' 23736 112 = tail p.ctrFts.toNat (p.ctrsHt ⟨0,by decide⟩).toNat
      (p.ctrsHt ⟨1,by decide⟩).toNat (p.ctrsHt ⟨2,by decide⟩).toNat (p.ctrsHt ⟨3,by decide⟩).toNat := by
  have dec := raw_eq _ p (decodeSig_encodeSig p hp)
  change (packTail ((cut 23736 120 (encodeSig p)).2) ++ (cut 23736 120 (encodeSig p)).1).extractLsb' 23736 112=_
  rw [BitVec.extractLsb'_append_eq_left]
  unfold packTail
  rw [dec]

theorem long_decoded (v : BitVec 112) : raw (longTail (decoded v)) = decoded v := by
  obtain ⟨⟨f,a,b,c,d,r⟩,rfl⟩ := compact.symm.surjective v
  let h := CompactColex.decode r.toNat
  have bound := (CompactColex.decode_spec r.toNat (r.isLt.trans_le (by decide))).1
  change h.h3+(h.h2+(h.h1+(h.h0+0)))≤13 at bound
  have h0 := f.isLt
  have h1 := a.isLt
  have h2 := b.isLt
  have h3 := c.isLt
  have h4 := d.isLt
  simp only [decoded,Equiv.apply_symm_apply,longTail,raw,BitVec.toNat_ofNat,Prod.mk.injEq]
  change f.toNat%2^26=f.toNat ∧ (524288*h.h0+a.toNat)%2^23=_ ∧
    (524288*h.h1+b.toNat)%2^23=_ ∧ (524288*h.h2+c.toNat)%2^24=_ ∧ (524288*h.h3+d.toNat)%2^24=_
  exact ⟨Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)⟩

theorem decode_fields (s : Short) (p : ParsedSig) (hp : decodeSig (expand s)=some p) :
    decoded (s.extractLsb' 23736 112) = (p.ctrFts.toNat,(p.ctrsHt ⟨0,by decide⟩).toNat,(p.ctrsHt ⟨1,by decide⟩).toNat,
      (p.ctrsHt ⟨2,by decide⟩).toNat,(p.ctrsHt ⟨3,by decide⟩).toNat) := by
  have h := raw_eq (expand s) p hp
  simp only [expand,Equiv.apply_symm_apply,long_decoded] at h
  exact h
end ShrincsGolfCandidate.Bgs4.CompactWire
