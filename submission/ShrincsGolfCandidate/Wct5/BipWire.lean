import ShrincsGolf
import ShrincsGolfCandidate.Wct5.BipCombinadic

namespace ShrincsGolfCandidate.Wct5.BipWire
open ShrincsGolf
open scoped BigOperators
set_option maxRecDepth 5000
set_option maxHeartbeats 600000

abbrev Old := Bytes 3424
abbrev Short := Bytes 3423

private def cat {A B : Type} {a b : Nat} (e : A ≃ BitVec a) (f : B ≃ BitVec b) :
    (A × B) ≃ BitVec (b+a) where
  toFun p := f p.2 ++ e p.1
  invFun w := (e.symm (w.extractLsb' 0 a), f.symm (w.extractLsb' a b))
  left_inv p := by simp only [BitVec.extractLsb'_append_eq_right,BitVec.extractLsb'_append_eq_left,
    Equiv.symm_apply_apply,Prod.mk.eta]
  right_inv w := by simp only [Equiv.apply_symm_apply,BitVec.extractLsb'_append_extractLsb']

structure Full where
  front : BitVec 27205
  skip0 : BitVec 1
  middle : BitVec 11
  skip1 : BitVec 1
  lastHi : BitVec 34
  c0 : BitVec 23
  c1 : BitVec 23
  c2 : BitVec 23
  c3 : BitVec 23
  c4 : BitVec 23
  f : BitVec 25

private def fullFields : Full ≃ (BitVec 27205 × BitVec 1 × BitVec 11 × BitVec 1 × BitVec 34 × BitVec 23 × BitVec 23 × BitVec 23 × BitVec 23 × BitVec 23 × BitVec 25) where
  toFun x := ⟨x.front,x.skip0,x.middle,x.skip1,x.lastHi,x.c0,x.c1,x.c2,x.c3,x.c4,x.f⟩
  invFun | ⟨front,skip0,middle,skip1,lastHi,c0,c1,c2,c3,c4,f⟩ => ⟨front,skip0,middle,skip1,lastHi,c0,c1,c2,c3,c4,f⟩
  left_inv x := by cases x; rfl
  right_inv x := by rcases x with ⟨front,skip0,middle,skip1,lastHi,c0,c1,c2,c3,c4,f⟩; rfl

def fullLayout : Full ≃ Old := fullFields.trans (cat (a:=27205) (b:=187) (Equiv.refl (BitVec 27205)) (cat (a:=1) (b:=186) (Equiv.refl (BitVec 1)) (cat (a:=11) (b:=175) (Equiv.refl (BitVec 11)) (cat (a:=1) (b:=174) (Equiv.refl (BitVec 1)) (cat (a:=34) (b:=140) (Equiv.refl (BitVec 34)) (cat (a:=23) (b:=117) (Equiv.refl (BitVec 23)) (cat (a:=23) (b:=94) (Equiv.refl (BitVec 23)) (cat (a:=23) (b:=71) (Equiv.refl (BitVec 23)) (cat (a:=23) (b:=48) (Equiv.refl (BitVec 23)) (cat (a:=23) (b:=25) (Equiv.refl (BitVec 23)) (Equiv.refl (BitVec 25))))))))))))
def full (w : Old) : Full := fullLayout.symm w

structure Packed where
  front : BitVec 27205
  middle : BitVec 11
  lastHi : BitVec 34
  f : BitVec 25
  lo0 : BitVec 16
  lo1 : BitVec 16
  lo2 : BitVec 16
  lo3 : BitVec 16
  lo4 : BitVec 16
  rank : BitVec 29

private def shortFields : Packed ≃ (BitVec 27205 × BitVec 11 × BitVec 34 × BitVec 25 × BitVec 16 × BitVec 16 × BitVec 16 × BitVec 16 × BitVec 16 × BitVec 29) where
  toFun x := ⟨x.front,x.middle,x.lastHi,x.f,x.lo0,x.lo1,x.lo2,x.lo3,x.lo4,x.rank⟩
  invFun | ⟨front,middle,lastHi,f,lo0,lo1,lo2,lo3,lo4,rank⟩ => ⟨front,middle,lastHi,f,lo0,lo1,lo2,lo3,lo4,rank⟩
  left_inv x := by cases x; rfl
  right_inv x := by rcases x with ⟨front,middle,lastHi,f,lo0,lo1,lo2,lo3,lo4,rank⟩; rfl

def shortLayout : Packed ≃ Short := shortFields.trans (cat (a:=27205) (b:=179) (Equiv.refl (BitVec 27205)) (cat (a:=11) (b:=168) (Equiv.refl (BitVec 11)) (cat (a:=34) (b:=134) (Equiv.refl (BitVec 34)) (cat (a:=25) (b:=109) (Equiv.refl (BitVec 25)) (cat (a:=16) (b:=93) (Equiv.refl (BitVec 16)) (cat (a:=16) (b:=77) (Equiv.refl (BitVec 16)) (cat (a:=16) (b:=61) (Equiv.refl (BitVec 16)) (cat (a:=16) (b:=45) (Equiv.refl (BitVec 16)) (cat (a:=16) (b:=29) (Equiv.refl (BitVec 16)) (Equiv.refl (BitVec 29)))))))))))
def short (w : Short) : Packed := shortLayout.symm w


def rawHt (w : Old) (i : Fin 5) : BitVec 23 := w.extractLsb' (27252+23*i.val) 23
def rawF (w : Old) : BitVec 25 := w.extractLsb' 27367 25
def high (w : Old) (i : Fin 5) := (rawHt w i).toNat / 65536
def Fits (w : Old) : Prop :=
  w.getLsbD 27205=false ∧ w.getLsbD 27217=false ∧ (∑ i : Fin 5,high w i)≤142

private def hiOf (c : BitVec 23) : Nat := c.toNat / 65536
private def loOf (c : BitVec 23) := c.extractLsb' 0 16
private def merge (hi : Nat) (lo : BitVec 16) : BitVec 23 := BitVec.ofNat 7 hi ++ lo
private theorem hi_bound (c : BitVec 23) : hiOf c<128 := by
  have := c.isLt; unfold hiOf; omega

private theorem merge_parts (c : BitVec 23) : merge (hiOf c) (loOf c) = c := by
  have up : BitVec.ofNat 7 (hiOf c) = c.extractLsb' 16 7 := by
    apply BitVec.eq_of_toNat_eq
    simp only [hiOf,BitVec.toNat_ofNat,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]

  rw [merge,up,loOf,BitVec.extractLsb'_append_extractLsb']

private theorem separate_hi (k : Nat) (lo : BitVec 16) (hk : k<128) : hiOf (merge k lo)=k := by
  rw [hiOf,merge,BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt lo.isLt,Nat.shiftLeft_eq,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt hk]
  have h := lo.isLt
  omega
private theorem separate_lo (k : Nat) (lo : BitVec 16) : loOf (merge k lo)=lo :=
  BitVec.extractLsb'_append_eq_right

def Full.ages (a : Full) : List Nat :=
  [hiOf a.c4,hiOf a.c3,hiOf a.c2,hiOf a.c1,hiOf a.c0]

def Full.fits (a : Full) : Prop := a.skip0=0 ∧ a.skip1=0 ∧ a.ages.sum≤142
instance (a : Full) : Decidable a.fits := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def rankCount : Nat := Nat.choose 147 5
theorem rankCount_lt : rankCount < 2^29 := by
  unfold rankCount; rw [Nat.choose_eq_descFactorial_div_factorial]; decide

def packFields (a : Full) : Packed :=
  ⟨a.front,a.middle,a.lastHi,a.f,loOf a.c0,loOf a.c1,loOf a.c2,loOf a.c3,loOf a.c4,
    BitVec.ofNat 29 (BipGrid.rank a.ages)⟩

def restoreFields (a : Packed) (h0 h1 h2 h3 h4 : Nat) : Full :=
  ⟨a.front,0,a.middle,0,a.lastHi,merge h0 a.lo0,merge h1 a.lo1,merge h2 a.lo2,
    merge h3 a.lo3,merge h4 a.lo4,a.f⟩

def expandFields (p : Packed) : Option Full :=
  if p.rank.toNat<rankCount then
    match BipGrid.unrank 5 142 p.rank.toNat with
    | [h0,h1,h2,h3,h4] =>
      if h0<128 ∧ h1<128 ∧ h2<128 ∧ h3<128 ∧ h4<128 then some (restoreFields p h4 h3 h2 h1 h0)
      else none
    | _ => none
  else none

def pack (w : Old) : Option Short :=
  if (full w).fits then some (shortLayout (packFields (full w))) else none

def expand (s : Short) : Option Old := (expandFields (short s)).map fullLayout

private theorem grid_bound (a : Full) (hs : a.ages.sum≤142) : BipGrid.rank a.ages < rankCount := by
  have hh := BipGrid.rank_lt a.ages
  have hn : a.ages.length = 5 := rfl
  rw [hn] at hh
  exact hh.trans_le (Nat.choose_le_choose 5 (by omega : a.ages.sum+5≤147))

private theorem expandFields_pack (a : Full) (ha : a.fits) : expandFields (packFields a) = some a := by
  have hr := grid_bound a ha.2.2
  have h29 := hr.trans rankCount_lt
  have eq : (packFields a).rank.toNat = BipGrid.rank a.ages := Nat.mod_eq_of_lt h29
  rw [expandFields,eq,if_pos hr]
  have hh := BipGrid.unrank_rank a.ages 142 ha.2.2
  change BipGrid.unrank 5 142 (BipGrid.rank a.ages) = a.ages at hh
  rw [hh]
  obtain ⟨h0,h1,_⟩ := ha
  rcases a with ⟨front,b0,mid,b1,tail,c0,c1,c2,c3,c4,f⟩
  dsimp only at h0 h1
  subst b0 b1
  simp only [Full.ages,packFields,restoreFields,hi_bound,and_self,if_true,merge_parts]

private theorem packFields_expand {p : Packed} {a : Full} (hp : expandFields p=some a) :
    a.fits ∧ packFields a=p := by
  unfold expandFields at hp
  split at hp
  next hr =>
    have hs := BipGrid.unrank_spec 5 142 p.rank.toNat hr
    split at hp
    next h0 h1 h2 h3 h4 he =>
      rw [he] at hs
      split at hp
      next good =>
        injection hp with ha; subst a
        obtain ⟨b0,b1,b2,b3,b4⟩ := good
        have es : (restoreFields p h4 h3 h2 h1 h0).ages=[h0,h1,h2,h3,h4] := by
          simp only [Full.ages,restoreFields,separate_hi _ _ b0,separate_hi _ _ b1,separate_hi _ _ b2,
            separate_hi _ _ b3,separate_hi _ _ b4]
        refine ⟨⟨rfl,rfl,es ▸ hs.2.1⟩,?_⟩
        unfold packFields
        rw [es,hs.2.2,BitVec.ofNat_toNat,BitVec.setWidth_eq]
        simp only [restoreFields,separate_lo]
      next => contradiction
    next => contradiction
  next => contradiction

theorem expand_pack {w : Old} {s : Short} (h : pack w=some s) : expand s=some w := by
  unfold pack at h
  split at h
  next ok =>
    injection h with he
    subst s
    rw [expand,short,Equiv.symm_apply_apply,expandFields_pack _ ok,Option.map_some,full,Equiv.apply_symm_apply]
  next => contradiction

theorem pack_expand {s : Short} {w : Old} (h : expand s=some w) : pack w=some s := by
  unfold expand at h
  cases he : expandFields (short s) with
  | none => rw [he] at h; contradiction
  | some a =>
    rw [he,Option.map_some,Option.some.injEq] at h
    subst w
    obtain ⟨ok,hp⟩ := packFields_expand he
    rw [pack,full,Equiv.symm_apply_apply,if_pos ok,hp,short,Equiv.apply_symm_apply]


private theorem nestedSlice {n a b c d : Nat} (x : BitVec n) (ok : c+d≤b) :
    (x.extractLsb' a b).extractLsb' c d = x.extractLsb' (a+c) d := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb',hi,show c+i<b by omega,decide_true,Bool.true_and,Nat.add_assoc]

theorem full_front (w : Old) : (full w).front = w.extractLsb' 0 27205 := by
  change (w.extractLsb' 0 27205) = _
  rfl

theorem full_skip0 (w : Old) : (full w).skip0 = w.extractLsb' 27205 1 := by
  change ((w.extractLsb' 27205 187).extractLsb' 0 1) = _
  simp (disch := decide) only [nestedSlice]

theorem full_middle (w : Old) : (full w).middle = w.extractLsb' 27206 11 := by
  change (((w.extractLsb' 27205 187).extractLsb' 1 186).extractLsb' 0 11) = _
  simp (disch := decide) only [nestedSlice]

theorem full_skip1 (w : Old) : (full w).skip1 = w.extractLsb' 27217 1 := by
  change ((((w.extractLsb' 27205 187).extractLsb' 1 186).extractLsb' 11 175).extractLsb' 0 1) = _
  simp (disch := decide) only [nestedSlice]

theorem full_lastHi (w : Old) : (full w).lastHi = w.extractLsb' 27218 34 := by
  change (((((w.extractLsb' 27205 187).extractLsb' 1 186).extractLsb' 11 175).extractLsb' 1 174).extractLsb' 0 34) = _
  simp (disch := decide) only [nestedSlice]

theorem full_c0 (w : Old) : (full w).c0 = w.extractLsb' 27252 23 := by
  change ((((((w.extractLsb' 27205 187).extractLsb' 1 186).extractLsb' 11 175).extractLsb' 1 174).extractLsb' 34 140).extractLsb' 0 23) = _
  simp (disch := decide) only [nestedSlice]

theorem full_c1 (w : Old) : (full w).c1 = w.extractLsb' 27275 23 := by
  change (((((((w.extractLsb' 27205 187).extractLsb' 1 186).extractLsb' 11 175).extractLsb' 1 174).extractLsb' 34 140).extractLsb' 23 117).extractLsb' 0 23) = _
  simp (disch := decide) only [nestedSlice]

theorem full_c2 (w : Old) : (full w).c2 = w.extractLsb' 27298 23 := by
  change ((((((((w.extractLsb' 27205 187).extractLsb' 1 186).extractLsb' 11 175).extractLsb' 1 174).extractLsb' 34 140).extractLsb' 23 117).extractLsb' 23 94).extractLsb' 0 23) = _
  simp (disch := decide) only [nestedSlice]

theorem full_c3 (w : Old) : (full w).c3 = w.extractLsb' 27321 23 := by
  change (((((((((w.extractLsb' 27205 187).extractLsb' 1 186).extractLsb' 11 175).extractLsb' 1 174).extractLsb' 34 140).extractLsb' 23 117).extractLsb' 23 94).extractLsb' 23 71).extractLsb' 0 23) = _
  simp (disch := decide) only [nestedSlice]

theorem full_c4 (w : Old) : (full w).c4 = w.extractLsb' 27344 23 := by
  change ((((((((((w.extractLsb' 27205 187).extractLsb' 1 186).extractLsb' 11 175).extractLsb' 1 174).extractLsb' 34 140).extractLsb' 23 117).extractLsb' 23 94).extractLsb' 23 71).extractLsb' 23 48).extractLsb' 0 23) = _
  simp (disch := decide) only [nestedSlice]

theorem full_f (w : Old) : (full w).f = w.extractLsb' 27367 25 := by
  change ((((((((((w.extractLsb' 27205 187).extractLsb' 1 186).extractLsb' 11 175).extractLsb' 1 174).extractLsb' 34 140).extractLsb' 23 117).extractLsb' 23 94).extractLsb' 23 71).extractLsb' 23 48).extractLsb' 23 25) = _
  simp (disch := decide) only [nestedSlice]

theorem short_front (w : Short) : (short w).front = w.extractLsb' 0 27205 := by
  change (w.extractLsb' 0 27205) = _
  rfl

theorem short_middle (w : Short) : (short w).middle = w.extractLsb' 27205 11 := by
  change ((w.extractLsb' 27205 179).extractLsb' 0 11) = _
  simp (disch := decide) only [nestedSlice]

theorem short_lastHi (w : Short) : (short w).lastHi = w.extractLsb' 27216 34 := by
  change (((w.extractLsb' 27205 179).extractLsb' 11 168).extractLsb' 0 34) = _
  simp (disch := decide) only [nestedSlice]

theorem short_f (w : Short) : (short w).f = w.extractLsb' 27250 25 := by
  change ((((w.extractLsb' 27205 179).extractLsb' 11 168).extractLsb' 34 134).extractLsb' 0 25) = _
  simp (disch := decide) only [nestedSlice]

theorem short_lo0 (w : Short) : (short w).lo0 = w.extractLsb' 27275 16 := by
  change (((((w.extractLsb' 27205 179).extractLsb' 11 168).extractLsb' 34 134).extractLsb' 25 109).extractLsb' 0 16) = _
  simp (disch := decide) only [nestedSlice]

theorem short_lo1 (w : Short) : (short w).lo1 = w.extractLsb' 27291 16 := by
  change ((((((w.extractLsb' 27205 179).extractLsb' 11 168).extractLsb' 34 134).extractLsb' 25 109).extractLsb' 16 93).extractLsb' 0 16) = _
  simp (disch := decide) only [nestedSlice]

theorem short_lo2 (w : Short) : (short w).lo2 = w.extractLsb' 27307 16 := by
  change (((((((w.extractLsb' 27205 179).extractLsb' 11 168).extractLsb' 34 134).extractLsb' 25 109).extractLsb' 16 93).extractLsb' 16 77).extractLsb' 0 16) = _
  simp (disch := decide) only [nestedSlice]

theorem short_lo3 (w : Short) : (short w).lo3 = w.extractLsb' 27323 16 := by
  change ((((((((w.extractLsb' 27205 179).extractLsb' 11 168).extractLsb' 34 134).extractLsb' 25 109).extractLsb' 16 93).extractLsb' 16 77).extractLsb' 16 61).extractLsb' 0 16) = _
  simp (disch := decide) only [nestedSlice]

theorem short_lo4 (w : Short) : (short w).lo4 = w.extractLsb' 27339 16 := by
  change (((((((((w.extractLsb' 27205 179).extractLsb' 11 168).extractLsb' 34 134).extractLsb' 25 109).extractLsb' 16 93).extractLsb' 16 77).extractLsb' 16 61).extractLsb' 16 45).extractLsb' 0 16) = _
  simp (disch := decide) only [nestedSlice]

theorem short_rank (w : Short) : (short w).rank = w.extractLsb' 27355 29 := by
  change (((((((((w.extractLsb' 27205 179).extractLsb' 11 168).extractLsb' 34 134).extractLsb' 25 109).extractLsb' 16 93).extractLsb' 16 77).extractLsb' 16 61).extractLsb' 16 45).extractLsb' 16 29) = _
  simp (disch := decide) only [nestedSlice]


private theorem bit1_zero (w : Old) (i : Nat) : w.extractLsb' i 1 = 0 ↔ w.getLsbD i = false := by
  have e : w.extractLsb' i 1 = BitVec.ofBool (w.getLsbD i) := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj; have : j=0 := by omega
    subst j
    simp
  rw [e]
  cases w.getLsbD i <;> decide

theorem full_ages (w : Old) : (full w).ages =
    [high w 4, high w 3, high w 2, high w 1, high w 0] := by
  simp only [Full.ages,full_c0,full_c1,full_c2,full_c3,full_c4,high,rawHt,hiOf]
  rfl

theorem full_fits (w : Old) : (full w).fits ↔ Fits w := by
  simp only [Full.fits, full_ages,full_skip0,full_skip1,bit1_zero,Fits,Fin.sum_univ_five,
    List.sum_cons,List.sum_nil,Nat.add_zero]
  have hs : high w 4 + (high w 3 + (high w 2 + (high w 1 + high w 0))) =
      high w 0 + high w 1 + high w 2 + high w 3 + high w 4 := by omega
  rw [hs]

theorem pack_isSome_iff (w : Old) : (pack w).isSome ↔ Fits w := by
  unfold pack
  split
  next h => simp [((full_fits w).mp h)]
  next h => simp [show ¬Fits w by exact fun hf => h ((full_fits w).mpr hf)]

theorem pack_success (w : Old) (ok : Fits w) : pack w = some (shortLayout (packFields (full w))) :=
  if_pos ((full_fits w).mpr ok)


private theorem transferBit {n m length start target k : Nat} {v : BitVec n} {w : BitVec m}
    (e : v.extractLsb' start length = w.extractLsb' target length) (lo : start ≤ k) (hi : k < start+length) :
    v.getLsbD k = w.getLsbD (target+(k-start)) := by
  have h := congrArg (fun t : BitVec length => t.getLsbD (k-start)) e
  simp only [BitVec.getLsbD_extractLsb',show k-start<length by omega,decide_true,
    Bool.true_and,Nat.add_sub_of_le lo] at h
  exact h

theorem bit_packFields (w : Old) (k : Nat) (hk : k<27384) :
    (shortLayout (packFields (full w))).getLsbD k =
      if k<27205 then w.getLsbD k else if k<27216 then w.getLsbD (k+1)
      else if k<27250 then w.getLsbD (k+2) else if k<27275 then w.getLsbD (27367+(k-27250))
      else if k<27355 then w.getLsbD (27252+23*((k-27275)/16)+(k-27275)%16)
      else (BitVec.ofNat 29 (BipGrid.rank (full w).ages)).getLsbD (k-27355) := by
  let s := shortLayout (packFields (full w))
  change s.getLsbD k = _
  have back : short s = packFields (full w) := shortLayout.symm_apply_apply _
  by_cases h_front : k<27205
  · rw [if_pos h_front]
    have he : s.extractLsb' 0 27205=w.extractLsb' 0 27205 := by
      rw [← short_front,back]; exact full_front w
    have hi := transferBit he (by omega : 0≤k) (by omega : k<0+27205)
    exact hi.trans (congrArg w.getLsbD (by omega))
  rw [if_neg h_front]
  by_cases h_middle : k<27216
  · rw [if_pos h_middle]
    have he : s.extractLsb' 27205 11=w.extractLsb' 27206 11 := by
      rw [← short_middle,back]; exact full_middle w
    have hi := transferBit he (by omega : 27205≤k) (by omega : k<27205+11)
    exact hi.trans (congrArg w.getLsbD (by omega))
  rw [if_neg h_middle]
  by_cases h_lastHi : k<27250
  · rw [if_pos h_lastHi]
    have he : s.extractLsb' 27216 34=w.extractLsb' 27218 34 := by
      rw [← short_lastHi,back]; exact full_lastHi w
    have hi := transferBit he (by omega : 27216≤k) (by omega : k<27216+34)
    exact hi.trans (congrArg w.getLsbD (by omega))
  rw [if_neg h_lastHi]
  by_cases h_f : k<27275
  · rw [if_pos h_f]
    have he : s.extractLsb' 27250 25=w.extractLsb' 27367 25 := by
      rw [← short_f,back]; exact full_f w
    have hi := transferBit he (by omega : 27250≤k) (by omega : k<27250+25)
    exact hi.trans (congrArg w.getLsbD (by omega))
  rw [if_neg h_f]
  by_cases h_ht : k<27355
  · rw [if_pos h_ht]
    by_cases lane0 : k<27291
    · have he : s.extractLsb' 27275 16 = w.extractLsb' 27252 16 := by
        rw [← short_lo0,back]
        change ((full w).c0.extractLsb' 0 16) = _
        rw [full_c0,nestedSlice _ (by decide)]
      have hi := transferBit he (by omega : 27275≤k) (by omega : k<27275+16)
      exact hi.trans (congrArg w.getLsbD (by omega))
    by_cases lane1 : k<27307
    · have he : s.extractLsb' 27291 16 = w.extractLsb' 27275 16 := by
        rw [← short_lo1,back]
        change ((full w).c1.extractLsb' 0 16) = _
        rw [full_c1,nestedSlice _ (by decide)]
      have hi := transferBit he (by omega : 27291≤k) (by omega : k<27291+16)
      exact hi.trans (congrArg w.getLsbD (by omega))
    by_cases lane2 : k<27323
    · have he : s.extractLsb' 27307 16 = w.extractLsb' 27298 16 := by
        rw [← short_lo2,back]
        change ((full w).c2.extractLsb' 0 16) = _
        rw [full_c2,nestedSlice _ (by decide)]
      have hi := transferBit he (by omega : 27307≤k) (by omega : k<27307+16)
      exact hi.trans (congrArg w.getLsbD (by omega))
    by_cases lane3 : k<27339
    · have he : s.extractLsb' 27323 16 = w.extractLsb' 27321 16 := by
        rw [← short_lo3,back]
        change ((full w).c3.extractLsb' 0 16) = _
        rw [full_c3,nestedSlice _ (by decide)]
      have hi := transferBit he (by omega : 27323≤k) (by omega : k<27323+16)
      exact hi.trans (congrArg w.getLsbD (by omega))
    have he : s.extractLsb' 27339 16 = w.extractLsb' 27344 16 := by
      rw [← short_lo4,back]
      change ((full w).c4.extractLsb' 0 16) = _
      rw [full_c4,nestedSlice _ (by decide)]
    have hi := transferBit he (by omega : 27339≤k) (by omega : k<27339+16)
    exact hi.trans (congrArg w.getLsbD (by omega))
  · rw [if_neg h_ht]
    have he : s.extractLsb' 27355 29 = BitVec.ofNat 29 (BipGrid.rank (full w).ages) := by
      rw [← short_rank,back]; rfl
    have eq := congrArg (fun b : BitVec 29 => b.getLsbD (k-27355)) he
    simpa only [BitVec.getLsbD_extractLsb',show k-27355<29 by omega,decide_true,Bool.true_and,
      show 27355+(k-27355)=k by omega] using eq

theorem bit_of_pack {w : Old} {s : Short} (accepted : pack w=some s) (k : Nat) (_hk : k<27384) :
    s.getLsbD k=(shortLayout (packFields (full w))).getLsbD k := by
  unfold pack at accepted
  split at accepted
  next => rw [Option.some.inj accepted]
  next => contradiction


/-- A successful short decode has exactly the five bounded ages in the registered colex order. -/
theorem expand_iff {s : Short} {w : Old} : expand s=some w ↔
    ∃ a0 a1 a2 a3 a4 : Nat, (short s).rank.toNat < rankCount ∧
      BipGrid.unrank 5 142 (short s).rank.toNat=[a4,a3,a2,a1,a0] ∧
      a0<128 ∧ a1<128 ∧ a2<128 ∧ a3<128 ∧ a4<128 ∧
      w=fullLayout (restoreFields (short s) a0 a1 a2 a3 a4) := by
  constructor
  · intro accepted
    unfold expand expandFields at accepted
    split at accepted
    next bound =>
      split at accepted
      next a4 a3 a2 a1 a0 eq =>
        split at accepted
        next good =>
          have h := Option.some.inj accepted
          exact ⟨a0,a1,a2,a3,a4,bound,eq,good.2.2.2.2,good.2.2.2.1,good.2.2.1,good.2.1,good.1,h.symm⟩
        next => contradiction
      next => contradiction
    next => contradiction
  · rintro ⟨a0,a1,a2,a3,a4,bound,eq,b0,b1,b2,b3,b4,rfl⟩
    rw [expand,expandFields,if_pos bound,eq]
    dsimp only
    rw [if_pos ⟨b4,b3,b2,b1,b0⟩,Option.map_some]

end ShrincsGolfCandidate.Wct5.BipWire
