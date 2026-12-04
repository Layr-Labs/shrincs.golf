import ShrincsGolfCandidate.BigRung.Spec.Correct

namespace ShrincsGolfCandidate.BigRung.GroupedWire

open ShrincsGolf ShrincsGolfCandidate.BigRung.Spec
set_option maxRecDepth 5000
set_option exponentiation.threshold 30000

abbrev Long := Bytes 3312
abbrev Short := Bytes 3308

/-- Split off the little-endian low field. -/
def cut (lo hi : Nat) : BitVec (hi+lo) ≃ BitVec lo × BitVec hi where
  toFun x := (x.extractLsb' 0 lo,x.extractLsb' lo hi)
  invFun p := p.2 ++ p.1
  left_inv _ := BitVec.extractLsb'_append_extractLsb'
  right_inv _ := Prod.ext BitVec.extractLsb'_append_eq_right BitVec.extractLsb'_append_eq_left

abbrev FullFields := BitVec 26240 × BitVec 25 × BitVec 23 × BitVec 23 × BitVec 23 × BitVec 23 × BitVec 137 × BitVec 2
def fullFields : Long ≃ FullFields :=
  ((cut 26240 256).trans (Equiv.prodCongr (Equiv.refl _) ((cut 25 231).trans (Equiv.prodCongr (Equiv.refl _) ((cut 23 208).trans (Equiv.prodCongr (Equiv.refl _) ((cut 23 185).trans (Equiv.prodCongr (Equiv.refl _) ((cut 23 162).trans (Equiv.prodCongr (Equiv.refl _) ((cut 23 139).trans (Equiv.prodCongr (Equiv.refl _) (cut 137 2)))))))))))))

abbrev ShortFields := BitVec 26240 × BitVec 19 × BitVec 17 × BitVec 17 × BitVec 17 × BitVec 17 × BitVec 137
def shortFields : Short ≃ ShortFields :=
  ((cut 26240 224).trans (Equiv.prodCongr (Equiv.refl _) ((cut 19 205).trans (Equiv.prodCongr (Equiv.refl _) ((cut 17 188).trans (Equiv.prodCongr (Equiv.refl _) ((cut 17 171).trans (Equiv.prodCongr (Equiv.refl _) ((cut 17 154).trans (Equiv.prodCongr (Equiv.refl _) (cut 17 137)))))))))))

def compressFields : FullFields → ShortFields
  | (slots,f,a,b,c,d,high,_) =>
    (slots,(cut 6 19 f).2,(cut 6 17 a).2,(cut 6 17 b).2,
      (cut 6 17 c).2,(cut 6 17 d).2,high)

def restoreFields (x : ShortFields) (d : Nat) (cs : List Nat) : FullFields :=
  let (slots,f,a,b,c,e,high) := x
  (slots,(cut 6 19).symm (BitVec.ofNat 6 d,f),
    (cut 6 17).symm (BitVec.ofNat 6 (cs.getD 0 0),a),
    (cut 6 17).symm (BitVec.ofNat 6 (cs.getD 1 0),b),
    (cut 6 17).symm (BitVec.ofNat 6 (cs.getD 2 0),c),
    (cut 6 17).symm (BitVec.ofNat 6 (cs.getD 3 0),e),high,0)

def pack (w : Long) : Short := shortFields.symm (compressFields (fullFields w))
def expandWith (s : Short) (d : Nat) (cs : List Nat) : Long :=
  fullFields.symm (restoreFields (shortFields s) d cs)
def expand0 (s : Short) : Long := expandWith s 0 []

@[simp] theorem pack_expandWith (s : Short) (d : Nat) (cs : List Nat) :
    pack (expandWith s d cs) = s := by
  unfold pack expandWith
  rw [Equiv.apply_symm_apply]
  apply shortFields.injective
  rw [Equiv.apply_symm_apply]
  rcases h : shortFields s with ⟨slots,f,a,b,c,e,high⟩
  simp [restoreFields,compressFields]

def rawDigest (w : Long) : Nat := (fullFields w).2.1.toNat
def rawLayerCounters (w : Long) : List Nat :=
  let (_,_,a,b,c,d,_,_) := fullFields w
  [a.toNat,b.toNat,c.toNat,d.toNat]

def Canonical (w : Long) : Prop :=
  let (_,_,_,_,_,_,_,pad) := fullFields w
  pad = 0

private theorem rebuild {hi : Nat} (w : BitVec (hi+6)) :
    (cut 6 hi).symm (BitVec.ofNat 6 w.toNat,(cut 6 hi w).2) = w := by
  have low : BitVec.ofNat 6 w.toNat = (cut 6 hi w).1 := by
    apply BitVec.eq_of_toNat_eq
    simp [cut]
  rw [low]; exact (cut 6 hi).symm_apply_apply w

theorem expandWith_pack (w : Long) (h : Canonical w) :
    expandWith (pack w) (rawDigest w) (rawLayerCounters w) = w := by
  apply fullFields.injective
  unfold expandWith pack rawDigest rawLayerCounters Canonical at *
  simp only [Equiv.apply_symm_apply]
  rcases he : fullFields w with ⟨slots,f,a,b,c,d,high,pad⟩
  rw [he] at h; dsimp only at h; subst pad
  simp [compressFields,restoreFields,-BitVec.ofNat_toNat,rebuild]

theorem expandWith_canonical (s : Short) (d : Nat) (cs : List Nat) :
    Canonical (expandWith s d cs) := by
  unfold Canonical expandWith
  rw [Equiv.apply_symm_apply]
  rcases shortFields s with ⟨slots,f,a,b,c,e,high⟩
  rfl


private theorem append_value {l h : Nat} (a : BitVec h) (b : BitVec l) :
    (a ++ b).toNat = b.toNat + 2^l*a.toNat := by
  rw [BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt b.isLt,Nat.shiftLeft_eq]
  ac_rfl

private theorem append_mod {l h : Nat} (a : BitVec h) (b : BitVec l) :
    (a ++ b).toNat % 2^l = b.toNat := by
  rw [append_value,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt b.isLt]

private theorem append_div {l h : Nat} (a : BitVec h) (b : BitVec l) :
    (a ++ b).toNat / 2^l = a.toNat := by
  rw [append_value,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt b.isLt,Nat.zero_add]

private theorem slots_low (n lo hi : Nat) :
    readSlots n (lo + 2^(128*n)*hi) = readSlots n lo := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih =>
    have h : lo + 2^(128*(n+1))*hi = lo + 2^128*(2^(128*n)*hi) := by
      rw [Nat.mul_succ,Nat.add_comm (128*n),pow_add,Nat.mul_assoc]
    rw [h]
    simp only [readSlots,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide : 0<2^128),ih]

private theorem slots_append (tail : BitVec 256) (slots : BitVec 26240) :
    readSlots 205 (tail ++ slots).toNat = readSlots 205 slots.toNat := by
  rw [append_value]; exact slots_low 205 .. 

private theorem full_widths : frozen.fieldWidths = 25 :: 23 :: 23 :: 23 :: 23 :: List.replicate 137 1 := by decide

private theorem old_fields (f : BitVec 25) (a b c d : BitVec 23) (high : BitVec 137) :
    readFields frozen.fieldWidths (((((((0 : BitVec 2) ++ high) ++ d) ++ c) ++ b) ++ a) ++ f).toNat =
      f.toNat :: a.toNat :: b.toNat :: c.toNat :: d.toNat :: readFields (List.replicate 137 1) high.toNat := by
  rw [full_widths]
  simp only [readFields,append_mod,append_div]
  rw [append_value,show (0:BitVec 2).toNat = 0 from rfl,Nat.mul_zero,Nat.add_zero]

/-- Reuse one unmodified decoder's body on the original payload and high-label bits. -/
private def withFields (slots : BitVec 26240) (high : BitVec 137) (d : Nat) (cs : List Nat) : SigParts :=
  let S := readSlots 205 slots.toNat
  let bits := readFields (List.replicate 137 1) high.toNat
  { R := BitVec.ofNat 128 (S.headD 0), dctr := d, ctrs := cs
    fparts := parseBlocks (List.replicate 4 (11,7)) (S.drop 1) bits
    lparts := parseBlocks (frozen.layers.map fun l => (l.l,l.h))
                    ((S.drop 1).drop (4*(11+7))) (bits.drop (4*11)) }

/-- Every padding-zero raw signature is parsed into its exact field values. -/
theorem decode_full (slots : BitVec 26240) (f : BitVec 25) (a b c d : BitVec 23) (high : BitVec 137) :
    decodeSig frozen (fullFields.symm (slots,f,a,b,c,d,high,0)) =
      some (withFields slots high f.toNat [a.toNat,b.toNat,c.toNat,d.toNat]) := by
  let tail : BitVec 256 := ((((((0 : BitVec 2) ++ high) ++ d) ++ c) ++ b) ++ a) ++ f
  have ew : fullFields.symm (slots,f,a,b,c,d,high,0) = tail ++ slots := rfl
  have htail : tail.toNat < 2^254 := by
    let low : BitVec 254 := ((((high ++ d) ++ c) ++ b) ++ a) ++ f
    have he : tail.toNat = low.toNat := by
      simp only [tail,low,append_value,show (0:BitVec 2).toNat = 0 from rfl,Nat.mul_zero,Nat.add_zero]
    rw [he]; exact low.isLt
  rw [ew]
  simp only [decodeSig]
  generalize hn : @BitVec.toNat (8*frozen.S) (tail ++ slots) = N
  have hdiv : N / 2^26240 = tail.toNat := by rw [← hn]; exact append_div tail slots
  have hslots : readSlots 205 N = readSlots 205 slots.toNat := by rw [← hn]; exact slots_append tail slots
  simp only [show frozen.nslots = 205 by decide, show frozen.tailBits = 254 by decide,
    show (128*205 : Nat) = 26240 from rfl,hdiv,Nat.div_eq_of_lt htail,ne_eq,not_true_eq_false,if_false,
    hslots,show readFields frozen.fieldWidths tail.toNat = _ from old_fields f a b c d high]
  rfl

/-- The first argument to each search, before trying the six-bit refinement. -/
def parts (s : Short) (d : Nat) (cs : List Nat) : SigParts :=
  let (slots,f,a,b,c,e,high) := shortFields s
  let join (k : Nat) (h : Nat) := k%64 + 64*h
  withFields slots high (join d f.toNat)
    [join (cs.getD 0 0) a.toNat,join (cs.getD 1 0) b.toNat,
     join (cs.getD 2 0) c.toNat,join (cs.getD 3 0) e.toNat]

theorem decodeSig_expandWith (s : Short) (d : Nat) (cs : List Nat) :
    decodeSig frozen (expandWith s d cs) = some (parts s d cs) := by
  unfold expandWith parts
  rcases shortFields s with ⟨slots,f,a,b,c,e,high⟩
  dsimp only [restoreFields]
  rw [decode_full]
  simp only [cut,Equiv.coe_fn_symm_mk,append_value,BitVec.toNat_ofNat]
  rfl

/-- Group starts recovered from any short encoding are aligned and in the original verifier's ranges. -/
theorem base_counters (s : Short) (p : SigParts) (hp : decodeSig frozen (expand0 s) = some p) :
    p.dctr%64 = 0 ∧ p.dctr < 2^25 ∧ p.ctrs.length = 4 ∧
    ∀ i : Fin 4, (p.ctrs.getD i.val 0)%64 = 0 ∧ (p.ctrs.getD i.val 0) < 2^23 := by
  rw [expand0,decodeSig_expandWith] at hp
  cases Option.some.inj hp
  unfold parts
  rcases shortFields s with ⟨slots,f,a,b,c,d,high⟩
  have hf := f.isLt
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  refine ⟨?_,?_,rfl,?_⟩
  · simp [withFields]
  · dsimp [withFields]; omega
  · intro i; fin_cases i <;> simp [withFields] <;> omega

private theorem parts_base (s : Short) (d : Nat) (cs : List Nat) :
    (parts s d cs).R = (parts s 0 []).R ∧
    (parts s d cs).fparts = (parts s 0 []).fparts ∧
    (parts s d cs).lparts = (parts s 0 []).lparts := by
  unfold parts; rcases shortFields s with ⟨slots,f,a,b,c,e,high⟩; exact ⟨rfl,rfl,rfl⟩

/-- The chosen counters belong to the same blocks as the decoded zero-low bases. -/
theorem decode_expandWith (s : Short) (d : Nat) (cs : List Nat) (p : SigParts)
    (hp : decodeSig frozen (expand0 s) = some p) (hlen : cs.length = 4)
    (hd : d/64 = p.dctr/64)
    (hc : ∀ i : Fin 4, (cs.getD i.val 0)/64 = (p.ctrs.getD i.val 0)/64) :
    decodeSig frozen (expandWith s d cs) = some {p with dctr:=d,ctrs:=cs} := by
  rw [expand0,decodeSig_expandWith] at hp
  cases Option.some.inj hp
  rw [decodeSig_expandWith]
  unfold parts at *
  rcases ee : shortFields s with ⟨slots,f,a,b,c,e,high⟩
  rw [ee] at hd hc
  dsimp [withFields] at hd hc ⊢
  obtain ⟨n0,n1,n2,n3,rfl⟩ := List.length_eq_four.mp hlen
  have hc0 := hc 0
  have hc1 := hc 1
  have hc2 := hc 2
  have hc3 := hc 3
  simp at hd hc0 hc1 hc2 hc3 ⊢
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

private theorem padding (slots : BitVec 26240) (f : BitVec 25) (a b c d : BitVec 23)
    (high : BitVec 137) (pad : BitVec 2) :
    (fullFields.symm (slots,f,a,b,c,d,high,pad)).toNat / 2^26240 / 2^254 = pad.toNat := by
  change (((((((pad ++ high) ++ d) ++ c) ++ b) ++ a) ++ f) ++ slots).toNat / 2^26240 / 2^254 = _
  rw [append_div]
  change _ / 2^(25+23+23+23+23+137) = _
  simp only [Nat.pow_add,← Nat.div_div_eq_div_mul,append_div]

theorem canonical_of_decode (w : Long) (p : SigParts) (hp : decodeSig frozen w = some p) :
    Canonical w := by
  have e := (fullFields.symm_apply_apply w)
  rcases he : fullFields w with ⟨slots,f,a,b,c,d,high,pad⟩
  rw [he] at e
  unfold Canonical; rw [he]
  have hcut := padding slots f a b c d high pad
  rw [e] at hcut
  simp only [decodeSig] at hp
  split at hp
  · contradiction
  · rename_i good
    have zero := not_ne_iff.mp good
    rw [show frozen.nslots = 205 by decide,show frozen.tailBits = 254 by decide] at zero
    have pz : pad.toNat = 0 := hcut.symm.trans zero
    exact BitVec.eq_of_toNat_eq pz

theorem counters_of_decode (w : Long) (p : SigParts) (hp : decodeSig frozen w = some p) :
    rawDigest w = p.dctr ∧ rawLayerCounters w = p.ctrs := by
  have canon := canonical_of_decode w p hp
  have e := fullFields.symm_apply_apply w
  unfold Canonical at canon
  unfold rawDigest rawLayerCounters
  rcases he : fullFields w with ⟨slots,f,a,b,c,d,high,pad⟩
  rw [he] at canon e; dsimp only at canon; subst pad
  rw [← e,decode_full] at hp
  cases Option.some.inj hp
  exact ⟨rfl,rfl⟩

theorem expandWith_pack_of_decode (w : Long) (p : SigParts) (hp : decodeSig frozen w = some p) :
    expandWith (pack w) p.dctr p.ctrs = w := by
  obtain ⟨hd,hc⟩ := counters_of_decode w p hp
  rw [←hd,←hc,expandWith_pack w (canonical_of_decode w p hp)]

theorem expandWith_pack_encode (p : SigParts) (hp : SigWellFormed frozen p) :
    expandWith (pack (encodeSig frozen p)) p.dctr p.ctrs = encodeSig frozen p :=
  expandWith_pack_of_decode _ _ (roundTrip frozen (by decide) p hp)


theorem decode_base_of_decode (raw : Long) (p : SigParts) (hp : decodeSig frozen raw = some p) :
    ∃ p0, decodeSig frozen (expand0 (pack raw)) = some p0 ∧
    p0.R = p.R ∧ p0.fparts = p.fparts ∧ p0.lparts = p.lparts ∧
    p0.dctr/64 = p.dctr/64 ∧
    ∀ k : Fin 4, (p0.ctrs.getD k.val 0)/64 = (p.ctrs.getD k.val 0)/64 := by
  let s := pack raw
  have hw : parts s p.dctr p.ctrs = p := by
    apply Option.some.inj
    rw [←decodeSig_expandWith,expandWith_pack_of_decode raw p hp,hp]
  have base := parts_base s p.dctr p.ctrs
  rw [hw] at base
  refine ⟨parts s 0 [],decodeSig_expandWith s 0 [],base.1.symm,base.2.1.symm,base.2.2.symm,?_⟩
  have group : (parts s 0 []).dctr/64 = (parts s p.dctr p.ctrs).dctr/64 ∧
      ∀ k : Fin 4, ((parts s 0 []).ctrs.getD k.val 0)/64 = ((parts s p.dctr p.ctrs).ctrs.getD k.val 0)/64 := by
    unfold parts
    rcases shortFields s with ⟨slots,f,a,b,c,d,high⟩
    constructor
    · dsimp [withFields]; omega
    · intro k; fin_cases k <;> simp [withFields] <;> omega
  rw [hw] at group
  exact group

private theorem pack_model (slots : BitVec 26240) (f : BitVec 25) (a b c d : BitVec 23)
    (high : BitVec 137) (pad : BitVec 2) :
    pack (fullFields.symm (slots,f,a,b,c,d,high,pad)) =
      (((((high ++ d.extractLsb' 6 17) ++ c.extractLsb' 6 17) ++ b.extractLsb' 6 17) ++
       a.extractLsb' 6 17) ++ f.extractLsb' 6 19) ++ slots := by
  unfold pack; rw [Equiv.apply_symm_apply]; rfl

private theorem expand0_model (slots : BitVec 26240) (f : BitVec 19) (a b c d : BitVec 17)
    (high : BitVec 137) :
    expand0 (shortFields.symm (slots,f,a,b,c,d,high)) =
      (((((((0 : BitVec 2) ++ high) ++ (d ++ (0:BitVec 6))) ++ (c ++ (0:BitVec 6))) ++
       (b ++ (0:BitVec 6))) ++ (a ++ (0:BitVec 6))) ++ (f ++ (0:BitVec 6))) ++ slots := by
  unfold expand0 expandWith; rw [Equiv.apply_symm_apply]; rfl

theorem pack_prefix (w : Long) (i : Nat) (hi : i<26240) :
    (pack w).getLsbD i = w.getLsbD i := by
  obtain ⟨q,rfl⟩ := fullFields.symm.surjective w
  rcases q with ⟨slots,f,a,b,c,d,high,pad⟩
  rw [pack_model]
  rw [show fullFields.symm (slots,f,a,b,c,d,high,pad) = (((((((pad ++ high) ++ d) ++ c) ++ b) ++ a) ++ f) ++ slots) from rfl]
  simp only [BitVec.getLsbD_append,if_pos hi]

def tailOffset (i : Nat) := if i<19 then 6 else if i<36 then 12 else if i<53 then 18 else if i<70 then 24 else 30

private theorem rdHi {l h : Nat} {a : BitVec h} {b : BitVec l} {i : Nat}
    (hb : l ≤ i) : (a ++ b).getLsbD i = a.getLsbD (i-l) := by
  rw [BitVec.getLsbD_append,if_neg (by omega)]
private theorem rdLo {l h : Nat} {a : BitVec h} {b : BitVec l} {i : Nat}
    (hb : i<l) : (a ++ b).getLsbD i = b.getLsbD i := by
  rw [BitVec.getLsbD_append,if_pos hb]
private theorem rdSlice {l n k i : Nat} {a : BitVec l} (hi : i<k) :
    (a.extractLsb' n k).getLsbD i = a.getLsbD (n+i) := by
  simp [hi]

set_option maxHeartbeats 1500000 in
theorem pack_tail (w : Long) (i : Nat) (hi : i<224) :
    (pack w).getLsbD (26240+i) = w.getLsbD (26240+i+tailOffset i) := by
  obtain ⟨q,rfl⟩ := fullFields.symm.surjective w
  rcases q with ⟨slots,f,a,b,c,d,high,pad⟩
  rw [pack_model]
  rw [show fullFields.symm (slots,f,a,b,c,d,high,pad) = (((((((pad ++ high) ++ d) ++ c) ++ b) ++ a) ++ f) ++ slots) from rfl]
  by_cases e19 : i<19
  · have hz : tailOffset i = 6 := by simp [tailOffset,e19]
    rw [hz]
    conv_lhs => rw [rdHi (by omega),rdLo (by omega),rdSlice (by omega)]
    conv_rhs => rw [rdHi (by omega),rdLo (by omega)]
    exact congrArg f.getLsbD (by omega)
  · by_cases e36 : i<36
    · have hz : tailOffset i = 12 := by simp [tailOffset,e19,e36]
      rw [hz]
      conv_lhs => rw [rdHi (by omega),rdHi (by omega),rdLo (by omega),rdSlice (by omega)]
      conv_rhs => rw [rdHi (by omega),rdHi (by omega),rdLo (by omega)]
      exact congrArg a.getLsbD (by omega)
    · by_cases e53 : i<53
      · have hz : tailOffset i = 18 := by simp [tailOffset,e19,e36,e53]
        rw [hz]
        conv_lhs => rw [rdHi (by omega),rdHi (by omega),rdHi (by omega),rdLo (by omega),rdSlice (by omega)]
        conv_rhs => rw [rdHi (by omega),rdHi (by omega),rdHi (by omega),rdLo (by omega)]
        exact congrArg b.getLsbD (by omega)
      · by_cases e70 : i<70
        · have hz : tailOffset i = 24 := by simp [tailOffset,e19,e36,e53,e70]
          rw [hz]
          conv_lhs => rw [rdHi (by omega),rdHi (by omega),rdHi (by omega),rdHi (by omega),rdLo (by omega),rdSlice (by omega)]
          conv_rhs => rw [rdHi (by omega),rdHi (by omega),rdHi (by omega),rdHi (by omega),rdLo (by omega)]
          exact congrArg c.getLsbD (by omega)
        · by_cases e87 : i<87
          · have hz : tailOffset i = 30 := by simp [tailOffset, e19, e36, e53, e70]
            rw [hz]
            conv_lhs => rw [rdHi (by omega),rdHi (by omega),rdHi (by omega),rdHi (by omega),rdHi (by omega),rdLo (by omega),rdSlice (by omega)]
            conv_rhs => rw [rdHi (by omega),rdHi (by omega),rdHi (by omega),rdHi (by omega),rdHi (by omega),rdLo (by omega)]
            exact congrArg d.getLsbD (by omega)
          · have hz : tailOffset i = 30 := by simp [tailOffset, e19, e36, e53, e70]
            rw [hz]
            conv_lhs => rw [rdHi (by omega),rdHi (by omega),rdHi (by omega),rdHi (by omega),rdHi (by omega),rdHi (by omega)]
            conv_rhs => rw [rdHi (by omega),rdHi (by omega),rdHi (by omega),rdHi (by omega),rdHi (by omega),rdHi (by omega),rdLo (by omega)]
            exact congrArg high.getLsbD (by omega)

theorem expand0_prefix (s : Short) (i : Nat) (hi : i<26240) :
    (expand0 s).getLsbD i = s.getLsbD i := by
  obtain ⟨q,rfl⟩ := shortFields.symm.surjective s
  rcases q with ⟨slots,f,a,b,c,d,high⟩
  rw [expand0_model]
  rw [show shortFields.symm (slots,f,a,b,c,d,high) = ((((((high ++ d) ++ c) ++ b) ++ a) ++ f) ++ slots) from rfl]
  simp only [BitVec.getLsbD_append,if_pos hi]

/-- Physical long-tail index, including the two padding bits and each deleted six-bit interval. -/
def shortBit (n : Nat) : Option Nat :=
  if n < 6 then none else if n < 25 then some (n-6) else
  if n < 31 then none else if n < 48 then some (n-12) else
  if n < 54 then none else if n < 71 then some (n-18) else
  if n < 77 then none else if n < 94 then some (n-24) else
  if n < 100 then none else if n < 254 then some (n-30) else none

set_option maxHeartbeats 1500000 in
theorem expand0_tail (s : Short) (i : Nat) (hi : i<256) :
    (expand0 s).getLsbD (26240+i) = (shortBit i).elim false (fun j => s.getLsbD (26240+j)) := by
  obtain ⟨q,rfl⟩ := shortFields.symm.surjective s
  rcases q with ⟨slots,f,a,b,c,d,high⟩
  rw [expand0_model]
  rw [show shortFields.symm (slots,f,a,b,c,d,high) = ((((((high ++ d) ++ c) ++ b) ++ a) ++ f) ++ slots) from rfl]
  by_cases e6 : i<6
  · have hz : shortBit i = none := by simp [shortBit,e6]
    rw [hz]
    simp only [Option.elim_none]
    conv_lhs => rw [rdHi (by omega),rdLo (by omega),rdLo (by omega)]
    simp
  · by_cases e25 : i<25
    · have hz : shortBit i = some (i-6) := by simp [shortBit,e6,e25]
      rw [hz]
      simp only [Option.elim_some]
      conv_lhs => rw [rdHi (by omega),rdLo (by omega),rdHi (by omega)]
      conv_rhs => rw [rdHi (by omega),rdLo (by omega)]
      exact congrArg f.getLsbD (by omega)
    · by_cases e31 : i<31
      · have hz : shortBit i = none := by simp [shortBit,e6,e25,e31]
        rw [hz]
        simp only [Option.elim_none]
        conv_lhs => rw [rdHi (by omega),rdHi (by omega),rdLo (by omega),rdLo (by omega)]
        simp
      · by_cases e48 : i<48
        · have hz : shortBit i = some (i-12) := by simp [shortBit,e6,e25,e31,e48]
          rw [hz]
          simp only [Option.elim_some]
          conv_lhs => rw [rdHi (by omega),rdHi (by omega),rdLo (by omega),rdHi (by omega)]
          conv_rhs => rw [rdHi (by omega),rdHi (by omega),rdLo (by omega)]
          exact congrArg a.getLsbD (by omega)
        · by_cases e54 : i<54
          · have hz : shortBit i = none := by simp [shortBit,e6,e25,e31,e48,e54]
            rw [hz]
            simp only [Option.elim_none]
            conv_lhs => rw [rdHi (by omega),rdHi (by omega),rdHi (by omega),rdLo (by omega),rdLo (by omega)]
            simp
          · by_cases e71 : i<71
            · have hz : shortBit i = some (i-18) := by simp [shortBit,e6,e25,e31,e48,e54,e71]
              rw [hz]
              simp only [Option.elim_some]
              conv_lhs => rw [rdHi (by omega),rdHi (by omega),rdHi (by omega),rdLo (by omega),rdHi (by omega)]
              conv_rhs => rw [rdHi (by omega),rdHi (by omega),rdHi (by omega),rdLo (by omega)]
              exact congrArg b.getLsbD (by omega)
            · by_cases e77 : i<77
              · have hz : shortBit i = none := by simp [shortBit,e6,e25,e31,e48,e54,e71,e77]
                rw [hz]
                simp only [Option.elim_none]
                conv_lhs => rw [rdHi (by omega),rdHi (by omega),rdHi (by omega),rdHi (by omega),rdLo (by omega),rdLo (by omega)]
                simp
              · by_cases e94 : i<94
                · have hz : shortBit i = some (i-24) := by simp [shortBit,e6,e25,e31,e48,e54,e71,e77,e94]
                  rw [hz]
                  simp only [Option.elim_some]
                  conv_lhs => rw [rdHi (by omega),rdHi (by omega),rdHi (by omega),rdHi (by omega),rdLo (by omega),rdHi (by omega)]
                  conv_rhs => rw [rdHi (by omega),rdHi (by omega),rdHi (by omega),rdHi (by omega),rdLo (by omega)]
                  exact congrArg c.getLsbD (by omega)
                · by_cases e100 : i<100
                  · have hz : shortBit i = none := by simp [shortBit,e6,e25,e31,e48,e54,e71,e77,e94,e100]
                    rw [hz]
                    simp only [Option.elim_none]
                    conv_lhs => rw [rdHi (by omega),rdHi (by omega),rdHi (by omega),rdHi (by omega),rdHi (by omega),rdLo (by omega),rdLo (by omega)]
                    simp
                  · by_cases e117 : i<117
                    · have hz : shortBit i = some (i-30) := by simp [shortBit,e6,e25,e31,e48,e54,e71,e77,e94,e100,show i<254 by omega]
                      rw [hz]
                      simp only [Option.elim_some]
                      conv_lhs => rw [rdHi (by omega),rdHi (by omega),rdHi (by omega),rdHi (by omega),rdHi (by omega),rdLo (by omega),rdHi (by omega)]
                      conv_rhs => rw [rdHi (by omega),rdHi (by omega),rdHi (by omega),rdHi (by omega),rdHi (by omega),rdLo (by omega)]
                      exact congrArg d.getLsbD (by omega)
                    · by_cases e254 : i<254
                      · have hz : shortBit i = some (i-30) := by simp [shortBit, e6, e25, e31, e48, e54, e71, e77, e94, e100, e254]
                        rw [hz]
                        simp only [Option.elim_some]
                        conv_lhs => rw [rdHi (by omega),rdHi (by omega),rdHi (by omega),rdHi (by omega),rdHi (by omega),rdHi (by omega),rdLo (by omega)]
                        conv_rhs => rw [rdHi (by omega),rdHi (by omega),rdHi (by omega),rdHi (by omega),rdHi (by omega),rdHi (by omega)]
                        exact congrArg high.getLsbD (by omega)
                      · have hz : shortBit i = none := by simp [shortBit, e6, e25, e31, e48, e54, e71, e77, e94, e100, e254]
                        rw [hz]
                        simp only [Option.elim_none]
                        conv_lhs => rw [rdHi (by omega),rdHi (by omega),rdHi (by omega),rdHi (by omega),rdHi (by omega),rdHi (by omega),rdHi (by omega)]
                        simp

end ShrincsGolfCandidate.BigRung.GroupedWire
