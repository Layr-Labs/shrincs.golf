import ShrincsGolfCandidate.BigRung.Spec.Correct
import ShrincsGolfCandidate.BigRung.Counter106

namespace ShrincsGolfCandidate.BigRung.GroupedWire

open ShrincsGolf ShrincsGolfCandidate.BigRung.Spec
set_option maxRecDepth 5000
set_option exponentiation.threshold 30000

abbrev Long := Bytes 3312
abbrev Short := Bytes 3307

/-- Split off the little-endian low field. -/
def cut (lo hi : Nat) : BitVec (hi+lo) ≃ BitVec lo × BitVec hi where
  toFun x := (x.extractLsb' 0 lo,x.extractLsb' lo hi)
  invFun p := p.2 ++ p.1
  left_inv _ := BitVec.extractLsb'_append_extractLsb'
  right_inv _ := Prod.ext BitVec.extractLsb'_append_eq_right BitVec.extractLsb'_append_eq_left

abbrev FullFields := BitVec 26240 × BitVec 25 × BitVec 23 × BitVec 23 × BitVec 23 × BitVec 23 × BitVec 137 × BitVec 2
def fullFields : Long ≃ FullFields :=
  ((cut 26240 256).trans (Equiv.prodCongr (Equiv.refl _) ((cut 25 231).trans (Equiv.prodCongr (Equiv.refl _) ((cut 23 208).trans (Equiv.prodCongr (Equiv.refl _) ((cut 23 185).trans (Equiv.prodCongr (Equiv.refl _) ((cut 23 162).trans (Equiv.prodCongr (Equiv.refl _) ((cut 23 139).trans (Equiv.prodCongr (Equiv.refl _) (cut 137 2)))))))))))))

private abbrev FT := BitVec 10 × BitVec 10 × BitVec 10 × BitVec 10 × BitVec 10 × BitVec 29
private def desc : BitVec 79 ≃ FT :=
  (cut 10 69).trans (Equiv.prodCongr (Equiv.refl _) ((cut 10 59).trans
   (Equiv.prodCongr (Equiv.refl _) ((cut 10 49).trans (Equiv.prodCongr (Equiv.refl _) ((cut 10 39).trans
   (Equiv.prodCongr (Equiv.refl _) (cut 10 29))))))))
private def asField : FT ≃ Counter106.Field where
  toFun | (f,a,b,c,d,r) => ⟨f,a,b,c,d,r⟩
  invFun w := (w.f,w.a,w.b,w.c,w.d,w.r)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Bits 26240–26289 are five low quotients, 26290–26318 are the 29-bit rank,
    and the final 137 bits are the original high chain-label bits. -/
def shortFields : Short ≃ BitVec 26240 × Counter106.Field × BitVec 137 :=
  (cut 26240 216).trans (Equiv.prodCongr (Equiv.refl _)
     ((cut 79 137).trans (Equiv.prodCongr (desc.trans asField) (Equiv.refl _))))

private def nums (f : BitVec 25) (a b c d : BitVec 23) : Counter106.Five :=
  ⟨f.toNat,a.toNat,b.toNat,c.toNat,d.toNat⟩
def counters (w : Long) : Counter106.Five :=
  let (_,f,a,b,c,d,_,_) := fullFields w
  nums f a b c d
def rawDigest (w : Long) : Nat := (counters w).f
def rawLayerCounters (w : Long) : List Nat := (counters w).list

def Fits (w : Long) := Counter106.Fits (counters w)
instance (w : Long) : Decidable (Fits w) := inferInstanceAs (Decidable (Counter106.Fits (counters w)))

def Canonical (w : Long) : Prop :=
  let (_,_,_,_,_,_,_,pad) := fullFields w
  pad = 0

def pack (w : Long) : Short :=
  let (slots,f,a,b,c,d,high,_) := fullFields w
  shortFields.symm (slots,Counter106.put (nums f a b c d),high)

private def longWith (slots : BitVec 26240) (u : Counter106.Five) (high : BitVec 137) : Long :=
  fullFields.symm (slots,BitVec.ofNat 25 u.f,BitVec.ofNat 23 u.a,BitVec.ofNat 23 u.b,
    BitVec.ofNat 23 u.c,BitVec.ofNat 23 u.d,high,0)

def expandWith (s : Short) (d : Nat) (cs : List Nat) : Long :=
  let (slots,w,high) := shortFields s
  longWith slots (Counter106.read w (Counter106.remainders d cs)) high
def expand0 (s : Short) := expandWith s 0 []

private theorem elems (u : Counter106.Five) (b : u.f<2^25 ∧ u.a<2^23 ∧ u.b<2^23 ∧ u.c<2^23 ∧ u.d<2^23) :
    nums (BitVec.ofNat 25 u.f) (BitVec.ofNat 23 u.a) (BitVec.ofNat 23 u.b)
      (BitVec.ofNat 23 u.c) (BitVec.ofNat 23 u.d) = u := by
  obtain ⟨f,a,b,c,d⟩ := b
  simp only [nums,BitVec.toNat_ofNat,Nat.mod_eq_of_lt f,Nat.mod_eq_of_lt a,
    Nat.mod_eq_of_lt b,Nat.mod_eq_of_lt c,Nat.mod_eq_of_lt d]

theorem pack_model (slots : BitVec 26240) (f : BitVec 25) (a b c d : BitVec 23)
    (high : BitVec 137) (pad : BitVec 2) :
    pack (fullFields.symm (slots,f,a,b,c,d,high,pad)) =
      shortFields.symm (slots,Counter106.put ⟨f.toNat,a.toNat,b.toNat,c.toNat,d.toNat⟩,high) := by
  unfold pack; rw [Equiv.apply_symm_apply]; rfl

theorem expand_model (slots : BitVec 26240) (w : Counter106.Field) (high : BitVec 137) (d : Nat) (cs : List Nat) :
    expandWith (shortFields.symm (slots,w,high)) d cs =
      let u := Counter106.read w (Counter106.remainders d cs)
      fullFields.symm (slots,BitVec.ofNat 25 u.f,BitVec.ofNat 23 u.a,BitVec.ofNat 23 u.b,
        BitVec.ofNat 23 u.c,BitVec.ofNat 23 u.d,high,0) := by
  unfold expandWith; rw [Equiv.apply_symm_apply]; rfl

@[simp] theorem pack_expandWith (s : Short) (d : Nat) (cs : List Nat) :
    pack (expandWith s d cs) = s := by
  obtain ⟨⟨slots,w,high⟩,rfl⟩ := shortFields.symm.surjective s
  rw [expand_model]; dsimp only
  rw [pack_model]
  change shortFields.symm (slots, Counter106.put (nums _ _ _ _ _),high) = _
  rw [elems _ (Counter106.bounds _ _),Counter106.put_read]

theorem fits_expandWith (s : Short) (d : Nat) (cs : List Nat) : Fits (expandWith s d cs) := by
  obtain ⟨⟨slots,w,high⟩,rfl⟩ := shortFields.symm.surjective s
  rw [expand_model]; dsimp only
  unfold Fits counters
  rw [Equiv.apply_symm_apply]; dsimp only
  rw [elems _ (Counter106.bounds _ _)]
  exact Counter106.fits_read .. 

theorem expandWith_canonical (s : Short) (d : Nat) (cs : List Nat) : Canonical (expandWith s d cs) := by
  obtain ⟨⟨slots,w,high⟩,rfl⟩ := shortFields.symm.surjective s
  rw [expand_model]; simp only [Canonical,Equiv.apply_symm_apply]

theorem expandWith_pack (w : Long) (h : Canonical w) (hf : Fits w) :
    expandWith (pack w) (rawDigest w) (rawLayerCounters w) = w := by
  obtain ⟨⟨slots,f,a,b,c,d,high,pad⟩,rfl⟩ := fullFields.symm.surjective w
  simp only [Canonical,Equiv.apply_symm_apply] at h
  subst pad
  simp only [Fits,counters,Equiv.apply_symm_apply] at hf
  rw [pack_model,expand_model]
  simp only [rawDigest,rawLayerCounters,counters,Equiv.apply_symm_apply]
  change longWith slots (Counter106.read (Counter106.put (nums f a b c d)) (nums f a b c d)) high = _
  rw [Counter106.read_put _ hf]
  simp [longWith,nums]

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

def parts (s : Short) (d : Nat) (cs : List Nat) : SigParts :=
  let (slots,w,high) := shortFields s
  let u := Counter106.read w (Counter106.remainders d cs)
  withFields slots high u.f u.list

theorem decodeSig_expandWith (s : Short) (d : Nat) (cs : List Nat) :
    decodeSig frozen (expandWith s d cs) = some (parts s d cs) := by
  obtain ⟨⟨slots,w,high⟩,rfl⟩ := shortFields.symm.surjective s
  rw [expand_model]; dsimp only
  rw [decode_full]
  obtain ⟨hf,ha,hb,hc,hd⟩ := Counter106.bounds w (Counter106.remainders d cs)
  simp only [parts,Equiv.apply_symm_apply,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hf,Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt hd,Counter106.Five.list]

theorem base_counters (s : Short) (p : SigParts) (hp : decodeSig frozen (expand0 s) = some p) :
    p.dctr%106=0 ∧ p.dctr<2^25 ∧ p.ctrs.length=4 ∧
    ∀ i : Fin 4, (p.ctrs.getD i.val 0)%106=0 ∧ (p.ctrs.getD i.val 0)<2^23 := by
  rw [expand0,decodeSig_expandWith] at hp
  cases Option.some.inj hp
  unfold parts
  rcases shortFields s with ⟨slots,w,high⟩
  obtain ⟨f,a,b,c,d⟩ := Counter106.bounds w (Counter106.remainders 0 [])
  obtain ⟨rf,ra,rb,rc,rd⟩ := Counter106.residual w (Counter106.remainders 0 [])
  exact ⟨rf,f,rfl,fun i => by fin_cases i <;> first | exact ⟨ra,a⟩ | exact ⟨rb,b⟩ | exact ⟨rc,c⟩ | exact ⟨rd,d⟩⟩

private theorem parts_base (s : Short) (d : Nat) (cs : List Nat) :
    (parts s d cs).R=(parts s 0 []).R ∧ (parts s d cs).fparts=(parts s 0 []).fparts ∧
    (parts s d cs).lparts=(parts s 0 []).lparts := by
  unfold parts; rcases shortFields s with ⟨slots,w,high⟩; exact ⟨rfl,rfl,rfl⟩

private theorem group_eq (s : Short) (d : Nat) (cs : List Nat) :
    (parts s 0 []).dctr/106 = (parts s d cs).dctr/106 ∧
    ∀ k : Fin 4, ((parts s 0 []).ctrs.getD k.val 0)/106 = ((parts s d cs).ctrs.getD k.val 0)/106 := by
  unfold parts; rcases shortFields s with ⟨slots,w,high⟩
  obtain ⟨f,a,b,c,e⟩ := Counter106.quot w (Counter106.remainders d cs)
  exact ⟨f.symm,fun k => by fin_cases k <;> first | exact a.symm | exact b.symm | exact c.symm | exact e.symm⟩

theorem decode_expandWith (s : Short) (d : Nat) (cs : List Nat) (p : SigParts)
    (hp : decodeSig frozen (expand0 s)=some p) (hlen : cs.length=4) (hd : d/106=p.dctr/106)
    (hc : ∀ i : Fin 4, (cs.getD i.val 0)/106=(p.ctrs.getD i.val 0)/106) :
    decodeSig frozen (expandWith s d cs) = some {p with dctr:=d,ctrs:=cs} := by
  rw [expand0,decodeSig_expandWith] at hp; cases Option.some.inj hp
  rw [decodeSig_expandWith]
  unfold parts at *
  rcases ee : shortFields s with ⟨slots,w,high⟩
  rw [ee] at hd hc
  obtain ⟨n0,n1,n2,n3,rfl⟩ := List.length_eq_four.mp hlen
  let k := Counter106.remainders d [n0,n1,n2,n3]
  let u := Counter106.read w k
  obtain ⟨qf,q0,q1,q2,q3⟩ := Counter106.quot w k
  obtain ⟨rf,r0,r1,r2,r3⟩ := Counter106.residual w k
  have h0 := hc 0; have h1:=hc 1; have h2:=hc 2; have h3:=hc 3
  change d/106=(Counter106.read w (Counter106.remainders 0 [])).f/106 at hd
  change n0/106=(Counter106.read w (Counter106.remainders 0 [])).a/106 at h0
  change n1/106=(Counter106.read w (Counter106.remainders 0 [])).b/106 at h1
  change n2/106=(Counter106.read w (Counter106.remainders 0 [])).c/106 at h2
  change n3/106=(Counter106.read w (Counter106.remainders 0 [])).d/106 at h3
  change u.f%106=d%106 at rf
  change u.f/106=(Counter106.read w (Counter106.remainders 0 [])).f/106 at qf
  have e0 : u.f = d := by omega
  change u.a%106=n0%106 at r0
  change u.a/106=(Counter106.read w (Counter106.remainders 0 [])).a/106 at q0
  have e1 : u.a = n0 := by omega
  change u.b%106=n1%106 at r1
  change u.b/106=(Counter106.read w (Counter106.remainders 0 [])).b/106 at q1
  have e2 : u.b = n1 := by omega
  change u.c%106=n2%106 at r2
  change u.c/106=(Counter106.read w (Counter106.remainders 0 [])).c/106 at q2
  have e3 : u.c = n2 := by omega
  change u.d%106=n3%106 at r3
  change u.d/106=(Counter106.read w (Counter106.remainders 0 [])).d/106 at q3
  have e4 : u.d = n3 := by omega
  change some (withFields slots high u.f [u.a,u.b,u.c,u.d]) = _
  rw [e0,e1,e2,e3,e4]; rfl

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
  unfold rawDigest rawLayerCounters counters
  rcases he : fullFields w with ⟨slots,f,a,b,c,d,high,pad⟩
  rw [he] at canon e; dsimp only at canon; subst pad
  rw [← e,decode_full] at hp
  cases Option.some.inj hp
  exact ⟨rfl,rfl⟩

theorem fits_of_parts (w : Long) (p : SigParts) (hp : decodeSig frozen w=some p)
    (f : p.dctr<17801216) (a : p.ctrs.getD 0 0<4450304) (b : p.ctrs.getD 1 0<4233216)
    (c : p.ctrs.getD 2 0<3907584) (d : p.ctrs.getD 3 0<5969920) : Fits w := by
  obtain ⟨hd,hcs⟩ := counters_of_decode w p hp
  rw [←hd] at f
  rw [←hcs] at a b c d
  exact Counter106.fits_of_bounds (counters w) f a b c d

theorem expandWith_pack_of_decode (w : Long) (p : SigParts) (hp : decodeSig frozen w=some p) (hf : Fits w) :
    expandWith (pack w) p.dctr p.ctrs=w := by
  obtain ⟨d,cs⟩ := counters_of_decode w p hp
  rw [←d,←cs,expandWith_pack w (canonical_of_decode w p hp) hf]

theorem expandWith_pack_encode (p : SigParts) (hp : SigWellFormed frozen p) (hf : Fits (encodeSig frozen p)) :
    expandWith (pack (encodeSig frozen p)) p.dctr p.ctrs = encodeSig frozen p :=
  expandWith_pack_of_decode _ _ (roundTrip frozen (by decide) p hp) hf

theorem decode_base_of_decode (raw : Long) (p : SigParts) (hp : decodeSig frozen raw=some p) (hf : Fits raw) :
    ∃ p0, decodeSig frozen (expand0 (pack raw)) = some p0 ∧
      p0.R=p.R ∧ p0.fparts=p.fparts ∧ p0.lparts=p.lparts ∧ p0.dctr/106=p.dctr/106 ∧
      ∀ k : Fin 4, (p0.ctrs.getD k.val 0)/106=(p.ctrs.getD k.val 0)/106 := by
  let s := pack raw
  have hw : parts s p.dctr p.ctrs=p := by
    apply Option.some.inj
    rw [←decodeSig_expandWith,expandWith_pack_of_decode raw p hp hf,hp]
  have base := parts_base s p.dctr p.ctrs
  have group := group_eq s p.dctr p.ctrs
  rw [hw] at base group
  exact ⟨parts s 0 [],decodeSig_expandWith s 0 [],base.1.symm,base.2.1.symm,base.2.2.symm,group⟩

theorem pack_prefix (w : Long) (i : Nat) (hi : i<26240) : (pack w).getLsbD i=w.getLsbD i := by
  obtain ⟨⟨slots,f,a,b,c,d,high,pad⟩,rfl⟩ := fullFields.symm.surjective w
  rw [pack_model]
  change BitVec.getLsbD ((_ : BitVec 216) ++ slots) i = BitVec.getLsbD ((_ : BitVec 256) ++ slots) i
  simp only [BitVec.getLsbD_append,if_pos hi]

theorem expand0_prefix (s : Short) (i : Nat) (hi : i<26240) : (expand0 s).getLsbD i=s.getLsbD i := by
  obtain ⟨⟨slots,w,high⟩,rfl⟩ := shortFields.symm.surjective s
  rw [expand0,expand_model]
  change BitVec.getLsbD ((_ : BitVec 256) ++ slots) i = BitVec.getLsbD ((_ : BitVec 216) ++ slots) i
  simp only [BitVec.getLsbD_append,if_pos hi]

end ShrincsGolfCandidate.BigRung.GroupedWire
