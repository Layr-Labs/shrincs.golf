import ShrincsGolfCandidate.Bgs4.CompactWireViews

/-!
# 2,996-byte wire format: 104-bit counter suffix with verifier scan

The 2,983-byte prefix is unchanged. The last 13 bytes carry the low 25 bits of the
message-digest counter, the low limbs of the four hypertree *bases* `ctr_l / 4`
(widths 17, 17, 16, 18) and the same 11-bit colex rank of the four high quotients
used by the 2,997-byte codec (`ctr_l >> 19, ctr_l >> 19, ctr_l >> 18, ctr_l >> 20`,
which equal `base_l >> 17, base_l >> 17, base_l >> 16, base_l >> 18`).

The verifier recovers each base and scans the four counters `4 * base_l + j`, `j < 4`.
`expandAt j s` is the long signature with counters `4 * base_l + j_l`.
-/

namespace ShrincsGolfCandidate.Bgs4.ScanWire
open ShrincsGolf Scheme
open CompactWire (cut Five raw longTail)
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 30000

abbrev Short := Bytes 2996
abbrev Long := CompactWire.Long

abbrev compactT := BitVec 25 × BitVec 17 × BitVec 17 × BitVec 16 × BitVec 18 × BitVec 11
def compact : BitVec 104 ≃ compactT :=
  (cut 25 79).trans (Equiv.prodCongr (Equiv.refl _) ((cut 17 62).trans (Equiv.prodCongr (Equiv.refl _)
    ((cut 17 45).trans (Equiv.prodCongr (Equiv.refl _) ((cut 16 29).trans (Equiv.prodCongr (Equiv.refl _)
      (cut 18 11))))))))

/-- High quotients of the four bases. For `a = ctr/4` this is `CompactWire.high` of the counters. -/
def high (a b c d : Nat) : CompactColex.Highs := ⟨a/131072, b/131072, c/65536, d/262144⟩

/-- The 104-bit suffix for FTS counter `f` and HT bases `a b c d`. -/
def tail (f a b c d : Nat) : BitVec 104 := compact.symm
  (BitVec.ofNat 25 f, BitVec.ofNat 17 a, BitVec.ofNat 17 b, BitVec.ofNat 16 c, BitVec.ofNat 18 d,
   BitVec.ofNat 11 (CompactColex.rank (CompactColex.bars (high a b c d))))

/-- FTS counter and the four HT bases recovered from a 104-bit suffix. -/
def decoded (v : BitVec 104) : Five :=
  let (f,a,b,c,d,r) := compact v
  let h := CompactColex.decode r.toNat
  (f.toNat, 131072*h.h0+a.toNat, 131072*h.h1+b.toNat, 65536*h.h2+c.toNat, 262144*h.h3+d.toNat)

/-- Scan offsets for the four layers. -/
abbrev Offs := Nat × Nat × Nat × Nat

def OffsOk (j : Offs) : Prop := j.1 < 4 ∧ j.2.1 < 4 ∧ j.2.2.1 < 4 ∧ j.2.2.2 < 4

/-- Offset of layer `l`. -/
def offAt (j : Offs) : Fin 4 → Nat
  | ⟨0, _⟩ => j.1
  | ⟨1, _⟩ => j.2.1
  | ⟨2, _⟩ => j.2.2.1
  | ⟨3, _⟩ => j.2.2.2

/-- Counters `4 * base + j`. -/
def scale (v : Five) (j : Offs) : Five :=
  let (f,a,b,c,d) := v
  let (j0,j1,j2,j3) := j
  (f, 4*a+j0, 4*b+j1, 4*c+j2, 4*d+j3)

def packTail (v : BitVec 120) : BitVec 104 :=
  let (f,a,b,c,d) := raw v; tail f (a/4) (b/4) (c/4) (d/4)

/-- Signer-side quotient: keep the prefix, replace the 120-bit counter field by the 104-bit suffix. -/
def pack (w : Long) : Short := let (p,v) := cut 23864 120 w; (cut 23864 104).symm (p,packTail v)

/-- Long signature whose HT counters are `4 * base_l + j_l`. -/
def expandAt (j : Offs) (s : Short) : Long :=
  let (p,v) := cut 23864 104 s; (cut 23864 120).symm (p,longTail (scale (decoded v) j))

/-- The verifier's starting point: all offsets zero. -/
def expand0 (s : Short) : Long := expandAt (0,0,0,0) s

/-- The low two bits of each HT counter of a long signature. -/
def offsOf (w : Long) : Offs :=
  let (_,a,b,c,d) := raw ((cut 23864 120 w).2); (a%4, b%4, c%4, d%4)

/-! ## Private helpers -/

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

/-- Decoded bases leave room for the scan: `4 * base + 3` fits the long counter field. -/
private theorem decoded_bounds (v : BitVec 104) :
    (decoded v).1 < 2^25 ∧ 4*(decoded v).2.1+3 < 2^23 ∧ 4*(decoded v).2.2.1+3 < 2^23 ∧
      4*(decoded v).2.2.2.1+3 < 2^24 ∧ 4*(decoded v).2.2.2.2+3 < 2^24 := by
  obtain ⟨⟨f,a,b,c,d,r⟩,rfl⟩ := compact.symm.surjective v
  have hfit := (CompactColex.decode_spec r.toNat (r.isLt.trans_le (by decide))).1
  have hf := f.isLt
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  simp only [decoded, Equiv.apply_symm_apply]
  generalize CompactColex.decode r.toNat = h at hfit ⊢
  change h.h3+(h.h2+(h.h1+(h.h0+0)))≤13 at hfit
  omega

/-- Re-encoding the decoded fields gives back the suffix. -/
private theorem tail_decoded (v : BitVec 104) :
    tail (decoded v).1 (decoded v).2.1 (decoded v).2.2.1 (decoded v).2.2.2.1 (decoded v).2.2.2.2 = v := by
  obtain ⟨⟨f,a,b,c,d,r⟩,rfl⟩ := compact.symm.surjective v
  obtain ⟨hfit,hrank⟩ := CompactColex.decode_spec r.toNat (r.isLt.trans_le (by decide))
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  simp only [decoded, Equiv.apply_symm_apply]
  generalize CompactColex.decode r.toNat = h at hfit hrank ⊢
  have hi : high (131072*h.h0+a.toNat) (131072*h.h1+b.toNat) (65536*h.h2+c.toNat)
      (262144*h.h3+d.toNat) = h := by
    cases h with | mk x y z t =>
      simp only [high,CompactColex.Highs.mk.injEq]; omega
  simp only [tail,hi,hrank,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  apply congrArg compact.symm
  simp only [Prod.mk.injEq,and_true,true_and]
  exact ⟨BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega),
    BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega),
    BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega),
    BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega)⟩

private theorem raw_longTail (f a b c d : Nat) (hf : f<2^26) (ha : a<2^23) (hb : b<2^23)
    (hc : c<2^24) (hd : d<2^24) : raw (longTail (f,a,b,c,d)) = (f,a,b,c,d) := by
  simp only [longTail,raw,Equiv.apply_symm_apply,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hf,
    Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt hd]

private theorem read_tail (f a b c d : Nat) (hf : f<2^25)
    (fit : (CompactColex.bars (high a b c d)).sum≤12) :
    decoded (tail f a b c d) = (f,a,b,c,d) := by
  have hr : CompactColex.rank (CompactColex.bars (high a b c d)) < 2048 := by
    apply (CompactColex.rank_lt _).trans_le
    change ((CompactColex.bars (high a b c d)).sum+4).choose 4 ≤ 2048
    exact (Nat.choose_le_choose 4 (Nat.add_le_add_right fit 4)).trans (by decide)
  have hg : CompactColex.Fits (high a b c d) := Nat.le_trans fit (by decide)
  simp only [tail,decoded,Equiv.apply_symm_apply,BitVec.toNat_ofNat]
  change CompactColex.rank (CompactColex.bars (high a b c d)) < 2^11 at hr
  rw [Nat.mod_eq_of_lt hr,CompactColex.decode_rank _ hg]
  simp only [high,Prod.mk.injEq,Nat.mod_eq_of_lt hf]
  exact ⟨trivial,Nat.div_add_mod _ _,Nat.div_add_mod _ _,Nat.div_add_mod _ _,Nat.div_add_mod _ _⟩

private theorem high_div4' (a b c d : Nat) :
    high (a/4) (b/4) (c/4) (d/4) = CompactWire.high a b c d := by
  simp only [high, CompactWire.high, Nat.div_div_eq_div_mul]

/-- Scanning any in-range offsets and re-packing gives back the suffix. -/
private theorem join_scale (v : BitVec 104) (j : Offs) (hj : OffsOk j) :
    packTail (longTail (scale (decoded v) j)) = v := by
  have hb := decoded_bounds v
  have ht := tail_decoded v
  obtain ⟨j0,j1,j2,j3⟩ := j
  obtain ⟨hj0,hj1,hj2,hj3⟩ := hj
  generalize decoded v = X at hb ht ⊢
  obtain ⟨F,A,B,C,D⟩ := X
  obtain ⟨hF,hA,hB,hC,hD⟩ := hb
  dsimp only at hF hA hB hC hD ht hj0 hj1 hj2 hj3
  show packTail (longTail (F, 4*A+j0, 4*B+j1, 4*C+j2, 4*D+j3)) = v
  unfold packTail
  rw [raw_longTail _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]
  show tail F ((4*A+j0)/4) ((4*B+j1)/4) ((4*C+j2)/4) ((4*D+j3)/4) = v
  rw [show (4*A+j0)/4 = A by omega, show (4*B+j1)/4 = B by omega,
    show (4*C+j2)/4 = C by omega, show (4*D+j3)/4 = D by omega]
  exact ht

/-- `decodeSig` of a long signature given by its prefix and its five plain counter fields. -/
private theorem decodeSig_split (sig : Long) (P : BitVec 23864) (x : CompactWire.plainT)
    (hs : sig = (cut 23864 120).symm (P, CompactWire.plain.symm x)) :
    decodeSig sig = some
      { r := P.extractLsb' 0 128
        nodes := fun k => mkNode (P.extractLsb' (128 + 128 * k.val) 128) (P.getLsbD (23680 + k.val))
        ctrFts := x.1
        ctrsHt := fun l =>
          match l with
          | ⟨0, _⟩ => x.2.1.setWidth 24
          | ⟨1, _⟩ => x.2.2.1.setWidth 24
          | ⟨2, _⟩ => x.2.2.2.1
          | ⟨3, _⟩ => x.2.2.2.2 } := by
  obtain ⟨x0,x1,x2,x3,x4⟩ := x
  have hx := CompactWire.plain.apply_symm_apply (x0,x1,x2,x3,x4)
  generalize CompactWire.plain.symm (x0,x1,x2,x3,x4) = T at hs hx
  subst hs
  have hx' : (T.extractLsb' 0 26, (T.extractLsb' 26 94).extractLsb' 0 23,
      ((T.extractLsb' 26 94).extractLsb' 23 71).extractLsb' 0 23,
      (((T.extractLsb' 26 94).extractLsb' 23 71).extractLsb' 23 48).extractLsb' 0 24,
      (((T.extractLsb' 26 94).extractLsb' 23 71).extractLsb' 23 48).extractLsb' 24 24) =
      (x0,x1,x2,x3,x4) := hx
  simp (disch := decide) only [subcut, Prod.mk.injEq] at hx'
  obtain ⟨p0,p1,p2,p3,p4⟩ := hx'
  have e : ∀ i len, i + len ≤ 120 → (T ++ P).extractLsb' (23864 + i) len = T.extractLsb' i len := by
    intro i len _
    rw [BitVec.extractLsb'_append_eq_of_le (show 23864 ≤ 23864 + i by omega),
      Nat.add_sub_cancel_left]
  have hpre : ∀ i len, i + len ≤ 23864 → (T ++ P).extractLsb' i len = P.extractLsb' i len :=
    fun _ _ h => BitVec.extractLsb'_append_eq_of_add_le h
  have hbit : ∀ i, i < 23864 → (T ++ P).getLsbD i = P.getLsbD i :=
    fun _ h => BitVec.getLsbD_append.trans (if_pos h)
  unfold decodeSig
  simp only [Option.some.injEq, ParsedSig.mk.injEq]
  refine ⟨hpre 0 128 (by decide), funext fun k => ?_, (e 0 26 (by decide)).trans p0,
    funext fun l => ?_⟩
  · have hk := k.isLt
    unfold TOTAL_NODES at hk
    exact congrArg₂ mkNode (hpre _ _ (by omega)) (hbit _ (by omega))
  · fin_cases l
    · exact congrArg (BitVec.setWidth 24) ((e 26 23 (by decide)).trans p1)
    · exact congrArg (BitVec.setWidth 24) ((e 49 23 (by decide)).trans p2)
    · exact (e 72 24 (by decide)).trans p3
    · exact (e 96 24 (by decide)).trans p4

/-! ## Interface lemmas (proved in this file) -/

/-- Every short signature round-trips through every in-range offset choice. -/
theorem pack_expandAt (s : Short) (j : Offs) (hj : OffsOk j) : pack (expandAt j s) = s := by
  obtain ⟨⟨p,v⟩,rfl⟩ := (cut 23864 104).symm.surjective s
  simp only [pack,expandAt,Equiv.apply_symm_apply,join_scale v j hj]

/-- Honest signatures in the fit region are recovered with their own offsets. -/
theorem expandAt_pack_of_fit (w : Long) (fit : CompactWire.FitsRaw w) :
    expandAt (offsOf w) (pack w) = w := by
  obtain ⟨⟨p,v⟩,rfl⟩ := (cut 23864 120).symm.surjective w
  obtain ⟨⟨f,a,b,c,d⟩,rfl⟩ := CompactWire.plain.symm.surjective v
  simp only [CompactWire.FitsRaw,raw,Equiv.apply_symm_apply] at fit
  rw [← high_div4'] at fit
  simp only [expandAt,pack,offsOf,packTail,raw,Equiv.apply_symm_apply,
    read_tail _ _ _ _ _ fit.1 fit.2,scale,Nat.div_add_mod,longTail,BitVec.ofNat_toNat,
    BitVec.setWidth_eq]
  rfl

theorem offsOf_ok (w : Long) : OffsOk (offsOf w) := by
  unfold offsOf OffsOk
  generalize raw ((cut 23864 120 w).2) = x
  obtain ⟨f,a,b,c,d⟩ := x
  exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide),
    Nat.mod_lt _ (by decide)⟩

theorem pack_prefix (w : Long) (k : Nat) (hk : k < 23864) : (pack w).getLsbD k = w.getLsbD k := by
  change ((packTail ((cut 23864 120 w).2)) ++ w.extractLsb' 0 23864).getLsbD k=_
  exact (low_bit _ _ k hk).trans (low_cut _ k 23864 hk)

theorem expandAt_prefix (j : Offs) (s : Short) (k : Nat) (hk : k < 23864) :
    (expandAt j s).getLsbD k = s.getLsbD k := by
  change (longTail (scale (decoded ((cut 23864 104 s).2)) j) ++ s.extractLsb' 0 23864).getLsbD k=_
  exact (low_bit _ _ k hk).trans (low_cut _ k 23864 hk)

set_option maxHeartbeats 400000 in
/-- The decoded counters of `expand0 s` are `4 * base`, with room for the scan. -/
theorem decode_expand0 (s : Short) (p : ParsedSig) (hp : decodeSig (expand0 s) = some p) :
    decoded (s.extractLsb' 23864 104) =
      (p.ctrFts.toNat, (p.ctrsHt ⟨0,by decide⟩).toNat/4, (p.ctrsHt ⟨1,by decide⟩).toNat/4,
        (p.ctrsHt ⟨2,by decide⟩).toNat/4, (p.ctrsHt ⟨3,by decide⟩).toNat/4) ∧
    ∀ l : Fin 4, (p.ctrsHt l).toNat % 4 = 0 ∧ (p.ctrsHt l).toNat + 3 < htMaxCtr l.val := by
  have hb := decoded_bounds (s.extractLsb' 23864 104)
  generalize hX : decoded (s.extractLsb' 23864 104) = X at hb
  obtain ⟨F,A,B,C,D⟩ := X
  obtain ⟨hF,hA,hB,hC,hD⟩ := hb
  dsimp only at hF hA hB hC hD
  have e0 : expand0 s = (cut 23864 120).symm (s.extractLsb' 0 23864,
      longTail (scale (decoded (s.extractLsb' 23864 104)) (0,0,0,0))) := rfl
  rw [hX] at e0
  replace e0 : expand0 s = (cut 23864 120).symm (s.extractLsb' 0 23864, CompactWire.plain.symm
      (BitVec.ofNat 26 F, BitVec.ofNat 23 (4*A+0), BitVec.ofNat 23 (4*B+0),
        BitVec.ofNat 24 (4*C+0), BitVec.ofNat 24 (4*D+0))) := e0
  rw [decodeSig_split _ _ _ e0] at hp
  injection hp with hp
  subst hp
  refine ⟨?_, fun l => ?_⟩
  · show (F,A,B,C,D) = ((BitVec.ofNat 26 F).toNat, ((BitVec.ofNat 23 (4*A+0)).setWidth 24).toNat/4,
      ((BitVec.ofNat 23 (4*B+0)).setWidth 24).toNat/4, (BitVec.ofNat 24 (4*C+0)).toNat/4,
      (BitVec.ofNat 24 (4*D+0)).toNat/4)
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Prod.mk.injEq]
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  · fin_cases l
    · show ((BitVec.ofNat 23 (4*A+0)).setWidth 24).toNat % 4 = 0 ∧
        ((BitVec.ofNat 23 (4*A+0)).setWidth 24).toNat + 3 < 2^23
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    · show ((BitVec.ofNat 23 (4*B+0)).setWidth 24).toNat % 4 = 0 ∧
        ((BitVec.ofNat 23 (4*B+0)).setWidth 24).toNat + 3 < 2^23
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    · show (BitVec.ofNat 24 (4*C+0)).toNat % 4 = 0 ∧ (BitVec.ofNat 24 (4*C+0)).toNat + 3 < 2^24
      simp only [BitVec.toNat_ofNat]
      omega
    · show (BitVec.ofNat 24 (4*D+0)).toNat % 4 = 0 ∧ (BitVec.ofNat 24 (4*D+0)).toNat + 3 < 2^24
      simp only [BitVec.toNat_ofNat]
      omega

set_option maxHeartbeats 400000 in
/-- Changing the offsets only moves the HT counters. -/
theorem decodeSig_expandAt (s : Short) (j : Offs) (hj : OffsOk j) (p : ParsedSig)
    (hp : decodeSig (expand0 s) = some p) :
    decodeSig (expandAt j s) =
      some { p with ctrsHt := fun l => BitVec.ofNat 24 ((p.ctrsHt l).toNat + offAt j l) } := by
  have hb := decoded_bounds (s.extractLsb' 23864 104)
  obtain ⟨j0,j1,j2,j3⟩ := j
  obtain ⟨hj0,hj1,hj2,hj3⟩ := hj
  dsimp only at hj0 hj1 hj2 hj3
  generalize hX : decoded (s.extractLsb' 23864 104) = X at hb
  obtain ⟨F,A,B,C,D⟩ := X
  obtain ⟨hF,hA,hB,hC,hD⟩ := hb
  dsimp only at hF hA hB hC hD
  have e0 : expand0 s = (cut 23864 120).symm (s.extractLsb' 0 23864,
      longTail (scale (decoded (s.extractLsb' 23864 104)) (0,0,0,0))) := rfl
  rw [hX] at e0
  replace e0 : expand0 s = (cut 23864 120).symm (s.extractLsb' 0 23864, CompactWire.plain.symm
      (BitVec.ofNat 26 F, BitVec.ofNat 23 (4*A+0), BitVec.ofNat 23 (4*B+0),
        BitVec.ofNat 24 (4*C+0), BitVec.ofNat 24 (4*D+0))) := e0
  have ej : expandAt (j0,j1,j2,j3) s = (cut 23864 120).symm (s.extractLsb' 0 23864,
      longTail (scale (decoded (s.extractLsb' 23864 104)) (j0,j1,j2,j3))) := rfl
  rw [hX] at ej
  replace ej : expandAt (j0,j1,j2,j3) s = (cut 23864 120).symm (s.extractLsb' 0 23864,
      CompactWire.plain.symm (BitVec.ofNat 26 F, BitVec.ofNat 23 (4*A+j0), BitVec.ofNat 23 (4*B+j1),
        BitVec.ofNat 24 (4*C+j2), BitVec.ofNat 24 (4*D+j3))) := ej
  rw [decodeSig_split _ _ _ e0] at hp
  rw [decodeSig_split _ _ _ ej]
  injection hp with hp
  subst hp
  simp only [Option.some.injEq, ParsedSig.mk.injEq, true_and]
  funext l
  apply BitVec.eq_of_toNat_eq
  fin_cases l
  · show ((BitVec.ofNat 23 (4*A+j0)).setWidth 24).toNat =
      (BitVec.ofNat 24 (((BitVec.ofNat 23 (4*A+0)).setWidth 24).toNat + j0)).toNat
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  · show ((BitVec.ofNat 23 (4*B+j1)).setWidth 24).toNat =
      (BitVec.ofNat 24 (((BitVec.ofNat 23 (4*B+0)).setWidth 24).toNat + j1)).toNat
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  · show (BitVec.ofNat 24 (4*C+j2)).toNat = (BitVec.ofNat 24 ((BitVec.ofNat 24 (4*C+0)).toNat + j2)).toNat
    simp only [BitVec.toNat_ofNat]
    omega
  · show (BitVec.ofNat 24 (4*D+j3)).toNat = (BitVec.ofNat 24 ((BitVec.ofNat 24 (4*D+0)).toNat + j3)).toNat
    simp only [BitVec.toNat_ofNat]
    omega

/-- The signer's suffix, for the machine packer. -/
theorem pack_tail_encoded (p : ParsedSig) (hp : Encodable p) :
    (pack (encodeSig p)).extractLsb' 23864 104 =
      tail p.ctrFts.toNat ((p.ctrsHt ⟨0,by decide⟩).toNat/4) ((p.ctrsHt ⟨1,by decide⟩).toNat/4)
        ((p.ctrsHt ⟨2,by decide⟩).toNat/4) ((p.ctrsHt ⟨3,by decide⟩).toNat/4) := by
  have dec := CompactWire.raw_eq _ p (decodeSig_encodeSig p hp)
  change (packTail ((cut 23864 120 (encodeSig p)).2) ++ (cut 23864 120 (encodeSig p)).1).extractLsb' 23864 104=_
  rw [BitVec.extractLsb'_append_eq_left]
  unfold packTail
  rw [dec]

/-- The rank stored by `pack` equals the 2,997-byte codec's rank (same high quotients). -/
theorem high_div4 (a b c d : Nat) : high (a/4) (b/4) (c/4) (d/4) = CompactWire.high a b c d := by
  simp only [high, CompactWire.high, Nat.div_div_eq_div_mul]

end ShrincsGolfCandidate.Bgs4.ScanWire
