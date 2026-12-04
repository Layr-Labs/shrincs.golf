import ShrincsGolfCandidate.Wct5.GroupedCanonical
import ShrincsGolfCandidate.Wct5.GroupedScheme

namespace ShrincsGolfCandidate.Wct5.GroupedScheme

open ShrincsGolf Scheme GroupedWire

open private ftsFrom_toNat htFrom_toNat from ShrincsGolfCandidate.Wct5.R117CounterCodec

def rounded (p : ParsedSig) : ParsedSig :=
  {p with
    ctrFts := BitVec.ofNat 28 (p.ctrFts.toNat / 4 * 4)
    ctrsHt := fun i => BitVec.ofNat 24 ((p.ctrsHt i).toNat / 2 * 2)}


private theorem high_same (s : Short) (o : Offsets) :
    R117SignatureCodec.publicHigh (amend s o) = R117SignatureCodec.publicHigh (baseWire s) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [R117SignatureCodec.publicHigh,BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and]
  rw [bit_amend _ _ _ (by omega), baseWire, bit_amend _ _ _ (by omega)]
  by_cases h : 27347+i < 27391
  · simp [replayBit,h]
  · simp [replayBit,show 27347+i=27391 by omega]
private theorem pre_same (s : Short) (o : Offsets) (i : Nat) (lt : i < 27347) :
    (amend s o).getLsbD i = (baseWire s).getLsbD i := by
  rw [baseWire, bit_amend _ _ _ (by omega), bit_amend _ _ _ (by omega)]
  simp [replayBit,show i < 27391 by omega]

private theorem payload_same (s : Short) (o : Offsets) :
    R117SignatureCodec.randomizer (amend s o) = R117SignatureCodec.randomizer (baseWire s) ∧
      R117SignatureCodec.node (amend s o) = R117SignatureCodec.node (baseWire s) := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [R117SignatureCodec.randomizer, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    exact pre_same _ _ _ (by omega)
  · funext k
    unfold R117SignatureCodec.node
    apply congrArg₂ BitVec.cons (pre_same _ _ _ (by have := k.isLt; omega))
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    exact pre_same _ _ _ (by have := k.isLt; omega)


private def keepF (s : Short) : BitVec 14 := s.extractLsb' 27391 14
private def keepHt (s : Short) (j : Fin 5) : BitVec 15 := s.extractLsb' (27405+15*j.val) 15
private def htOff (o : Offsets) (j : Fin 5) : BitVec 1 := (o (j.val+1)).extractLsb' 0 1

private theorem f_low (s : Short) (o : Offsets) :
    R117SignatureCodec.publicFtsLow (amend s o) = keepF s ++ o 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [R117SignatureCodec.publicFtsLow,BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and]
  rw [bit_amend _ _ _ (by omega), replayBit, if_neg (by omega), if_neg (by omega), BitVec.getLsbD_append]
  by_cases h : i < 2
  · simp [h,show 27392+i<27394 by omega]
  · simp only [if_neg h,if_neg (by omega : ¬27392+i<27394),if_pos (by omega : 27392+i<27408),
      keepF,BitVec.getLsbD_extractLsb',show i-2<14 by omega,decide_true,Bool.true_and]
    apply congrArg s.getLsbD; omega

private theorem ht_low (s : Short) (o : Offsets) (j : Fin 5) :
    R117SignatureCodec.publicHtLow (amend s o) j = keepHt s j ++ htOff o j := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hj := j.isLt
  simp only [R117SignatureCodec.publicHtLow,BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and]
  rw [bit_amend _ _ _ (by omega),replayBit,if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega)]
  dsimp only
  rw [show (27408+16*j.val+i-27408)/16 = j.val by omega,
    show (27408+16*j.val+i-27408)%16 = i by omega,BitVec.getLsbD_append]
  by_cases h : i=0
  · subst i; simp [htOff]
  · simp [h,show ¬i<1 by omega,keepHt,show i-1<15 by omega]
private theorem appendNat {m n : Nat} (a : BitVec m) (b : BitVec n) :
    (a ++ b).toNat = a.toNat * 2^n + b.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt, Nat.shiftLeft_eq]

private theorem ctr_fts (s : Short) (o : Offsets) :
    (parsedAt (amend s o)).ctrFts.toNat = (parsedAt (baseWire s)).ctrFts.toNat + (o 0).toNat ∧
    (parsedAt (baseWire s)).ctrFts.toNat % 4 = 0 := by
  simp only [parsedAt, ftsFrom_toNat, high_same s o]
  change (R117SignatureCodec.publicFtsLow (amend s o)).toNat + _ =
      (R117SignatureCodec.publicFtsLow (amend s (fun _ => 0))).toNat + _ + _ ∧
        ((R117SignatureCodec.publicFtsLow (amend s (fun _ => 0))).toNat + _) % 4 = 0
  rw [f_low s o, f_low s (fun _ => 0)]
  rw [appendNat,appendNat]
  have hz : (0 : BitVec 2).toNat = 0 := rfl
  omega

private theorem ctr_ht (s : Short) (o : Offsets) (j : Fin D_LAYERS) :
    ((parsedAt (amend s o)).ctrsHt j).toNat =
      ((parsedAt (baseWire s)).ctrsHt j).toNat + (htOff o j).toNat ∧
    ((parsedAt (baseWire s)).ctrsHt j).toNat % 2 = 0 := by
  change Fin 5 at j
  have hv (q : Offsets) := htFrom_toNat
    (R117SignatureCodec.publicHigh (amend s q)) (R117SignatureCodec.publicHtLow (amend s q)) j
  have ha := hv o
  have hb := hv (fun _ => 0)
  change (R117CounterCodec.htFrom _ _ j).toNat = (R117CounterCodec.htFrom _ _ j).toNat + _ ∧
    (R117CounterCodec.htFrom _ _ j).toNat % 2 = 0
  unfold baseWire
  rw [ha,hb, ht_low s o j, ht_low s (fun _ => 0) j]
  have hs := high_same s o
  unfold baseWire at hs
  rw [hs]
  have hz : htOff (fun _ => 0) j = 0 := rfl
  rw [hz]
  rw [appendNat,appendNat]
  have hz' : (0 : BitVec 1).toNat = 0 := rfl
  omega


private theorem parsed_of_decode {w : Long} {p : ParsedSig} (hd : decodeSig w = some p) :
    parsedAt w = p := Option.some.inj hd

theorem base_aligned {s : Short} {p : ParsedSig} (hd : decodeSig (baseWire s) = some p) :
    p.ctrFts.toNat % 4 = 0 ∧ ∀ i, (p.ctrsHt i).toNat % 2 = 0 := by
  rw [← parsed_of_decode hd]
  exact ⟨(ctr_fts s (fun _ => 0)).2, fun i => (ctr_ht s (fun _ => 0) i).2⟩

private theorem parsed_ext {p q : ParsedSig} (hr : p.r = q.r) (hn : p.nodes = q.nodes)
    (hf : p.ctrFts = q.ctrFts) (ht : ∀ i, p.ctrsHt i = q.ctrsHt i) : p = q := by
  cases p; cases q
  cases hr; cases hn; cases hf; cases funext ht
  rfl


private theorem round_eq {n m : Nat} {u v : BitVec n} {k : BitVec m}
    (h : u.toNat = v.toNat + k.toNat) (hv : v.toNat % 2^m = 0) :
    v = BitVec.ofNat n (u.toNat/(2^m)*(2^m)) := by
  have hk := k.isLt
  have e := Nat.mod_add_div v.toNat (2^m)
  rw [hv,Nat.zero_add] at e
  have hd : u.toNat/2^m=v.toNat/2^m := by
    rw [h,← e,Nat.mul_add_div (by positivity : 0<2^m),Nat.div_eq_of_lt hk,Nat.add_zero,e]
  rw [hd,Nat.mul_comm,e,BitVec.ofNat_toNat,BitVec.setWidth_eq]
private theorem round_parsed (s : Short) (o : Offsets) :
    parsedAt (baseWire s) = rounded (parsedAt (amend s o)) := by
  have h := payload_same s o
  apply parsed_ext h.1.symm h.2.symm (round_eq (ctr_fts s o).1 (ctr_fts s o).2)
  intro j
  exact round_eq (ctr_ht s o j).1 (ctr_ht s o j).2


theorem decode_base_pack {w : Long} {p : ParsedSig} (hd : decodeSig w = some p)
    (hz : w.getLsbD 27391 = false) : decodeSig (baseWire (pack w)) = some (rounded p) := by
  have hp := round_parsed (pack w) (offsetsOf w)
  rw [amend_pack w hz,parsed_of_decode hd] at hp
  exact congrArg some hp

/-- Offset bits used when six raw counters are recovered by their group scans. -/
def recoveredOffsets (f : Nat) (cs : Nat → Nat) : Offsets :=
  fun lane => BitVec.ofNat 2 (if lane=0 then f else cs (lane-1))

theorem finish_of_within_group {s : Short} {p : ParsedSig} {f : Nat} {cs : Nat → Nat}
    (hd : decodeSig (baseWire s) = some p)
    (hf : p.ctrFts.toNat ≤ f ∧ f < p.ctrFts.toNat+4)
    (hc : ∀ i : Fin D_LAYERS,
      (p.ctrsHt i).toNat ≤ cs i.val ∧ cs i.val < (p.ctrsHt i).toNat+2) :
    finish s p f cs = some (amend s (recoveredOffsets f cs)) := by
  let o := recoveredOffsets f cs
  let w := amend s o
  have ep := parsed_of_decode hd
  have af : (parsedAt w).ctrFts.toNat = f := by
    have hh := ctr_fts s o
    rw [ep] at hh
    change (parsedAt w).ctrFts.toNat = p.ctrFts.toNat + (BitVec.ofNat 2 f).toNat ∧ _ at hh
    simp only [BitVec.toNat_ofNat] at hh
    omega
  have ac (i : Fin D_LAYERS) : ((parsedAt w).ctrsHt i).toNat = cs i.val := by
    have hh := ctr_ht s o i
    rw [ep] at hh
    have hoff : (htOff o i).toNat = cs i.val % 2 := by
      simp [htOff,o,recoveredOffsets,BitVec.extractLsb'_toNat]
    rw [hoff] at hh
    have hi := hc i
    change ((parsedAt w).ctrsHt i).toNat = (p.ctrsHt i).toNat + cs i.val % 2 ∧
      (p.ctrsHt i).toNat % 2 = 0 at hh
    omega
  have fb : f < 2^28 := af ▸ (parsedAt w).ctrFts.isLt
  have cb (i : Fin D_LAYERS) : cs i.val < 2^24 := (ac i) ▸ ((parsedAt w).ctrsHt i).isLt
  have pe : parsedAt w = {p with ctrFts := BitVec.ofNat 28 f, ctrsHt := fun i => BitVec.ofNat 24 (cs i.val)} := by
    have hp := payload_same s o
    have pr : (parsedAt (baseWire s)).r = p.r := congrArg ParsedSig.r ep
    have pn : (parsedAt (baseWire s)).nodes = p.nodes := congrArg ParsedSig.nodes ep
    apply parsed_ext (hp.1.trans pr) (hp.2.trans pn)
    · apply BitVec.eq_of_toNat_eq
      simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fb] using af
    · intro i
      apply BitVec.eq_of_toNat_eq
      simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (cb i)] using ac i
  have dec : decodeSig w = some _ := congrArg some pe
  exact if_pos ⟨fb,cb,dec⟩

theorem finish_of_in_groups {s : Short} {p : ParsedSig} {f : Nat} {cs : Nat → Nat}
    (hd : decodeSig (baseWire s) = some p)
    (hf : p.ctrFts.toNat ≤ f ∧ f < p.ctrFts.toNat+4)
    (hc : ∀ i : Fin D_LAYERS,
      (p.ctrsHt i).toNat ≤ cs i.val ∧ cs i.val < (p.ctrsHt i).toNat+2) :
    (finish s p f cs).isSome := by rw [finish_of_within_group hd hf hc]; rfl

private theorem round_bounds {n : Nat} (x : BitVec n) (k : Nat) (hk : 0 < k) :
    (BitVec.ofNat n (x.toNat/k*k)).toNat ≤ x.toNat ∧
      x.toNat < (BitVec.ofNat n (x.toNat/k*k)).toNat+k := by
  have hx := x.isLt
  have hh := Nat.mod_add_div x.toNat k
  rw [Nat.mul_comm k] at hh
  have hm := Nat.mod_lt x.toNat hk
  have hb : x.toNat/k*k < 2^n := by omega
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hb]
  omega

theorem finish_pack {w : Long} {p : ParsedSig} {cs : Nat → Nat} (hd : decodeSig w = some p)
    (hz : w.getLsbD 27391 = false) (hcs : ∀ i : Fin D_LAYERS, cs i.val = (p.ctrsHt i).toNat) :
    finish (pack w) (rounded p) p.ctrFts.toNat cs = some w := by
  have hb := decode_base_pack hd hz
  have hf := round_bounds p.ctrFts 4 (by decide)
  have hc (i : Fin D_LAYERS) : ((rounded p).ctrsHt i).toNat ≤ cs i.val ∧
      cs i.val < ((rounded p).ctrsHt i).toNat + 2 := by
    rw [hcs i]; exact round_bounds (p.ctrsHt i) 2 (by decide)
  have hs := finish_of_within_group hb hf hc
  have d := (finish_spec _ _ _ _ _ hs).2.2.2
  have dp : decodeSig (amend (pack w) (recoveredOffsets p.ctrFts.toNat cs)) = some p := by
    convert d using 1
    apply congrArg some
    apply parsed_ext
    · rfl
    · rfl
    · change p.ctrFts = BitVec.ofNat _ p.ctrFts.toNat
      simp
    · intro i
      change p.ctrsHt i = BitVec.ofNat _ (cs i.val)
      simp [hcs]
  exact hs.trans (congrArg some (decodeSig_inj dp hd))

end ShrincsGolfCandidate.Wct5.GroupedScheme
