import ShrincsGolfCandidate.Wct5.GroupedScheme

namespace ShrincsGolfCandidate.Wct5.GroupedScheme

open ShrincsGolf Scheme GroupedWire

def rounded (p : ParsedSig) : ParsedSig :=
  {p with
    ctrFts := BitVec.ofNat 28 (p.ctrFts.toNat / 8 * 8)
    ctrsHt := fun i => BitVec.ofNat 24 ((p.ctrsHt i).toNat / 8 * 8)}

private theorem high_same (s : Short) (o : Offsets) :
    R117SignatureCodec.publicHigh (amend s o) = R117SignatureCodec.publicHigh (baseWire s) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [R117SignatureCodec.publicHigh, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  rw [bit_amend _ _ _ (by omega), baseWire, bit_amend _ _ _ (by omega)]
  simp only [replayBit,if_neg (by omega : ¬27572+i < 27476), if_neg (by omega : ¬27572+i < 27572)]

private theorem pre_same (s : Short) (o : Offsets) (i : Nat) (lt : i < 27476) :
    (amend s o).getLsbD i = (baseWire s).getLsbD i := by
  rw [baseWire, bit_amend _ _ _ (by omega), bit_amend _ _ _ (by omega)]
  simp [replayBit, lt]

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

private def lane (w : Long) (j : Nat) : BitVec 16 := w.extractLsb' (27476+16*j) 16
private def kept (s : Short) (j : Nat) : BitVec 13 := s.extractLsb' (27476+13*j) 13

private theorem lane_amend (s : Short) (o : Offsets) (j : Nat) (hj : j < 6) :
    lane (amend s o) j = kept s j ++ o j := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [lane, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  rw [bit_amend _ _ _ (by omega), replayBit, if_neg (by omega), if_pos (by omega)]
  dsimp only
  rw [show (27476+16*j+i-27476)/16=j by omega,show (27476+16*j+i-27476)%16=i by omega]
  have ha := @BitVec.getLsbD_append 13 3 i (kept s j) (o j)
  rw [ha]
  by_cases h : i < 3
  · simp [h]
  · simp [h, kept, show i-3<13 by omega]

private theorem lane_nat (s : Short) (o : Offsets) (j : Nat) (hj : j < 6) :
    (lane (amend s o) j).toNat = (kept s j).toNat*8 + (o j).toNat := by
  rw [lane_amend _ _ _ hj, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (o j).isLt,
    Nat.shiftLeft_eq]

private theorem f_low (s : Short) (o : Offsets) :
    (R117SignatureCodec.publicFtsLow (amend s o)).toNat = (kept s 0).toNat * 8 + (o 0).toNat :=
  lane_nat _ _ 0 (by decide)

private theorem ht_low (s : Short) (o : Offsets) (j : Fin 5) :
    (R117SignatureCodec.publicHtLow (amend s o) j).toNat =
      (kept s (j.val+1)).toNat * 8 + (o (j.val+1)).toNat := by
  simpa only [R117SignatureCodec.publicHtLow, lane,
    show 27476+16*(j.val+1)=27492+16*j.val by omega] using lane_nat s o (j.val+1) (by omega)


private theorem ctr_fts (s : Short) (o : Offsets) :
    (parsedAt (amend s o)).ctrFts.toNat = (parsedAt (baseWire s)).ctrFts.toNat + (o 0).toNat ∧
    (parsedAt (baseWire s)).ctrFts.toNat % 8 = 0 := by
  simp only [parsedAt, R117CounterCodec.ftsFrom_toNat, high_same s o]
  change (R117SignatureCodec.publicFtsLow (amend s o)).toNat + _ =
      (R117SignatureCodec.publicFtsLow (amend s (fun _ => 0))).toNat + _ + _ ∧
        ((R117SignatureCodec.publicFtsLow (amend s (fun _ => 0))).toNat + _) % 8 = 0
  rw [f_low s o, f_low s (fun _ => 0)]
  have hz : (0 : BitVec 3).toNat = 0 := rfl
  omega

private theorem ctr_ht (s : Short) (o : Offsets) (j : Fin D_LAYERS) :
    ((parsedAt (amend s o)).ctrsHt j).toNat =
      ((parsedAt (baseWire s)).ctrsHt j).toNat + (o (j.val+1)).toNat ∧
    ((parsedAt (baseWire s)).ctrsHt j).toNat % 8 = 0 := by
  change Fin 5 at j
  have hv (q : Offsets) := R117CounterCodec.htFrom_toNat
    (R117SignatureCodec.publicHigh (amend s q)) (R117SignatureCodec.publicHtLow (amend s q)) j
  have ha := hv o
  have hb := hv (fun _ => 0)
  change (R117CounterCodec.htFrom _ _ j).toNat = (R117CounterCodec.htFrom _ _ j).toNat + _ ∧
    (R117CounterCodec.htFrom _ _ j).toNat % 8 = 0
  unfold baseWire
  rw [ha,hb, ht_low s o j, ht_low s (fun _ => 0) j]
  have hs := high_same s o
  unfold baseWire at hs
  rw [hs]
  have hz : (0 : BitVec 3).toNat = 0 := rfl
  omega

private theorem valid_of_decode {w : Long} {p : ParsedSig} (hd : decodeSig w = some p) :
    R117CounterCodec.validHigh (R117SignatureCodec.publicHigh w) := by
  by_contra hn
  rw [(decodeSig_eq_none_iff w).2 hn] at hd
  contradiction

private theorem parsed_of_decode {w : Long} {p : ParsedSig} (hd : decodeSig w = some p) :
    parsedAt w = p := Option.some.inj ((decodeSig_of_valid w (valid_of_decode hd)).symm.trans hd)

theorem base_aligned {s : Short} {p : ParsedSig} (hd : decodeSig (baseWire s) = some p) :
    p.ctrFts.toNat % 8 = 0 ∧ ∀ i, (p.ctrsHt i).toNat % 8 = 0 := by
  rw [← parsed_of_decode hd]
  exact ⟨(ctr_fts s (fun _ => 0)).2, fun i => (ctr_ht s (fun _ => 0) i).2⟩

private theorem parsed_ext {p q : ParsedSig} (hr : p.r = q.r) (hn : p.nodes = q.nodes)
    (hf : p.ctrFts = q.ctrFts) (ht : ∀ i, p.ctrsHt i = q.ctrsHt i) : p = q := by
  cases p; cases q
  cases hr; cases hn; cases hf; cases funext ht
  rfl

private theorem round_eq {n : Nat} {u v : BitVec n} {k : BitVec 3}
    (h : u.toNat = v.toNat + k.toNat) (hv : v.toNat % 8 = 0) :
    v = BitVec.ofNat n (u.toNat/8*8) := by
  have hk := k.isLt
  have hu : u.toNat/8*8 = v.toNat := by omega
  simp [hu]

private theorem round_parsed (s : Short) (o : Offsets) :
    parsedAt (baseWire s) = rounded (parsedAt (amend s o)) := by
  have h := payload_same s o
  apply parsed_ext h.1.symm h.2.symm (round_eq (ctr_fts s o).1 (ctr_fts s o).2)
  intro j
  exact round_eq (ctr_ht s o j).1 (ctr_ht s o j).2

theorem decode_base_pack {w : Long} {p : ParsedSig} (hd : decodeSig w = some p) :
    decodeSig (baseWire (pack w)) = some (rounded p) := by
  have hv := valid_of_decode hd
  have he := amend_pack w (valid_canonical w hv)
  have hh := high_same (pack w) (offsetsOf w)
  rw [he] at hh
  have hp := round_parsed (pack w) (offsetsOf w)
  rw [he, parsed_of_decode hd] at hp
  have hv' : R117CounterCodec.validHigh (R117SignatureCodec.publicHigh (baseWire (pack w))) := hh ▸ hv
  exact (decodeSig_of_valid _ hv').trans (congrArg some hp)


/-- Offset bits used when six raw counters are recovered by their group scans. -/
def recoveredOffsets (f : Nat) (cs : Nat → Nat) : Offsets :=
  fun lane => BitVec.ofNat 3 (if lane=0 then f else cs (lane-1))

theorem finish_of_within_group {s : Short} {p : ParsedSig} {f : Nat} {cs : Nat → Nat}
    (hd : decodeSig (baseWire s) = some p)
    (hf : p.ctrFts.toNat ≤ f ∧ f < p.ctrFts.toNat+8)
    (hc : ∀ i : Fin D_LAYERS,
      (p.ctrsHt i).toNat ≤ cs i.val ∧ cs i.val < (p.ctrsHt i).toNat+8) :
    finish s p f cs = some (amend s (recoveredOffsets f cs)) := by
  let o := recoveredOffsets f cs
  let w := amend s o
  have ep := parsed_of_decode hd
  have af : (parsedAt w).ctrFts.toNat = f := by
    have hh := ctr_fts s o
    rw [ep] at hh
    change (parsedAt w).ctrFts.toNat = p.ctrFts.toNat + (BitVec.ofNat 3 f).toNat ∧ _ at hh
    simp only [BitVec.toNat_ofNat] at hh
    omega
  have ac (i : Fin D_LAYERS) : ((parsedAt w).ctrsHt i).toNat = cs i.val := by
    have hh := ctr_ht s o i
    rw [ep] at hh
    have hoff : o (i.val+1) = BitVec.ofNat 3 (cs i.val) := by simp [o,recoveredOffsets]
    rw [hoff,BitVec.toNat_ofNat] at hh
    have hi := hc i
    change ((parsedAt w).ctrsHt i).toNat = (p.ctrsHt i).toNat + cs i.val % 8 ∧
      (p.ctrsHt i).toNat % 8 = 0 at hh
    omega
  have fb : f < 2^28 := af ▸ (parsedAt w).ctrFts.isLt
  have cb (i : Fin D_LAYERS) : cs i.val < 2^24 := (ac i) ▸ ((parsedAt w).ctrsHt i).isLt
  have vh : R117CounterCodec.validHigh (R117SignatureCodec.publicHigh w) := by
    rw [show R117SignatureCodec.publicHigh w = _ from high_same s o]
    exact valid_of_decode hd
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
  have dec := (decodeSig_of_valid w vh).trans (congrArg some pe)
  exact if_pos ⟨fb,cb,dec⟩

theorem finish_of_in_groups {s : Short} {p : ParsedSig} {f : Nat} {cs : Nat → Nat}
    (hd : decodeSig (baseWire s) = some p)
    (hf : p.ctrFts.toNat ≤ f ∧ f < p.ctrFts.toNat+8)
    (hc : ∀ i : Fin D_LAYERS,
      (p.ctrsHt i).toNat ≤ cs i.val ∧ cs i.val < (p.ctrsHt i).toNat+8) :
    (finish s p f cs).isSome := by rw [finish_of_within_group hd hf hc]; rfl

private theorem round_bounds {n : Nat} (x : BitVec n) :
    (BitVec.ofNat n (x.toNat/8*8)).toNat ≤ x.toNat ∧
      x.toNat < (BitVec.ofNat n (x.toNat/8*8)).toNat+8 := by
  have hx := x.isLt
  have hb : x.toNat/8*8 < 2^n := by omega
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hb]
  omega

theorem finish_pack {w : Long} {p : ParsedSig} {cs : Nat → Nat} (hd : decodeSig w = some p)
    (hcs : ∀ i : Fin D_LAYERS, cs i.val = (p.ctrsHt i).toNat) :
    finish (pack w) (rounded p) p.ctrFts.toNat cs = some w := by
  have hb := decode_base_pack hd
  have hf := round_bounds p.ctrFts
  have hc (i : Fin D_LAYERS) : ((rounded p).ctrsHt i).toNat ≤ cs i.val ∧
      cs i.val < ((rounded p).ctrsHt i).toNat + 8 := by
    rw [hcs i]; exact round_bounds (p.ctrsHt i)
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
