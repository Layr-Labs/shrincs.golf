import ShrincsGolfCandidate.BigRung.Sec.LabelsHonestLayers

namespace ShrincsGolfCandidate.BigRung.Sec.Labels

open ShrincsGolf
open ShrincsGolfCandidate.BigRung.Spec
open Extract.SpecBridge
open BlindDisclosure (Disc osignedOf fsignedOf)

structure Tracks (H : Hash) (sk : SecretKey) (d : Disc) (sel : Extract.Selection (shapeOf frozen) child) : Prop where
  index : d.idx.toNat = sel.idx
  tree : ∀ t, (d.opened t).toNat = (shapeOf frozen).gc t (sel.child t) ∧ d.word t = (sel.word t).1
  key : ∀ i, (d.key i).toNat = (shapeOf frozen).key sel.idx i.val
  digits : ∀ i, ∃ y, (FS H sk).hdigits i.val ((d.key i).toNat) = some y ∧
    ∀ c c', c.val = Fin.val c' → (d.digits i c).val = y c'

theorem tracks_return (H : Hash) (sk : SecretKey) (m : Message) (b : Bytes frozen.S)
    (hs : Spec.eval H (Spec.sign frozen sk m) = some b) :
    ∃ p d sel, Spec.decodeSig frozen b = some p ∧ discPure H sk m = some d ∧
      (FS H sk).selOf (m, frozenView H m p) = some sel ∧ Tracks H sk d sel := by
  obtain ⟨p, f, hp, hR, hsearch⟩ := sign_digest_frozen H sk m b hs
  have hf := (search_some H _ _ _ _ _ _ hsearch).1
  have hi := parsed_idx_lt hf
  have hs₀ := hsearch
  rw [hR] at hs₀
  rw [sign_after_digest H sk m p.dctr f hs₀] at hs
  obtain ⟨ls, hls, _⟩ := Option.map_eq_some_iff.mp hs
  rw [digest_search_transcript] at hs₀
  obtain ⟨a, ha, hpairs⟩ := Option.bind_eq_some_iff.mp hs₀
  obtain ⟨f', hparse, heq⟩ := Option.map_eq_some_iff.mp hpairs
  have hfeq := congrArg Prod.snd heq
  change f' = f at hfeq
  subst f'
  let d := discOf f (codeFor f) ls
  let sel : Extract.Selection (shapeOf frozen) child := ⟨f.idx, fun t => f.cs.getD t.val 0, codeFor f⟩
  refine ⟨p, d, sel, hp, ?_, ?_, ?_⟩
  · simp only [discPure, ha, hparse, codesOf_parse a f hparse, forest_root_read H sk hi,
      ← msgAt_zero H sk f.idx, layersPure_rows H sk hi 0 frozen.d (by omega), hls]
    rfl
  · change (frozen.parseDigest (H (Spec.digestInput p.R m p.dctr))).map _ = some sel
    rw [hf]; rfl
  · constructor
    · exact toNat_addr hi
    · intro t
      constructor
      · change (BitVec.ofNat 12 (openedOf f t.val)).toNat = openedOf f t.val
        exact toNat_addr (opened_lt hf t)
      · simp only [d, sel, discOf]
    · intro i
      rw [key_shapeOf]
      exact toNat_addr (key_lt hi i.val)
    · intro i
      obtain ⟨_, hy, hd⟩ := disc_digits_good H sk f ls hls i
      refine ⟨fun c => (ls.getD i.val (0, [])).2.getD c.val 0, ?_, ?_⟩
      · change (FS H sk).hdigits i.val (BitVec.ofNat 40 (keyOf f.idx i.val)).toNat = _
        rwa [toNat_addr (key_lt hi i.val)]
      · intro c c' hc
        simpa only [← hc] using hd c

theorem discClosure : DiscClosure := by
  intro H sk hist hh
  let ds := hist.filterMap fun e => discPure H sk e.1
  have track (e : Message × Bytes frozen.S) (he : e ∈ hist) := tracks_return H sk e.1 e.2 (hh e he)
  constructor
  · intro i q x
    constructor
    · rintro ⟨d, hd, hk, rfl⟩
      obtain ⟨e, he, hed⟩ := List.mem_filterMap.mp hd
      obtain ⟨p, d', sel, hp, hd', hsel, tr⟩ := track e he
      have heq : d' = d := Option.some.inj (hd'.symm.trans hed)
      subst d'
      obtain ⟨y, hy, hx⟩ := tr.digits i
      rw [hk] at hy
      refine ⟨y, ⟨⟨(e.1, frozenView H e.1 p), ⟨e, he, p, hp, rfl⟩, sel, hsel, ?_⟩, hy⟩, hx⟩
      exact (tr.key i).symm.trans (congrArg BitVec.toNat hk)
    · rintro ⟨y, ⟨⟨_, ⟨e, he, p, hp, rfl⟩, sel, hsel, hk⟩, hy⟩, hx⟩
      obtain ⟨p', d, sel', hp', hd, hsel', tr⟩ := track e he
      have eqp := Option.some.inj (hp'.symm.trans hp)
      subst p'
      have eqs := Option.some.inj (hsel'.symm.trans hsel)
      subst sel'
      have hk' : d.key i = q := BitVec.toNat_inj.mp ((tr.key i).trans hk)
      obtain ⟨y', hy', hdig⟩ := tr.digits i
      rw [hk'] at hy'
      have eqy := Option.some.inj (hy'.symm.trans hy)
      subst y'
      refine ⟨d, List.mem_filterMap.mpr ⟨e, he, hd⟩, hk', funext fun c => ?_⟩
      exact (hx c (LabelsProofs.extChain i c) rfl).trans (hdig c (LabelsProofs.extChain i c) rfl).symm
  · intro idx gc u
    constructor
    · rintro ⟨d, hd, t, hi, hg, hw⟩
      obtain ⟨e, he, hed⟩ := List.mem_filterMap.mp hd
      obtain ⟨p, d', sel, hp, hd', hsel, tr⟩ := track e he
      have heq : d' = d := Option.some.inj (hd'.symm.trans hed)
      subst d'
      exact ⟨(e.1, frozenView H e.1 p), ⟨e, he, p, hp, rfl⟩, sel, hsel,
        tr.index.symm.trans (congrArg BitVec.toNat hi), t, (tr.tree t).1.symm.trans (congrArg BitVec.toNat hg),
        Subtype.ext ((tr.tree t).2.symm.trans hw)⟩
    · rintro ⟨_, ⟨e, he, p, hp, rfl⟩, sel, hsel, hi, t, hg, hw⟩
      obtain ⟨p', d, sel', hp', hd, hsel', tr⟩ := track e he
      have eqp := Option.some.inj (hp'.symm.trans hp)
      subst p'
      have eqs := Option.some.inj (hsel'.symm.trans hsel)
      subst sel'
      exact ⟨d, List.mem_filterMap.mpr ⟨e, he, hd⟩, t, BitVec.toNat_inj.mp (tr.index.trans hi),
        BitVec.toNat_inj.mp ((tr.tree t).1.trans hg), (tr.tree t).2.trans (congrArg Subtype.val hw)⟩

end ShrincsGolfCandidate.BigRung.Sec.Labels

#print axioms ShrincsGolfCandidate.BigRung.Sec.Labels.tracks_return
#print axioms ShrincsGolfCandidate.BigRung.Sec.Labels.discClosure
