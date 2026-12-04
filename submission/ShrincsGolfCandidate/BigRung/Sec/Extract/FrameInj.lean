import ShrincsGolfCandidate.BigRung.Sec.Extract.SpecFrames
import ShrincsGolfCandidate.BigRung.Spec.Parse

namespace ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge

open ShrincsGolf

/-- The oracle class of a verification call, determined by its constructor. -/
def frameClass : FCall → Spec.CallClass
  | .mdig .. => .mdig
  | .fstep .. => .fstep
  | .fgrp .. => .fgrp
  | .fgstep .. => .fgstep
  | .fpk .. => .fpk
  | .fnode .. => .fnode
  | .froot .. => .froot
  | .odig .. => .odig
  | .ostep .. => .ostep
  | .opk .. => .opk
  | .onode .. => .onode

private def finField {bound : ℕ} (value : ℕ) : Option (Fin bound) :=
  if h : value < bound then some ⟨value, h⟩ else none

private theorem finField_val {bound : ℕ} (idx : Fin bound) : finField idx.val = some idx := by
  simp only [finField, dif_pos idx.isLt]

private theorem fieldValue {width value : ℕ} (h : value < 2 ^ width) :
    (BitVec.ofNat width value).toNat = value :=
  (BitVec.toNat_ofNat value width).trans (Nat.mod_eq_of_lt h)

private def readFrame (query : Query) : Option FCall := do
  match ← Spec.classOf query with
  | .mdig =>
    let (ctr, rand, msg) ← Spec.parseMdig query
    return .mdig ctr.toNat rand msg
  | .fstep =>
    let (idx, child, group, chain, pos, value) ← Spec.parseFstep query
    return .fstep idx.toNat child.toNat (← finField group.toNat) (← finField chain.toNat) pos.toNat value
  | .fgrp =>
    let (idx, child, group, ends) ← Spec.parseFgrp query
    return .fgrp idx.toNat child.toNat (← finField group.toNat) ends
  | .fgstep =>
    let (idx, child, group, pos, value) ← Spec.parseFgstep query
    return .fgstep idx.toNat child.toNat (← finField group.toNat) pos.toNat value
  | .fpk =>
    let (idx, child, ends) ← Spec.parseFpk query
    return .fpk idx.toNat child.toNat ends
  | .fnode =>
    let (idx, height, node, left, right) ← Spec.parseFnode query
    return .fnode idx.toNat height.toNat node.toNat left right
  | .froot =>
    let (idx, roots) ← Spec.parseFroot query
    return .froot idx.toNat roots
  | .odig =>
    let (layer, key, ctr, msg) ← Spec.parseOdig query
    return .odig layer.val key.toNat ctr.toNat msg
  | .ostep =>
    let (layer, key, chain, pos, value) ← Spec.parseOstep query
    return .ostep layer.val key.toNat (← finField chain.toNat) pos.toNat value
  | .opk =>
    let ⟨layer, key, ends⟩ ← Spec.parseOpk query
    return .opk layer.val key.toNat (fun chain => ends (Fin.cast (can_layer_l layer) chain))
  | .onode =>
    let (layer, height, node, left, right) ← Spec.parseOnode query
    return .onode layer.val height.toNat node.toNat left right
  | .oseed | .fseed | .rand => none

private theorem frame_roundtrip {call : FCall} (hc : FRange call) :
    Spec.classOf (frame Spec.frozen call) = some (frameClass call) ∧
      readFrame (frame Spec.frozen call) = some call := by
  cases call
  case' mdig ctr rand msg =>
    obtain ⟨encoded, hctr⟩ := frame_mdig hc
    change ctr < 2 ^ 25 at hctr
    rw [encoded]
  case' fstep idx child group chain pos value =>
    obtain ⟨encoded, hidx, hchild, hpos⟩ := frame_fstep hc
    have hgroup : group.val < 7 := group.isLt
    have hchain : chain.val < 3 := chain.isLt
    change pos + 1 < 32 at hpos
    rw [encoded]
  case' fgrp idx child group ends =>
    change Fin Spec.child.s → BitVec 129 at ends
    obtain ⟨encoded, hidx, hchild⟩ := frame_fgrp hc
    have hgroup : group.val < 7 := group.isLt
    rw [encoded]
  case' fgstep idx child group pos value =>
    obtain ⟨encoded, hidx, hchild, hpos⟩ := frame_fgstep hc
    have hgroup : group.val < 7 := group.isLt
    change pos + 1 < 16 at hpos
    rw [encoded]
  case' fpk idx child ends =>
    change Fin Spec.child.k → BitVec 129 at ends
    obtain ⟨encoded, hidx, hchild⟩ := frame_fpk hc
    rw [encoded]
  case' fnode idx height node left right =>
    obtain ⟨encoded, hidx, _, hheight, hnode⟩ := frame_fnode hc
    change height ≤ 7 at hheight
    change node < 4 * 2 ^ (7 - height) at hnode
    have hpow : 2 ^ (7 - height) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    rw [encoded]
  case' froot idx roots =>
    change Fin Spec.FOREST_TREES → BitVec 128 at roots
    obtain ⟨encoded, hidx⟩ := frame_froot hc
    rw [encoded]
  case' odig layer key ctr msg =>
    obtain ⟨hi, encoded, hkey, hctr⟩ := frame_odig hc
    rw [← Spec.layer_cutoff_eq] at hctr
    change ctr < 2 ^ 23 at hctr
    rw [encoded]
  case' ostep layer key chain pos value =>
    obtain ⟨hi, encoded, hkey, hchain, hpos⟩ := frame_ostep hc
    obtain ⟨hchains, hradix, _⟩ := frozen_layer_bounds ⟨layer, hi⟩
    rw [encoded]
  case' opk layer key ends =>
    obtain ⟨hi, encoded, hkey⟩ := frame_opk hc
    rw [encoded]
  case' onode layer height node left right =>
    obtain ⟨hi, encoded, _, hheight, hnode⟩ := frame_onode hc
    have hbyte := (frozen_layer_bounds ⟨layer, hi⟩).2.2
    rw [encoded]
  all_goals
    constructor <;> simp (disch := omega) only [frameClass, readFrame,
      Spec.classOf_mdig, Spec.classOf_fstep, Spec.classOf_fgrp, Spec.classOf_fgstep, Spec.classOf_fpk,
      Spec.classOf_fnode, Spec.classOf_froot, Spec.classOf_odig, Spec.classOf_ostep, Spec.classOf_opk,
      Spec.classOf_onode, Spec.parseMdig_encode, Spec.parseFstep_encode, Spec.parseFgrp_encode,
      Spec.parseFgstep_encode, Spec.parseFpk_encode, Spec.parseFnode_encode, Spec.parseFroot_encode,
      Spec.parseOdig_encode, Spec.parseOstep_encode, Spec.parseOpk_encode, Spec.parseOnode_encode,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, fieldValue, finField_val]
  case opk.right => rfl

/-- The class read from the bytes is the constructor class of every in-range frozen call. -/
theorem classOf_frame {c : FCall} (hc : FRange c) :
    Spec.classOf (frame Spec.frozen c) = some (frameClass c) :=
  (frame_roundtrip hc).1

/-- Two in-range frozen calls that give the same oracle input are equal, including their payloads. -/
theorem frame_injective_on_range (c c' : FCall) (hc : FRange c) (hc' : FRange c')
    (h : frame Spec.frozen c = frame Spec.frozen c') : c = c' := by
  simpa only [(frame_roundtrip hc).2, (frame_roundtrip hc').2, Option.some.injEq] using congrArg readFrame h

/-- An event holds on the bytes of an in-range frozen call exactly when it holds on that call. -/
theorem qEvent_frame_iff (ev : FCall → Prop) {c : FCall} (hc : FRange c) :
    QEvent ev (frame Spec.frozen c) ↔ ev c := by
  constructor
  · rintro ⟨c', hc', hframe, hevent⟩
    exact frame_injective_on_range c' c hc' hc hframe ▸ hevent
  · exact fun hevent => ⟨c, hc, rfl, hevent⟩

end ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge

#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge.classOf_frame
#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge.frame_injective_on_range
#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge.qEvent_frame_iff
