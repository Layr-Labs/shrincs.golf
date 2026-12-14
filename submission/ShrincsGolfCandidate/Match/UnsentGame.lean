import ShrincsGolfCandidate.Match.RedPkGCalls
import ShrincsGolfCandidate.Match.RedPlantTree2

/-! The detached oracle serves physical memo entries. Only the message
offer uses the carry permutation, including on repeated reads. -/
namespace ShrincsGolfCandidate.S2769.Red.PkG
open ShrincsGolf OracleComp
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Red (decodeBy_spec)

theorem tag_node (c : NodeCall) : queryTag c.q = TAG_CIRCUIT :=
  Unsent4.tag (PkACD.node_inside c)

theorem tag_guard (a : GuardRead) : queryTag a.q = TAG_CIRCUIT := by
  rw [a.physical,PkACD.queryTag_siteQuery]

theorem tag_wots (w : WotsLeaf) (c : Nat) (a b : Node) : queryTag (wotsQuery w c a b) = TAG_H_WOTS :=
  queryTag_wireHWots _ _ _ _ _ _

theorem msg_frame {f : WotsLeaf} {c : Nat} {lt rt : Node} {q : Query}
    (h4 : wotsFrame q = some (f, c, lt, rt)) {v : CircuitVals} {g : TimeN → BitVec 256}
    (hm : q ∈ callsOf v g f.sub) : q = msgQ f lt rt := by
  have e : wotsQuery f c lt rt = q := (decodeBy_spec h4).2
  rcases callsOf_ok hm with hi | ⟨w,a,b,_,rfl⟩
  · have ht := Unsent4.tag hi
    rw [← e,tag_wots] at ht
    exact absurd ht (by decide)
  · have h5 := (wotsFrame_wotsQuery w (c := 0) (by decide) a b).symm.trans h4
    cases h5; rfl

theorem read_exists {w : Plant} {t : STree} {q : Query} {v : Prop} {x : BitVec 256}
    (h : openRead w t q v = some x) :
    ∃ i, (callsOf w.vals (w.sr t) t)[i]? = some q ∧ stream (w.sr t) i = x := by
  simp only [openRead,Plant.readAt] at h
  split_ifs at h with hv hm
  exact ⟨_,List.getElem?_idxOf hm,Option.some.inj h⟩

theorem masked {w : Plant} {t : STree} {q : Query} {v : Prop}
    (hm : q ∈ callsOf w.vals (w.sr t) t) (h : openRead w t q v = none) : ¬ v := by
  intro hv
  rw [openRead,if_pos hv,Plant.readAt,if_pos hm] at h
  cases h

variable {w : Plant} {pa : PrfTab} (hpa : pa ∈ support (prfGiven w)) (pm : MsgTab)
  (raw : CtrTab) (base : Hash) {sd : List GoodDigest} {sw : Words} {q : Query}
local notation "tab" => w.tab pa pm raw
local notation "oracle" => planted w.key tab base

include hpa

theorem read_circuit {t : STree} {v : Prop} {x : BitVec 256}
    (ht : queryTag q = TAG_CIRCUIT) (h : openRead w t q v = some x) : oracle q = x := by
  obtain ⟨i,hi,rfl⟩ := read_exists h
  have hj : (callsOf (tab).vals ((tab).sr t) t)[i]? = some q := by
    rw [Plant.tab_vals hpa]; exact hi
  have e := PlantU.planted_srch w.key tab base hj
  cases hu : t.up with
  | none => exact e.1 hu
  | some f => rw [e.2 f hu,Unsent4.enc_eq ht]; rfl

theorem read_offer {f : WotsLeaf} {c : Nat} {lt rt : Node} {x : BitVec 256} {v : Prop}
    (hf : wotsFrame q = some (f,c,lt,rt))
    (h : (openRead w f.sub q v).map (shiftAns f.l (parentCarry w.vals w.sr f)) = some x) :
    oracle q = x := by
  obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨i,hi,rfl⟩ := read_exists hy
  have eq := msg_frame hf (List.mem_of_getElem? hi)
  have hj : (callsOf (tab).vals ((tab).sr f.sub) f.sub)[i]? = some q := by
    rw [Plant.tab_vals hpa]; exact hi
  rw [(PlantU.planted_srch w.key tab base hj).2 f (sub_up f),encOffer,
    if_pos (show ∃ a b, q = msgQ f a b from ⟨_,_,eq⟩),Plant.tab_vals hpa]
  rfl

/-- Every open detached answer equals the planted answer. -/
theorem open_ans {a : BitVec 256} (h : openAns w raw sd sw q = some a) : oracle q = a := by
  have hv := Plant.tab_vals hpa pm raw
  unfold openAns at h
  rcases h1 : frame q with _ | ⟨s,xs⟩
  swap
  · rw [h1] at h
    dsimp only at h
    split_ifs at h with hc
    obtain ⟨⟨_,hvir,hse⟩,eq⟩ := decodeBy_spec h1
    have e := PlantU.site w.key tab base s hvir hse
    rw [hv] at e
    rw [← eq]; dsimp only; rw [hc.1]
    exact e.trans (Option.some.inj h)
  rw [h1] at h; dsimp only at h
  rcases h2 : nodeFrame q with _ | c
  swap
  · rw [h2] at h
    have ht : queryTag q = TAG_CIRCUIT := by rw [← (decodeBy_spec h2).2]; exact tag_node c
    exact read_circuit hpa pm raw base ht h
  rw [h2] at h; dsimp only at h
  rcases h3 : rootFrame q with _ | p
  swap
  · rw [h3] at h; dsimp only at h
    split_ifs at h with hc
    refine (PlantU.planted_key w.key tab base (k := .root) ?_).trans (Option.some.inj h)
    rw [keyLoc,hv,← (decodeBy_spec h3).2,hc]; rfl
  rw [h3] at h; dsimp only at h
  rcases h4 : wotsFrame q with _ | ⟨f,c,lt,rt⟩
  swap
  · rw [h4] at h
    exact read_offer hpa pm raw base h4 h
  rw [h4] at h; dsimp only at h
  rcases h5 : rootRepFrame q with _ | ⟨j,x⟩
  swap
  · rw [h5] at h; dsimp only at h
    split_ifs at h with hc
    refine (PlantU.planted_key w.key tab base (k := .rootRep j) ?_).trans (Option.some.inj h)
    rw [← (decodeBy_spec h5).2]; dsimp only; rw [hc]; rfl
  rw [h5] at h; dsimp only at h
  cases h6 : guardFrame q with
  | none => rw [h6] at h; cases h
  | some g =>
    rw [h6] at h
    have ht : queryTag q = TAG_CIRCUIT := by rw [← (decodeBy_spec h6).2]; exact tag_guard g
    exact read_circuit hpa pm raw base ht h

end ShrincsGolfCandidate.S2769.Red.PkG
