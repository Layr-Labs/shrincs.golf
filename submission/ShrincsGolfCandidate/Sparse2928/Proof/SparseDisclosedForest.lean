import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerHonestWire
import ShrincsGolfCandidate.Sparse2928.Proof.SparseForestReplay

namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity
open ShrincsGolf OracleComp V3.Requests V3.SecCodec PublicSign
open Honest (initialSlot)
set_option maxHeartbeats 350000
set_option maxRecDepth 7500
variable {I : Type}

def readWide (record : V3.BlindCore.Record Site) (s : Site) : Node129 := decodeNode129 ((record s).getD 0)
def readNarrow (record : V3.BlindCore.Record Site) (s : Site) : Node129 :=
  Frames.asWide (decodeNode (((record s).getD 0).extractLsb' 0 128))

def sideSite (t : SampleTape.Fields) (j : Fin 6) := outerAt t.1 (outerMate (outerIndex (initialSlot t) j.val)) j
def rootSite (t : SampleTape.Fields) := Site.outer (BitVec.ofNat 64 t.1.val) 0 5

def readSlot (record : V3.BlindCore.Record Site) (t : SampleTape.Fields) (i : Fin 60) : Node129 :=
  if first:i.val<4 then readWide record (startPoint .terminal (SampleTape.terminalRow t) ⟨i.val,first⟩)
  else if inside:i.val<54 then
    let s : Fin 10:=⟨9-(i.val-4)/5,by omega⟩
    let j : Fin 5:=⟨(i.val-4)%5,Nat.mod_lt _ (by decide)⟩
    readWide record (startPoint (.middle s) (SampleTape.middleRow t s) j)
  else readNarrow record (sideSite t ⟨i.val-54,by omega⟩)

/-- Uses exactly the selected public digest and the visible low-bit record. -/
def recordForest (record : V3.BlindCore.Record Site) (t : SampleTape.Fields) : Node129×List Node129 :=
  (readNarrow record (rootSite t),List.ofFn (readSlot record t))

theorem selected_start (past : I→SampleTape.Fields) (t : SampleTape.Fields) (issued : ∃i,past i=t)
    (r : RowRef) (j : Coordinate r.shape) : Visible past (startPoint r (r.opened t) j) := by
  obtain ⟨i,eq⟩:=issued
  apply (visible_opening ..).mpr
  refine ⟨i,?_⟩;rw [eq]
  exact ⟨j,Or.inl ⟨rfl,le_rfl⟩⟩

private theorem mate_half (a : Nat) : (a^^^1)/2=a/2 := by
  by_cases even:a%2=0
  · rw [Nat.xor_one_of_even (Nat.even_iff.mpr even)];omega
  · rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr (by omega))];omega

theorem selected_side (past : I→SampleTape.Fields) (t : SampleTape.Fields) (issued : ∃i,past i=t) (j : Fin 6) :
    Visible past (sideSite t j) := by
  let idx:=outerIndex (initialSlot t) j.val
  have bound (nonzero:j.val≠0) : (outerMate idx).val<32 := PublicSign.xor_bound (n:=4) (index_bound (initialSlot t) j.val nonzero)
  apply (outer_known past t.1 (outerMate idx) j bound).mpr
  obtain ⟨i,listed⟩:=issued
  refine Or.inr ⟨i,listed ▸ rfl,?_⟩
  rw [listed]
  change (((initialSlot t).val/2^j.val)^^^1)/2=(initialSlot t).val/2^(j.val+1)
  rw [mate_half,Nat.div_div_eq_div_mul,pow_succ]

theorem selected_root (past : I→SampleTape.Fields) (t : SampleTape.Fields) : Visible past (rootSite t) :=
  ⟨t.1,rfl,Or.inl ⟨rfl,rfl⟩⟩

private theorem read_wide_eq (w : Honest.Words) (r : V3.BlindCore.Record Site) (s : Site)
    (present : r s=some (low w s)) : readWide r s=loNode129 (w s) := by
  simp only [readWide,present,Option.getD_some]
  exact (UpperSecurity.full_matched _ _ (UpperSecurity.wide_answer (w s))).symm

private theorem read_narrow_eq (w : Honest.Words) (r : V3.BlindCore.Record Site) (s : Site)
    (present : r s=some (low w s)) : readNarrow r s=Frames.asWide (loNode (w s)) := by
  simp only [readNarrow,present,Option.getD_some]
  exact congrArg Frames.asWide (UpperSecurity.narrow_matched _ _ (UpperSecurity.low_answer (w s))).symm

theorem issued_slot (w : Honest.Words) (base : Hash) (sk : SecretKey) (past : I→SampleTape.Fields)
    (t : SampleTape.Fields) (issued : ∃i,past i=t) (r : V3.BlindCore.Record Site)
    (known : ∀s,Visible past s → r s=some (low w s)) (i : Fin 60) :
    readSlot r t i=(run (plantRef (Frames.seed sk) w base) (forestSign sk t)).2.getD i.val zero := by
  unfold readSlot
  split
  next first=>
    let j : Fin 4:=⟨i.val,first⟩
    exact (read_wide_eq w r _ (known _ (selected_start past t issued .terminal j))).trans (Honest.terminal_slot w base sk t j).symm
  next first=>
    split
    next inside=>
      let s : Fin 10:=⟨9-(i.val-4)/5,by omega⟩
      let j : Fin 5:=⟨(i.val-4)%5,Nat.mod_lt _ (by decide)⟩
      have loc : 4+5*(9-s.val)+j.val=i.val := by dsimp [s,j];omega
      have eq:=Honest.middle_slot w base sk t s j
      rw [loc] at eq
      exact (read_wide_eq w r _ (known _ (selected_start past t issued (.middle s) j))).trans eq.symm
    next inside=>
      let j : Fin 6:=⟨i.val-54,by omega⟩
      have eq:=Honest.outer_slot_at w base sk t j
      rw [show 54+j.val=i.val by dsimp [j];omega] at eq
      exact (read_narrow_eq w r _ (known _ (selected_side past t issued j))).trans eq.symm

theorem issued_role (w : Honest.Words) (base : Hash) (sk : SecretKey) (past : I→SampleTape.Fields)
    (t : SampleTape.Fields) (issued : ∃i,past i=t) (r : V3.BlindCore.Record Site)
    (known : ∀s,Visible past s → r s=some (low w s)) :
    recordForest r t=run (plantRef (Frames.seed sk) w base) (forestSign sk t) := by
  let h:=plantRef (Frames.seed sk) w base
  let result:=run h (forestSign sk t)
  have size:result.2.length=60:=(forest_replays h sk t).1
  apply Prod.ext
  · exact (read_narrow_eq w r _ (known _ (selected_root past t))).trans (congrArg Prod.fst (Honest.forest_eq w base sk t)).symm
  · change List.ofFn (readSlot r t)=result.2
    apply List.ext_getElem
    · rw [List.length_ofFn,size]
    · intro i hi hj
      let k : Fin 60:=⟨i,by simpa only [List.length_ofFn] using hi⟩
      simp only [List.getElem_ofFn]
      exact (issued_slot w base sk past t issued r known k).trans (List.getD_eq_getElem _ _ hj)

end ShrincsGolfCandidate.Sparse2928.LowerSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.issued_role
