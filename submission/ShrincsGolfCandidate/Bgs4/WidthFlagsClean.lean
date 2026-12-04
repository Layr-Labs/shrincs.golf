import ShrincsGolfCandidate.Bgs4.WidthFlags
import ShrincsGolfCandidate.Bgs4.WidthProjected
import ShrincsGolfCandidate.Bgs4.WidthWire
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.FinRange

namespace ShrincsGolfCandidate.Bgs4.WidthFlagsClean
open ShrincsGolf Scheme Codebook Security.Circuit WidthFlags
set_option maxHeartbeats 850000
set_option maxRecDepth 6000

abbrev CleanSlots := List.Forall₂ (fun b x => b=true → nodeHi x=false)

theorem short_high (v : CircuitVals) (k : Label) (hk : WidthEdges.short k) :
    nodeHi (labelNode (WidthAction.values v) k)=false := by
  cases k with
  | inl s => simp [labelNode,seedNode,nodeHi_mkNode]
  | inr s =>
    change nodeHi (WidthAction.node s (v.nv s))=false
    rw [WidthAction.node_narrow hk,seedNode,nodeHi_mkNode]

private theorem mapped {α : Type} (xs : List α) (f : α → Bool) (g : α → Node)
    (ok : ∀ a, f a=true → nodeHi (g a)=false) : CleanSlots (xs.map f) (xs.map g) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih => exact .cons (ok a) ih

private theorem flattened {α : Type} (xs : List α) (f : α → List Bool) (g : α → List Node)
    (ok : ∀ a,CleanSlots (f a) (g a)) : CleanSlots (xs.flatMap f) (xs.flatMap g) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih => exact List.rel_append (ok a) ih

private theorem auth_map (n : Nat) :
    auth n=(List.finRange n).map (fun j => j.val%2==0) := by
  apply List.ext_getElem
  · simp [auth]
  · intro i hi hj
    simp [auth,List.getElem_finRange]

theorem bgsAuth (v : CircuitVals) (p u) :
    CleanSlots (auth BGS_U) (bgsMerkleAuthPath (WidthAction.values v) p u) := by
  rw [auth_map,bgsMerkleAuthPath]
  apply mapped
  intro h flag
  apply short_high v (.inr _)
  exact (WidthEdges.bgs_auth_narrow _ _ _ h.isLt _).2 (by simpa using flag)

theorem htAuth (v : CircuitVals) (l tr leaf) :
    CleanSlots (auth (htHeight l.val)) (htAuthPath (WidthAction.values v) l tr leaf (htHeight l.val) le_rfl) := by
  rw [auth_map,htAuthPath]
  apply mapped
  intro h flag
  apply short_high v (.inr _)
  exact (WidthEdges.ht_auth_narrow _ _ _ _ h.isLt _).2 (by simpa using flag)

theorem chain_short (l tr leaf ci) (d : Nat) (h : WidthBook.narrowCut (htW l.val) d=1) :
    WidthEdges.short (htChainLabel l tr leaf ci (htW l.val-1-d) (Nat.sub_le ..)) := by
  unfold WidthBook.narrowCut at h
  split at h
  next ok =>
    have aux (k : Nat) (hk : k ≤ htW l.val-1) (even : k%2=0) (mid : k ≠ 0 → k < htW l.val-1) :
        WidthEdges.short (htChainLabel l tr leaf ci k hk) := by
      cases k with
      | zero => trivial
      | succ k => exact ⟨even,mid (Nat.succ_ne_zero _)⟩
    exact aux _ _ ok.1 (by omega)
  next => contradiction

theorem htChain (v : CircuitVals) (l tr leaf cw) :
    CleanSlots (chains l.val cw) (htSavedChains (WidthAction.values v) l tr leaf cw) := by
  rw [chains,List.ofFn_eq_map,htSavedChains]
  apply mapped
  intro i f
  apply short_high v
  apply chain_short
  have hi := lt_of_lt_of_le i.isLt (htL_le_23 l.val)
  simpa only [decide_eq_true_eq,wotsNat,dif_pos hi] using f

private theorem owner_parts (w : BgsDigits) :
    owner w = (List.finRange BGS_L).map (fun j => decide (WidthEdges.savedShort j.val
      (w ⟨j.val,by have := j.isLt; unfold BGS_L at *;omega⟩).val)) ++
      [decide (WidthEdges.savedShort 6 (w 6).val)] := by
  rw [owner,List.ofFn_eq_map]
  change (List.finRange (6+1)).map _ = (List.finRange 6).map _ ++ _
  rw [List.finRange_succ_last,List.map_append,List.map_map,List.map_singleton]
  rfl

theorem owner_nodes (v : CircuitVals) (p s o leaf cw) :
    CleanSlots (owner cw) (bgsSavedNodes (WidthAction.values v) p s o leaf cw) := by
  rw [owner_parts,bgsSavedNodes,bgsSavedEdges]
  apply List.rel_append
  · apply mapped
    intro j f
    apply short_high v
    apply (WidthEdges.edge_cut ..).2
    have hne : j.val≠BGS_L := Nat.ne_of_lt j.isLt
    simpa only [decide_eq_true_eq,WidthEdges.savedShort,if_neg hne] using f
  · apply List.Forall₂.cons _ List.Forall₂.nil
    intro f
    apply short_high v
    apply (WidthEdges.leaf_cut ..).2
    change decide ((bgsCap 6-(cw 6).val)%2=0)=true at f
    exact of_decide_eq_true f

theorem all_slots (v : CircuitVals) (gd : GoodDigest) (cws : Fin D_LAYERS → WotsDigits) :
    CleanSlots (mask gd cws) (canonicalSigNodesList (WidthAction.values v) gd cws) := by
  apply List.rel_append
  · apply List.rel_append
    · apply flattened
      intro i
      apply owner_nodes
    · apply bgsAuth
  · apply flattened
    intro l
    exact List.rel_append (htChain _ _ _ _ _) (htAuth _ _ _ _)

private theorem clean_if (bs : List Bool) (n : Nat) (fit : n<2^bs.length)
    (bits : ∀ i (hi : i<bs.length), bs[i]=true → n.testBit i=false) :
    WidthBits.clean bs n := by
  induction bs generalizing n with
  | nil =>
    change n=0
    change n<1 at fit
    omega
  | cons b bs ih =>
    have fit' : n/2 < 2^bs.length := by
      simp only [List.length_cons,pow_succ] at fit
      omega
    have next : WidthBits.clean bs (n/2) := ih _ fit' (by
      intro i hi bit
      rw [Nat.testBit_div_two]
      exact bits (i+1) (by simp;omega) bit)
    cases b with
    | false => exact next
    | true =>
      exact ⟨Nat.mod_two_eq_zero_iff_testBit_zero.mpr (bits 0 (by simp) rfl),next⟩

theorem encoded_high (p : ParsedSig) (i : Nat) (hi : i<184) :
    (WidthWire.long (encodeSig p)).2.1.toNat.testBit i = nodeHi (p.nodes ⟨i,hi⟩) := by
  change (((encodeSig p).extractLsb' 23680 304).extractLsb' 0 184).getLsbD i=_
  rw [BitVec.getLsbD_extractLsb',BitVec.getLsbD_extractLsb']
  simp only [hi,show i<304 by omega,Nat.zero_add,decide_true,Bool.true_and]
  rw [getLsbD_encodeSig _ _ (by change 23680+i<23984;omega)]
  simp only [sigBit,if_neg (show ¬23680+i<128 by omega),if_neg (show ¬23680+i<23680 by omega),
    if_pos (show 23680+i<23864 by omega),Nat.add_sub_cancel_left]
  simp [hi,TOTAL_NODES]

theorem clean (v : CircuitVals) (gd : GoodDigest) (cws : Fin D_LAYERS → WotsDigits)
    (r : BitVec 128) (f : BitVec 26) (htc : Fin D_LAYERS → BitVec 24) :
    WidthBits.clean (mask gd cws)
      (WidthWire.long (encodeSig ⟨r,canonicalSigNodes (WidthAction.values v) gd cws,f,htc⟩)).2.1.toNat := by
  have slots := all_slots v gd cws
  have mlen := mask_len gd cws
  apply clean_if
  · rw [mlen];exact BitVec.isLt _
  · intro i hi flag
    have hj := slots.length_eq ▸ hi
    have := slots.get hi hj
    rw [encoded_high _ i (mlen ▸ hi)]
    change nodeHi ((canonicalSigNodesList (WidthAction.values v) gd cws).getD i 0)=false
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some]
    exact this flag

end ShrincsGolfCandidate.Bgs4.WidthFlagsClean
#print axioms ShrincsGolfCandidate.Bgs4.WidthFlagsClean.all_slots
#print axioms ShrincsGolfCandidate.Bgs4.WidthFlagsClean.clean
