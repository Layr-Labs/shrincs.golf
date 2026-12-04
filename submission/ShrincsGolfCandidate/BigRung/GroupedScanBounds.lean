import ShrincsGolfCandidate.BigRung.GroupedScanFacts
import ShrincsGolfCandidate.BigRung.Spec.Counts

namespace ShrincsGolfCandidate.BigRung.GroupedSpec
open ShrincsGolf OracleComp OracleSpec
open Spec

theorem blocks_layerRoot (h : Hash) (L : LayerP) (i q : Nat) (x : List Nat)
    (part : List (BitVec 129) × List (BitVec 128)) (sum : x.sum = L.V) :
    blocks h (layerRoot L i q x part) ≤ L.V + packB L.l + L.h := by
  unfold layerRoot
  rw [blocks_bind,blocks_mapM,blocks_ask_bind,packQuery_blocks,blocks_climb]
  simp only [eval_mapM,List.length_map,List.length_range,blocks_walk]
  have hs:=sum_getD_le x L.l
  omega

theorem blocks_forestRoot (h : Hash) (f : Gen.DigestFields) (p : SigParts) :
    blocks h (forestRoot f p) ≤ frozen.kt * vtreeB frozen + rootsB frozen.kt := by
  unfold forestRoot
  rw [blocks_bind,blocks_mapM,blocks_ask_pure,rootsQuery_blocks]
  simp only [eval_mapM,List.length_map,List.length_range]
  apply Nat.add_le_add_right
  have ht : ((List.range frozen.kt).map fun t => blocks h (verifyTree frozen f.idx t (f.cs.getD t 0)
      (frozen.unrankCodeword (f.ranks.getD t 0)) (p.fparts.getD t ([],[])))).sum ≤
      ((List.range frozen.kt).map fun _ => vtreeB frozen).sum :=
    List.sum_le_sum fun t _ => blocks_verifyTree h frozen _ _ _ _ _
  simpa only [List.map_const',List.sum_replicate,smul_eq_mul,List.length_range] using ht

def scanLayerCost (i n : Nat) : Nat := ((List.range n).map fun k => 105+vlayerB (frozen.layer (i+k))).sum

private theorem scanLayerCost_succ (i n : Nat) :
    scanLayerCost i (n+1) = 105+vlayerB (frozen.layer i)+scanLayerCost (i+1) n := by
  simp only [scanLayerCost,List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map,
    Function.comp_def,Nat.add_zero,Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_comm 1]

theorem blocks_scanLayers (h : Hash) (idx : Nat) (p : SigParts) :
    ∀ n i node, blocks h (scanLayers idx p i node n) ≤ scanLayerCost i n := by
  intro n
  induction n with
  | zero => intro i node; rfl
  | succ n ih =>
    intro i node
    let L:=frozen.layer i
    let q:=idx / 2^frozen.off i
    let trial:=search (layerInput i q node) (decodeDigits L) (base (p.ctrs.getD i 0)) 106
    have bound : blocks h trial ≤ 106 := blocks_search106 _ _ _ (fun _ => rfl) _
    rw [scanLayerCost_succ]
    simp only [scanLayers,blocks_bind]
    change blocks h trial + blocks h (match eval h trial with
      | none => pure none
      | some (_,x) => do
        let r ← layerRoot L i q x (p.lparts.getD i ([],[]))
        match ← scanLayers idx p (i+1) r n with
        | none => pure none
        | some (cs,t) => pure (some (_::cs,t))) ≤ _
    cases ht : eval h trial with
    | none => simp only [blocks_pure,Nat.add_zero]; unfold vlayerB; omega
    | some cx =>
      obtain ⟨c,x⟩:=cx
      have yes:= (hit h (layerInput i q node) (decodeDigits L) (fun _ => rfl) ht).2.2.1
      have lr:=blocks_layerRoot h L i q x (p.lparts.getD i ([],[])) (decodeDigits_sum _ _ _ yes)
      simp only [blocks_bind]
      have tail:=ih (i+1) (eval h (layerRoot L i q x (p.lparts.getD i ([],[]))))
      split <;> simp only [blocks_pure,Nat.add_zero] <;> change _ ≤ 105+(1+L.V+packB L.l+L.h)+_ <;> omega

theorem blocks_scan (h : Hash) (m : Message) (p : SigParts) :
    blocks h (scan m p) ≤ 2710 := by
  let trial:=search (digestInput p.R m) frozen.parseDigest (base p.dctr) 106
  have bound : blocks h trial ≤ 106 := blocks_search106 _ _ _ (fun _ => rfl) _
  simp only [scan,blocks_bind]
  change blocks h trial + blocks h (match eval h trial with
    | none => pure none
    | some (c,f) => do
      let r ← forestRoot f p
      match ← scanLayers f.idx p 0 r frozen.d with
      | none => pure none
      | some (cs,t) => pure (some (c,cs,t))) ≤ 2710
  cases ht : eval h trial with
  | none => simp only [blocks_pure,Nat.add_zero]; omega
  | some cf =>
    obtain ⟨c,f⟩:=cf
    simp only [blocks_bind]
    have forest:=blocks_forestRoot h f p
    have tail:=blocks_scanLayers h f.idx p frozen.d 0 (eval h (forestRoot f p))
    have total : 106 + (frozen.kt * vtreeB frozen + rootsB frozen.kt) + scanLayerCost 0 frozen.d = 2710 := by decide
    split <;> simp only [blocks_pure,Nat.add_zero] <;> omega

end ShrincsGolfCandidate.BigRung.GroupedSpec
