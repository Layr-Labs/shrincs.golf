import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerCanonical
namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity
open ShrincsGolf V3.Requests V3.SparseBlindGame
set_option maxHeartbeats 850000
set_option maxRecDepth 8500

def layerBase (s : Rounds) := 128*(10-s.val)

def Site.rank : Site → Nat
  | .seed s ..=>layerBase s
  | .step s _ _ j k=>layerBase s+16*(4-j.val)+k.val+1
  | .mix s ..=>layerBase s+16*(5-(RowRef.fromNumber s).shape.depth)
  | .localTree s _ _ j=>layerBase s+16*(5-j.val)
  | .outer _ _ j=>1408+j.val

theorem endpoint_rank (r : RowRef) (t : Word) (i : Fin 16) (j : Coordinate r.shape) :
    (endpoint r t i j).rank=layerBase r.number+16*(4-j.val)+r.shape.caps j := by
  have cap:=shape_bounds r j
  simp only [endpoint,Site.rank,Nat.mod_eq_of_lt cap.1,Nat.mod_eq_of_lt (show r.shape.caps j-1<12 by omega)]
  omega

theorem chain_rank (r : RowRef) (t : Word) (i : Fin 16) (j : Coordinate r.shape) (k : Fin 12) :
    (chainAt r t i j k).rank ≤ layerBase r.number+16*(4-j.val)+k.val := by
  have cap:=shape_bounds r j
  have depth:=row_depth r
  have inrange:j.val≤r.shape.depth:=by have:=j.isLt;omega
  by_cases zero:k.val=0
  · rw [chainAt,if_pos zero]
    split
    · simp only [Site.rank];omega
    · split
      · simp only [Site.rank,RowRef.restore];omega
      · have lim:j.val+1<4:=by omega
        simp only [Site.rank,Nat.mod_eq_of_lt lim];omega
  · simp only [chainAt,if_neg zero,Site.rank,Nat.mod_eq_of_lt cap.1,Nat.mod_eq_of_lt (show k.val-1<12 by omega)]
    omega

theorem outer_rank (p : Position) (i : Fin 64) (j : Fin 6) : (outerAt p i j).rank < 1408+j.val := by
  by_cases z:j.val=0
  · simp only [outerAt,if_pos z,Site.rank,layerBase,Fin.val_zero];omega
  · simp only [outerAt,if_neg z,Site.rank];omega

theorem Physical.ranked (a : Physical) (p) (m:p∈a.frame.inputs) : p.1.rank<a.frame.site.rank := by
  cases a with
  | step r t i j k x=>
    change p∈[_] at m;obtain rfl:=List.mem_singleton.mp m
    change (chainAt r t i j k).rank<layerBase r.number+16*(4-j.val%5)+k.val+1
    rw [Nat.mod_eq_of_lt (shape_bounds r j).1]
    exact Nat.lt_succ_of_le (chain_rank ..)
  | terminal t i x=>
    change p∈[_] at m;obtain rfl:=List.mem_singleton.mp m
    change 27<32;decide
  | middle s pos o i x y=>
    change p∈[_,_] at m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with eq|eq <;> subst p
    · change layerBase s.castSucc+0+5+1<layerBase s.castSucc+16*(5-(RowRef.fromNumber s.castSucc).shape.depth)
      rw [show RowRef.fromNumber s.castSucc=RowRef.middle s from Fin.lastCases_castSucc s]
      change layerBase s.castSucc+0+5+1<layerBase s.castSucc+16*(5-4);omega
    · change layerBase s.succ+16*(5-0)<layerBase s.castSucc+16*(5-(RowRef.fromNumber s.castSucc).shape.depth)
      simp only [layerBase,Fin.val_succ,Fin.val_castSucc];omega
  | localTree r t i j x y=>
    change p∈[_,_] at m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    have depth:=row_depth r
    have cap:=shape_bounds r j.castSucc
    have ready (n : Fin 16) : (endpoint r t n j.castSucc).rank<layerBase r.number+16*(5-j.val%4) := by
      rw [endpoint_rank,Nat.mod_eq_of_lt (show j.val<4 by omega)]
      simp only [Fin.val_castSucc];omega
    rcases m with eq|eq <;> subst p <;> exact ready _
  | outer pos i j x y=>
    change p∈[_,_] at m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with eq|eq <;> subst p <;> exact outer_rank .. 
end ShrincsGolfCandidate.Sparse2928.LowerSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.Physical.ranked
