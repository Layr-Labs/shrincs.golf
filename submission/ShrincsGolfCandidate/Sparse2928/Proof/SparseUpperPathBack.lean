import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperBackward

namespace ShrincsGolfCandidate.Sparse2928.UpperSecurity
open ShrincsGolf OracleComp OracleSpec V3.Requests V3.SecCodec V3.SparseBlindGame PublicSign PublicVerify
open V3.SecFinish (queryTrace queryTrace_bind_final)
open _root_.Sparse2928.Digits
set_option maxHeartbeats 780000
set_option maxRecDepth 8000

def nodePos (l : Fin 4) (t : Word) (i lev : Nat) := merkleAt l t
  ⟨i%4096,Nat.mod_lt _ (by decide)⟩ ⟨lev%32,Nat.mod_lt _ (by decide)⟩

theorem nodePos_small (l : Fin 4) (t : Word) (i lev : Nat) (si : i<4096) (sl : lev<32) :
    nodePos l t i lev=merkleAt l t ⟨i,si⟩ ⟨lev,sl⟩ := by
  unfold nodePos
  congr 1 <;> apply Fin.ext <;> apply Nat.mod_eq_of_lt <;> assumption

theorem nodePos_succ (l : Fin 4) (t : Word) (i lev : Nat) (si : i<4096) (sl : lev+1<32) :
    nodePos l t i (lev+1)=.branch l t ⟨i,si⟩ ⟨lev,by omega⟩ := by
  rw [nodePos_small _ _ _ _ si sl]
  have ne : (⟨lev+1,sl⟩ : Fin 32)≠0 := fun e=>by have:=congrArg Fin.val e;change lev+1=0 at this;omega
  simp only [merkleAt,if_neg ne,Nat.add_one_sub_one]

def MatchesLow (g : V3.BlindCore.Table Site) (s : Site) (x : Node129) := (siblingLabel x).Matches (g s)

theorem branch_back (h : Hash) (g : V3.BlindCore.Table Site) (hist : List Issued) (calls : List Query)
    (guarded : Guarded h g hist calls) (l : Fin 4) (t : Word) (p : Fin 2048) (v : Fin 32)
    (range : v.val<htH l) (si : p.val<2^(htH l-(v.val+1))) (a b : Node)
    (mem : Frames.pairRequest 2 l p v t (Frames.asWide a) (Frames.asWide b)∈calls)
    (hit : MatchesLow g (.branch l t ⟨p.val,by omega⟩ v)
      (Frames.asWide (loNode (h (Frames.pairRequest 2 l p v t (Frames.asWide a) (Frames.asWide b)))))) :
    KnownLow g hist (merkleAt l t (leftIx p) v) (Frames.asWide a) ∧
    KnownLow g hist (merkleAt l t (rightIx p) v) (Frames.asWide b) := by
  let gate:=Gate.branch l t p v range a b
  have invoice:=narrow_hit g gate.query gate.frame.site (h gate.query)
    (branch_width l t p v (Frames.asWide a) (Frames.asWide b)) hit
  have inputs:=guarded gate si mem invoice
  exact ⟨inputs _ (List.mem_cons_self ..),inputs _ (List.mem_cons_of_mem _ (List.mem_singleton_self ..))⟩

attribute [local irreducible] Frames.pairRequest

theorem pair_back_both (h : Hash) (g : V3.BlindCore.Table Site) (hist : List Issued) (calls : List Query)
    (guarded : Guarded h g hist calls) (l : Fin 4) (t : Word) (i lev : Nat) (x sib : Node129)
    (range : lev<htH l) (ri : i/2<2^(htH l-(lev+1))) (small : i<4096)
    (nx : Narrow x) (ns : Narrow sib) (mem : pairQuery l t i lev x sib∈calls)
    (hit : MatchesLow g (nodePos l t (i/2) (lev+1)) (run h (parent 2 l i lev t x sib))) :
    KnownLow g hist (nodePos l t i lev) x ∧ KnownLow g hist (nodePos l t (i^^^1) lev) sib := by
  let p : Fin 2048:=⟨i/2,by omega⟩
  have cap:=(show ∀ l : Fin 4,htH l<32 by decide) l
  let v : Fin 32:=⟨lev,by omega⟩
  rw [pair_eval,nodePos_succ _ _ _ _ (by omega) (by omega)] at hit
  rw [nodePos_small _ _ _ _ small v.isLt]
  by_cases even:i%2=0
  · have shape : pairQuery l t i lev x sib=Frames.pairRequest 2 l p v t
        (Frames.asWide (node129To128 x)) (Frames.asWide (node129To128 sib)) := by
      rw [narrow_reset x nx,narrow_reset sib ns];simp only [pairQuery,ordered,even,if_true];rfl
    rw [shape] at mem
    rw [shape] at hit
    have back:=(branch_back h g hist calls guarded l t p v range ri (node129To128 x) (node129To128 sib) mem hit)
    have atIx:leftIx p=(⟨i,small⟩ : Fin 4096) := Fin.ext (by change 2*(i/2)=i;omega)
    have sibling:i^^^1=i+1:=Nat.xor_one_of_even (Nat.even_iff.mpr even)
    have sr : i+1<4096:=by omega
    have sideIx:rightIx p=(⟨i+1,sr⟩ : Fin 4096):=Fin.ext (by change 2*(i/2)+1=i+1;omega)
    rw [atIx,sideIx,narrow_reset x nx,narrow_reset sib ns] at back
    rw [sibling,nodePos_small _ _ _ _ sr v.isLt]
    exact back
  · have shape : pairQuery l t i lev x sib=Frames.pairRequest 2 l p v t
        (Frames.asWide (node129To128 sib)) (Frames.asWide (node129To128 x)) := by
      rw [narrow_reset x nx,narrow_reset sib ns];simp only [pairQuery,ordered,even,if_false];rfl
    rw [shape] at mem
    rw [shape] at hit
    have back:=(branch_back h g hist calls guarded l t p v range ri (node129To128 sib) (node129To128 x) mem hit)
    have atIx:rightIx p=(⟨i,small⟩ : Fin 4096) := Fin.ext (by change 2*(i/2)+1=i;omega)
    have odd:i%2=1:=by omega
    have sibling:i^^^1=i-1:=Nat.xor_one_of_odd (Nat.odd_iff.mpr odd)
    have sr : i-1<4096:=by omega
    have sideIx:leftIx p=(⟨i-1,sr⟩ : Fin 4096):=Fin.ext (by change 2*(i/2)=i-1;omega)
    rw [atIx,sideIx,narrow_reset x nx,narrow_reset sib ns] at back
    rw [sibling,nodePos_small _ _ _ _ sr v.isLt]
    exact back.symm

theorem path_back (h : Hash) (g : V3.BlindCore.Table Site) (hist : List Issued) (calls : List Query)
    (guarded : Guarded h g hist calls) (l : Fin 4) (t : Word) (sides : List Node129)
    (i lev : Nat) (x : Node129) (small : i<2^sides.length) (height : lev+sides.length=htH l)
    (nx : Narrow x) (ns : ∀ s∈sides,Narrow s)
    (mem : ∀ q∈queryTrace h (pathProgram l t i lev x sides),q∈calls)
    (hit : MatchesLow g (nodePos l t 0 (htH l)) (climb h 2 l t lev i x sides)) :
    MatchesLow g (nodePos l t i lev) x := by
  induction sides generalizing i lev x with
  | nil =>
    have iz:i=0:=by simpa only [List.length_nil,pow_zero,Nat.lt_one_iff] using small
    have vl:lev=htH l:=height
    subst i;subst lev;exact hit
  | cons s tail ih =>
    let next:=run h (parent 2 l i lev t x s)
    have nsmall:=small
    rw [List.length_cons,pow_succ] at nsmall
    have hi : i/2<2^tail.length := by omega
    have newHeight : lev+1+tail.length=htH l := by simpa only [List.length_cons,Nat.add_right_comm lev 1,Nat.add_assoc] using height
    have rest (q) (mq : q∈queryTrace h (pathProgram l t (i/2) (lev+1) next tail)) : q∈calls := by
      apply mem
      rw [pathProgram,queryTrace_bind_final,parent_call,List.singleton_append]
      exact List.mem_cons_of_mem _ mq
    have back:=ih (i/2) (lev+1) next hi newHeight (parent_narrow h 2 l i lev t x s (Or.inl rfl))
      (fun item m=>ns item (List.mem_cons_of_mem _ m)) rest hit
    have site : pairQuery l t i lev x s∈calls := by
      apply mem
      rw [pathProgram,queryTrace_bind_final,parent_call,List.singleton_append]
      exact List.mem_cons_self ..
    have ish:i<4096 := small.trans_le ((Nat.pow_le_pow_right (by decide : 0<2) (by omega : (s::tail).length≤htH l)).trans (stepBound l).2.2)
    have depth:htH l-(lev+1)=tail.length := by omega
    exact (pair_back_both h g hist calls guarded l t i lev x s (by omega) (depth ▸ hi) ish nx (ns s (List.mem_cons_self ..)) site back).1.2

end ShrincsGolfCandidate.Sparse2928.UpperSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.path_back
