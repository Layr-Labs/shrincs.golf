import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperPlantedTree

namespace ShrincsGolfCandidate.Sparse2928.UpperSecurity
open ShrincsGolf OracleComp OracleSpec V3.Requests V3.SparseBlindGame V3.SecCodec PublicVerify PublicSign
open V3.SecFinish (queryTrace queryTrace_bind_final)
open _root_.Sparse2928.Digits
set_option maxHeartbeats 850000
set_option maxRecDepth 8400

def expectedPath (w : V3.SecPlanting.Words Site) (l : Fin 4) (t : Word) (i lev : Nat) : Nat → List Node129
  | 0=>[]
  | n+1=>atNode w l t (i^^^1) lev :: expectedPath w l t (i/2) (lev+1) n

theorem unique_low (v : BitVec 129) (x y : Node129) (nx : Narrow x) (ny : Narrow y)
    (h : (siblingLabel x).Matches v) (g : (siblingLabel y).Matches v) : x=y := by
  have sameX:=narrow_matched (node129To128 x) v (show (siblingLabel (Frames.asWide (node129To128 x))).Matches v from h)
  have sameY:=narrow_matched (node129To128 y) v (show (siblingLabel (Frames.asWide (node129To128 y))).Matches v from g)
  exact (narrow_reset x nx).symm.trans ((congrArg Frames.asWide (sameX.trans sameY.symm)).trans (narrow_reset y ny))

theorem path_unique (h : Hash) (w : V3.SecPlanting.Words Site) (hist : List Issued) (calls : List Query)
    (guarded : Guarded h (lowTable w) hist calls) (l : Fin 4) (t : Word) (sides : List Node129)
    (i lev : Nat) (x : Node129) (small : i<2^sides.length) (height : lev+sides.length=htH l)
    (nx : Narrow x) (ns : ∀ s∈sides,Narrow s)
    (mem : ∀ q∈queryTrace h (pathProgram l t i lev x sides),q∈calls)
    (hit : MatchesLow (lowTable w) (nodePos l t 0 (htH l)) (climb h 2 l t lev i x sides)) :
    sides=expectedPath w l t i lev sides.length := by
  induction sides generalizing i lev x with
  | nil=>rfl
  | cons s tail ih=>
    let next:=run h (parent 2 l i lev t x s)
    have sl:=small
    rw [List.length_cons,pow_succ] at sl
    have bound:i/2<2^tail.length:=by omega
    have nheight:lev+1+tail.length=htH l:=by simpa only [List.length_cons,Nat.add_right_comm lev 1,Nat.add_assoc] using height
    have narrow:=parent_narrow h 2 l i lev t x s (Or.inl rfl)
    have sn (item) (m:item∈tail):Narrow item:=ns _ (List.mem_cons_of_mem _ m)
    have rest (q) (mq : q∈queryTrace h (pathProgram l t (i/2) (lev+1) next tail)) : q∈calls := by
      apply mem;rw [pathProgram,queryTrace_bind_final,parent_call,List.singleton_append];exact List.mem_cons_of_mem _ mq
    have last:=path_back h (lowTable w) hist calls guarded l t tail (i/2) (lev+1) next bound nheight narrow sn rest hit
    have ihTail:=ih (i/2) (lev+1) next bound nheight narrow sn rest hit
    have site : pairQuery l t i lev x s∈calls := by
      apply mem;rw [pathProgram,queryTrace_bind_final,parent_call,List.singleton_append];exact List.mem_cons_self ..
    have ish:i<4096:=small.trans_le ((Nat.pow_le_pow_right (by decide : 0<2) (by omega : (s::tail).length≤htH l)).trans (stepBound l).2.2)
    have depth:htH l-(lev+1)=tail.length:=by omega
    have sibling:=(pair_back_both h (lowTable w) hist calls guarded l t i lev x s (by omega)
      (depth ▸ bound) ish nx (ns _ (List.mem_cons_self ..)) site last).2.2
    exact congrArg₂ List.cons (unique_low _ s _ (ns _ (List.mem_cons_self ..)) rfl sibling (low_answer _)) ihTail

theorem toggled_small (i n : Nat) (small : i<2^(n+1)) : i^^^1<2^(n+1) := by
  rw [pow_succ] at small ⊢
  by_cases e:i%2=0
  · rw [Nat.xor_one_of_even (Nat.even_iff.mpr e)];omega
  · rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr (by omega))];omega

theorem merkle_witness (w : V3.SecPlanting.Words Site) (base : Hash) (key : Node) (l : Fin 4)
    (t : Word) (n lev i : Nat) (xs : Table) (height : lev+n=htH l) (si : i<2^n)
    (matched : ∀ j<2^n,xs j=atNode w l t j lev) :
    (run (plantRef key w base) (merkle 2 l t lev n i xs)).2=expectedPath w l t i lev n := by
  induction n generalizing lev i xs with
  | zero=>rfl
  | succ n ih=>
    let h:=plantRef key w base
    let vals:=fun j : Fin (2^n)=>run h (parent 2 l (2*j.val) lev t (xs (2*j.val)) (xs (2*j.val+1)))
    have kheight:lev+1+n=htH l:=by omega
    have source (j : Nat) (bound : j<2^n) : extend zero vals j=atNode w l t j (lev+1) := by
      rw [extend,dif_pos bound]
      change run h (parent 2 l (2*j) lev t _ _)=_
      have hi : 2*j+1<2^(n+1):=by rw [pow_succ];omega
      have total:2^(n+1)≤4096:=(Nat.pow_le_pow_right (by decide : 0<2) (by omega : n+1≤htH l)).trans (stepBound l).2.2
      rw [matched (2*j) (by omega),matched (2*j+1) hi]
      exact parent_planted w base key l t lev j (by omega) (by rwa [show htH l-(lev+1)=n by omega]) (hi.trans_le total)
    simp only [run,merkle,evalWithAnswerFn_bind,PublicKeygen.eval_gather,evalWithAnswerFn_pure]
    apply congrArg₂ List.cons (matched _ (toggled_small i n si))
    exact ih (lev+1) (i/2) (extend zero vals) kheight (by rw [pow_succ] at si;omega) source

theorem honest_witness (w : V3.SecPlanting.Words Site) (base : Hash) (sk : SecretKey) (l : Fin 4)
    (t : Word) (i : Nat) (d : Fin (htL l)→Nat) (bound : i<2^htH l) :
    List.ofFn (genuine (plantRef (Frames.seed sk) w base) sk l t i d).path=expectedPath w l t i 0 (htH l) := by
  let h:=plantRef (Frames.seed sk) w base
  have source (j : Nat) (sj:j<2^htH l) : leafTable h sk l t j=atNode w l t j 0 :=
    (show leafTable h sk l t j=leafLabel h sk l t j from dif_pos sj).trans
      (honest_leaf_planted w base sk l t ⟨j,sj.trans_le (stepBound l).2.2⟩ sj)
  have lens:=(eval_merkle h 2 l t 0 (htH l) i (leafTable h sk l t) bound).1
  exact (path_list _ zero lens).trans (merkle_witness w base (Frames.seed sk) l t (htH l) 0 i _ (Nat.zero_add _) bound source)

end ShrincsGolfCandidate.Sparse2928.UpperSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.path_unique
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.honest_witness
