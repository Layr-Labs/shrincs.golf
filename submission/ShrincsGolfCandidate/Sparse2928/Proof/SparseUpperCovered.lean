import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperPathBack
import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperSigning

namespace ShrincsGolfCandidate.Sparse2928.UpperSecurity
open ShrincsGolf OracleComp OracleSpec V3.Requests V3.SecCodec V3.SparseBlindGame PublicSign PublicVerify
open V3.SecFinish (queryTrace)
open _root_.Sparse2928.Digits
set_option maxHeartbeats 800000
set_option maxRecDepth 8500

theorem leaf_back (h : Hash) (g : V3.BlindCore.Table Site) (hist : List Issued) (calls : List Query)
    (guarded : Guarded h g hist calls) (l : Fin 4) (t : Word) (i : Fin 4096) (range : i.val<2^htH l)
    (tips : Fin (htL l)→Node129) (mem : Frames.leafRequest l i t tips∈calls)
    (known : MatchesLow g (.leaf l t i) (Frames.asWide (loNode (h (Frames.leafRequest l i t tips))))) :
    ∀ j,Known g hist (endSite l t i j) (tips j) := by
  let a:=Gate.leaf l t i tips
  have hit:=narrow_hit g a.query a.frame.site (h a.query) (leaf_width l t i tips) known
  exact fun j=>guarded a range mem hit (endpointPairs l t i tips j) (List.mem_ofFn.mpr ⟨j,rfl⟩)

theorem body_covered (h : Hash) (g : V3.BlindCore.Table Site) (hist : List Issued) (calls : List Query)
    (guarded : Guarded h g hist calls) (l : Fin 4) (t : Word) (i : Fin 4096)
    (si : i.val<2^htH l) (d : Fin (htL l)→Nat) (dd : ∀ j,d j≤htW l-1)
    (a : Opening l) (ns : ∀ j,Narrow (a.path j)) (every : ∀ q∈bodyCalls h l t i d a,q∈calls)
    (root : MatchesLow g (nodePos l t 0 (htH l)) (rootValue h l t i d a)) :
    ∀ j : Fin (htL l), Known g hist (chainPos l t i (lane l j) (htW l-1-d j)) (a.values j) := by
  let sides:=List.ofFn a.path
  have len:sides.length=htH l:=List.length_ofFn
  have bounds : i.val<2^sides.length := by rwa [len]
  have narrow (s) (m:s∈sides) : Narrow s := by obtain ⟨j,rfl⟩:=List.mem_ofFn.mp m;exact ns j
  have paths (q) (m : q∈queryTrace h (pathProgram l t i 0 (leafValue h l t i d a) sides)) : q∈calls :=
    every q (List.mem_append_right _ (List.mem_cons_of_mem _ m))
  have certified:=path_back h g hist calls guarded l t sides i 0 (leafValue h l t i d a) bounds
    (by simp only [len,Nat.zero_add]) rfl narrow paths root
  have eq : nodePos l t i 0=.leaf l t i := by rw [nodePos_small _ _ _ _ i.isLt (by decide)];simp [merkleAt]
  rw [eq] at certified
  have leafMem:=every _ (List.mem_append_right _ (List.mem_cons_self ..))
  have finishers:=leaf_back h g hist calls guarded l t i si (ends h l t i d a) leafMem certified
  intro j
  let k:=htW l-1-d j
  have ksum:k+d j=htW l-1:=Nat.sub_add_cancel (dd j)
  have seen : Known g hist (chainPos l t i (lane l j) (k+d j)) (ends h l t i d a j) := by
    rw [ksum,chainPos_tip];exact finishers j
  have has (q) (m:q∈queryTrace h (walk 0 l i j.val t k (a.values j) (d j))) : q∈calls :=
    every q (List.mem_append_left _ (gather_calls h (htL l) (fun u=>walk 0 l i u.val t (htW l-1-d u) (a.values u) (d u)) j q m))
  exact walk_back h g hist calls guarded l t i j si (d j) k (a.values j) ksum.le has seen

theorem actual_covered_word (h : Hash) (g : V3.BlindCore.Table Site) (hist : List Issued) (calls : List Query)
    (guarded : Guarded h g hist calls) (R : WordTable) (recorded : Recorded R hist)
    (p : Wire.Decoded) (l : Fin 4) (ix : Nat) (cur result : Node129)
    (reaches : run h (upper p l ix cur)=some result)
    (every : ∀ q∈queryTrace h (upper p l ix cur),q∈calls)
    (root : MatchesLow g (nodePos l (BitVec.ofNat 64 (ix/2^htH l)) 0 (htH l)) result) :
    ∃ raw, R l (BitVec.ofNat 64 (ix/2^htH l)) (ix%2^htH l)=some raw ∧
      (wordAnswer h p l ix cur).extractLsb' 0 64=raw.extractLsb' 0 64 ∧
      (wordAnswer h p l ix cur).extractLsb' 64 64=raw.extractLsb' 64 64 := by
  let lo:=(wordAnswer h p l ix cur).extractLsb' 0 64
  let hi:=(wordAnswer h p l ix cur).extractLsb' 64 64
  let d:=extractDigit l lo hi
  let t:=BitVec.ofNat 64 (ix/2^htH l)
  have small : ix%2^htH l<2^htH l:=Nat.mod_lt _ (by positivity)
  let i : Fin 4096:=⟨ix%2^htH l,small.trans_le (stepBound l).2.2⟩
  let a:=fromWire p l
  rw [actual_upper] at reaches
  by_cases accepted:wotsAccept l lo hi=true
  · have hit : readDigits l (wordAnswer h p l ix cur)=some d:=if_pos accepted
    rw [hit,Option.map_some] at reaches
    have matched : rootValue h l t i d a=result:=Option.some.inj reaches
    have certified : MatchesLow g (nodePos l t 0 (htH l)) (rootValue h l t i d a):=matched ▸ root
    have called (q) (m:q∈bodyCalls h l t i d a) : q∈calls := by
      apply every
      rw [actual_calls h p l ix cur d hit]
      exact List.mem_cons_of_mem _ m
    have back:=body_covered h g hist calls guarded l t i small d (extractDigit_le_w_sub_one l lo hi)
      a (wire_narrow p l) called certified
    apply covered_word R hist recorded l t i lo hi accepted
    intro j
    let k:=htW l-1-d j
    have w:=(stepBound l).1
    have bk:k<128:=by dsimp only [k];omega
    have start:= (back j).1
    rw [chainPos_small _ _ _ _ _ bk] at start
    exact (known_start hist l t i (lane l j) ⟨k,bk⟩).mp start
  · have miss : readDigits l (wordAnswer h p l ix cur)=none:=if_neg accepted
    rw [miss] at reaches;cases reaches

end ShrincsGolfCandidate.Sparse2928.UpperSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.actual_covered_word
