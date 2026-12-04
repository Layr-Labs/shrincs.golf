import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperWitnesses

namespace ShrincsGolfCandidate.Sparse2928.UpperSecurity
open ShrincsGolf OracleComp OracleSpec V3.Requests V3.SparseBlindGame V3.SecCodec PublicVerify PublicSign
open V3.SecFinish (queryTrace)
open _root_.Sparse2928.Digits
set_option maxHeartbeats 850000
set_option maxRecDepth 8400

theorem body_honest (w : V3.SecPlanting.Words Site) (base : Hash) (sk : SecretKey)
    (hist : List Issued) (calls : List Query) (l : Fin 4) (t : Word) (i : Fin 4096) (si : i.val<2^htH l)
    (d : Fin (htL l)→Nat) (dd : ∀ j,d j≤htW l-1) (a : Opening l) (ns : ∀ j,Narrow (a.path j))
    (h : Hash) (hh : h=plantRef (Frames.seed sk) w base) (guarded : Guarded h (lowTable w) hist calls)
    (every : ∀ q∈bodyCalls h l t i d a,q∈calls)
    (root : MatchesLow (lowTable w) (nodePos l t 0 (htH l)) (rootValue h l t i d a)) :
    a=genuine h sk l t i d := by
  have cert:=body_covered h (lowTable w) hist calls guarded l t i si d dd a ns every root
  have values : a.values=(genuine h sk l t i d).values := by
    funext j
    let k:=htW l-1-d j
    have honest:=chain_prefix w base sk l t i j si k (Nat.sub_le _ _)
    have m : (fullLabel ((genuine h sk l t i d).values j)).Matches (lowTable w (chainPos l t i (lane l j) k)) := by
      subst h; exact honest
    exact (full_matched _ _ (cert j).2).trans (full_matched _ _ m).symm
  have path : a.path=(genuine h sk l t i d).path := by
    let sides:=List.ofFn a.path
    have len:sides.length=htH l:=List.length_ofFn
    have small : i.val<2^sides.length:=by rwa [len]
    have narrow (s) (m:s∈sides) : Narrow s := by obtain ⟨j,rfl⟩:=List.mem_ofFn.mp m;exact ns j
    have mem (q) (m:q∈queryTrace h (pathProgram l t i 0 (leafValue h l t i d a) sides)) : q∈calls :=
      every _ (List.mem_append_right _ (List.mem_cons_of_mem _ m))
    have checked:=path_unique h w hist calls guarded l t sides i 0 (leafValue h l t i d a) small
      (by simp only [len,Nat.zero_add]) rfl narrow mem root
    rw [len] at checked
    subst h
    exact List.ofFn_injective (checked.trans (honest_witness w base sk l t i d si).symm)
  cases a;unfold genuine at values path ⊢;simp_all

theorem row_bytes (w : V3.SecPlanting.Words Site) (base : Hash) (sk : SecretKey)
    (hist : List Issued) (calls : List Query) (p : Wire.Decoded) (l : Fin 4) (ix : Nat) (cur y : Node129)
    (h : Hash) (hh : h=plantRef (Frames.seed sk) w base) (guarded : Guarded h (lowTable w) hist calls)
    (reaches : run h (upper p l ix cur)=some y)
    (every : ∀ q∈queryTrace h (upper p l ix cur),q∈calls)
    (root : MatchesLow (lowTable w) (nodePos l (BitVec.ofNat 64 (ix/2^htH l)) 0 (htH l)) y) :
    ∃ d, readDigits l (wordAnswer h p l ix cur)=some d ∧
      fromWire p l=genuine h sk l (BitVec.ofNat 64 (ix/2^htH l)) (ix%2^htH l) d := by
  rw [actual_upper] at reaches
  obtain ⟨d,accept,result⟩:=Option.map_eq_some_iff.mp reaches
  refine ⟨d,accept,?_⟩
  have si : ix%2^htH l<2^htH l := Nat.mod_lt _ (by positivity)
  let i : Fin 4096:=⟨ix%2^htH l,si.trans_le (stepBound l).2.2⟩
  have dd : ∀ j,d j≤htW l-1 := by
    dsimp only [readDigits] at accept
    split at accept
    · cases Option.some.inj accept;apply extractDigit_le_w_sub_one
    · cases accept
  apply body_honest w base sk hist calls l _ i si d dd (fromWire p l) (wire_narrow p l) h hh guarded
  · intro q m;apply every
    rw [actual_calls h p l ix cur d accept]
    exact List.mem_cons_of_mem _ m
  · exact result ▸ root

end ShrincsGolfCandidate.Sparse2928.UpperSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.row_bytes
