import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperStrong
import ShrincsGolfCandidate.Sparse2928.Proof.SparseDiscloseScope
namespace ShrincsGolfCandidate.Sparse2928.UpperSecurity
open ShrincsGolf OracleComp OracleSpec V3.Requests V3.SparseBlindGame V3.SecCodec PublicVerify PublicSign
open _root_.Sparse2928.Digits
set_option maxHeartbeats 330000
set_option maxRecDepth 7300

/-- The granted record can simulate an opening using only public addresses
    and the labels disclosed so far. -/
def readNode (seen : V3.BlindCore.Record Site) (s : Site) : Node129 :=
  decodeNode129 ((seen s).getD 0)

def readSibling (seen : V3.BlindCore.Record Site) (s : Site) : Node129 :=
  Frames.asWide (decodeNode (((seen s).getD 0).extractLsb' 0 128))

def publicPath (seen : V3.BlindCore.Record Site) (l : Fin 4) (t : Word) (ix lev : Nat) : Nat→List Node129
  | 0=>[]
  | n+1=>readSibling seen (nodePos l t (ix^^^1) lev) :: publicPath seen l t (ix/2) (lev+1) n

private theorem xor_half (ix : Nat) : (ix^^^1)/2=ix/2 := by
  by_cases e:ix%2=0
  · rw [Nat.xor_one_of_even (Nat.even_iff.mpr e)];omega
  · rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr (by omega))];omega

theorem visible_issued (hist : List Issued) (l : Fin 4) (t : Word) (i : Fin 4096)
    (r : Issued) (rl : r.layer=l) (rt : r.tree=t) (ri : r.leaf=i.val) (mem : r∈hist)
    (d : Fin (htL l)→Nat) (digits : ∀j,r.remaining j.val=d j) (j : Fin (htL l)) :
    Visible hist (chainPos l t i (lane l j) (htW l-1-d j)) := by
  let k:=htW l-1-d j
  have small : k<128:=lt_of_le_of_lt (Nat.sub_le _ _) (by have:=(stepBound l).1;omega)
  rw [chainPos_small _ _ _ _ _ small]
  apply (known_start ..).mpr
  exact ⟨j.isLt,Nat.sub_le _ _,r,mem,rl,rt,ri,(digits j ▸ le_rfl)⟩

theorem path_from_record (w : V3.SecPlanting.Words Site) (seen : V3.BlindCore.Record Site)
    (l : Fin 4) (t : Word) (leaf : Nat) (r : Issued) (rl : r.layer=l) (rt : r.tree=t)
    (ri : r.leaf=leaf) (hist : List Issued) (mem : r∈hist)
    (known : ∀s,Visible hist s→seen s=some (lowTable w s)) (n lev ix : Nat)
    (height : lev+n=htH l) (bound : ix<2^n) (atLevel : ix=leaf/2^lev) :
    publicPath seen l t ix lev n=expectedPath w l t ix lev n := by
  induction n generalizing lev ix with
  | zero=>rfl
  | succ n ih=>
    have hn : n+1≤htH l:=by omega
    have cap : 2^(n+1)≤4096:=(Nat.pow_le_pow_right (by decide : 0<2) hn).trans (stepBound l).2.2
    have st : ix^^^1<4096:=(toggled_small ix n bound).trans_le cap
    have sl : lev<32:=by have:=(show ∀ l : Fin 4,htH l<32 by decide) l;omega
    have grow : ix/2=leaf/2^(lev+1):=by rw [atLevel,Nat.div_div_eq_div_mul,pow_succ]
    have visible:Visible hist (nodePos l t (ix^^^1) lev):=by
      rw [nodePos_small _ _ _ _ st sl]
      apply (merkle_visible ..).mpr
      exact Or.inr ⟨r,mem,rl,rt,by rw [ri];exact (xor_half ix).trans grow⟩
    have value:=known _ visible
    have same : readSibling seen (nodePos l t (ix^^^1) lev)=atNode w l t (ix^^^1) lev := by
      unfold readSibling atNode
      rw [value,Option.getD_some]
      exact congrArg Frames.asWide (narrow_matched _ _ (low_answer _)).symm
    exact congrArg₂ List.cons same (ih (lev+1) (ix/2) (by omega) (by rw [pow_succ] at bound;omega) grow)

def issuedOpening (seen : V3.BlindCore.Record Site) (l : Fin 4) (t : Word) (i : Fin 4096)
    (d : Fin (htL l)→Nat) : Opening l :=
  ⟨fun j=>readNode seen (chainPos l t i (lane l j) (htW l-1-d j)),
    fun j=>(publicPath seen l t i.val 0 (htH l)).getD j.val zero⟩

private theorem ext_opening {l : Fin 4} {o o' : Opening l}
    (values : o.values=o'.values) (path : o.path=o'.path) : o=o' := by
  cases o;cases o';simp_all

theorem issued_bytes (w : V3.SecPlanting.Words Site) (base : Hash) (sk : SecretKey)
    (seen : V3.BlindCore.Record Site) (hist : List Issued) (l : Fin 4) (t : Word) (i : Fin 4096)
    (bound : i.val<2^htH l) (r : Issued) (rl : r.layer=l) (rt : r.tree=t)
    (ri : r.leaf=i.val) (mem : r∈hist) (d : Fin (htL l)→Nat) (digits : ∀j,r.remaining j.val=d j)
    (known : ∀s,Visible hist s→seen s=some (lowTable w s)) :
    issuedOpening seen l t i d=genuine (plantRef (Frames.seed sk) w base) sk l t i d := by
  have path:=path_from_record w seen l t i.val r rl rt ri hist mem known (htH l) 0 i.val
    (Nat.zero_add _) bound (by simp)
  have actual:=honest_witness w base sk l t i.val d bound
  apply ext_opening
  · funext j
    have value:=known _ (visible_issued hist l t i r rl rt ri mem d digits j)
    change readNode seen _=_
    unfold readNode
    rw [value,Option.getD_some]
    exact (full_matched _ _ (chain_prefix w base sk l t i j bound (htW l-1-d j) (Nat.sub_le _ _))).symm
  · funext j
    change (publicPath seen l t i.val 0 (htH l)).getD j.val zero=_
    rw [path,←actual,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using j.isLt),List.getElem_ofFn]

end ShrincsGolfCandidate.Sparse2928.UpperSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.issued_bytes
