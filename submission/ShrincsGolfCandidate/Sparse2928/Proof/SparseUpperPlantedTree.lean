import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperPlantedValues

namespace ShrincsGolfCandidate.Sparse2928.UpperSecurity
open ShrincsGolf OracleComp OracleSpec V3.Requests V3.SparseBlindGame V3.SecCodec PublicVerify PublicSign
open _root_.Sparse2928.Digits
set_option maxHeartbeats 850000
set_option maxRecDepth 8500

def atNode (w : V3.SecPlanting.Words Site) (l : Fin 4) (t : Word) (i lev : Nat) : Node129 :=
  Frames.asWide (loNode (w (nodePos l t i lev)))

theorem chain_zero (l : Fin 4) (t : Word) (i : Fin 4096) (j : Fin 32) :
    chainPos l t i j 0=.seed l t i j := by simp [chainPos,chainAt]

theorem chain_prefix (w : V3.SecPlanting.Words Site) (base : Hash) (sk : SecretKey) (l : Fin 4)
    (t : Word) (i : Fin 4096) (j : Fin (htL l)) (small : i.val<2^htH l) (n : Nat) (bound : n≤htW l-1) :
    let key:=Frames.seed sk
    let h:=plantRef key w base
    (fullLabel (Frames.walk h 0 l i j.val t 0 (loNode129 (h (Frames.seedRequest key 0 l i j.val t))) n)).Matches
      (lowTable w (chainPos l t i (lane l j) n)) := by
  let key:=Frames.seed sk
  let h:=plantRef key w base
  let x:=loNode129 (h (Frames.seedRequest key 0 l i j.val t))
  have seed : (fullLabel x).Matches (lowTable w (chainPos l t i (lane l j) 0)) := by
    rw [chain_zero]
    unfold x h
    rw [planted_seed key w base l t i j small];exact wide_answer _
  have gates (a : Gate) (ok : a.admissible) (m : a.frame.Matches (lowTable w)) : h a.query=w a.frame.site :=
    plant_at key w base (.gate a) ok m
  simpa only [Nat.zero_add] using planted_walk w h gates l t i j small 0 n x (by simpa only [Nat.zero_add] using bound) seed

theorem honest_leaf_planted (w : V3.SecPlanting.Words Site) (base : Hash) (sk : SecretKey) (l : Fin 4)
    (t : Word) (i : Fin 4096) (small : i.val<2^htH l) :
    leafLabel (plantRef (Frames.seed sk) w base) sk l t i=atNode w l t i 0 := by
  let key:=Frames.seed sk
  let h:=plantRef key w base
  let tips:=chainRoot h sk l t i
  let a:=Gate.leaf l t i tips
  have matched : a.frame.Matches (lowTable w) := by
    intro p m
    obtain ⟨j,rfl⟩:=List.mem_ofFn.mp m
    have tip:=chain_prefix w base sk l t i j small (htW l-1) le_rfl
    change (fullLabel (tips j)).Matches (lowTable w (chainPos l t i (lane l j) (htW l-1))) at tip
    rwa [chainPos_tip] at tip
  have eq:=plant_at key w base (.gate a) small matched
  have sz:nodePos l t i 0=.leaf l t i:=by rw [nodePos_small _ _ _ _ i.isLt (by decide)];simp [merkleAt]
  change Frames.asWide (loNode (h a.query))=_
  unfold atNode;rw [sz]
  exact congrArg (fun y=>Frames.asWide (loNode y)) eq

theorem parent_planted (w : V3.SecPlanting.Words Site) (base : Hash) (key : Node) (l : Fin 4)
    (t : Word) (lev p : Nat) (below : lev<htH l) (small : p<2^(htH l-(lev+1)))
    (ix : 2*p+1<4096) :
    run (plantRef key w base) (parent 2 l (2*p) lev t (atNode w l t (2*p) lev) (atNode w l t (2*p+1) lev)) =
      atNode w l t p (lev+1) := by
  let pi : Fin 2048:=⟨p,by omega⟩
  have hc:=(show ∀ l : Fin 4,htH l<32 by decide) l
  let v : Fin 32:=⟨lev,by omega⟩
  let left:=w (nodePos l t (2*p) lev)
  let right:=w (nodePos l t (2*p+1) lev)
  let a:=Gate.branch l t pi v below (loNode left) (loNode right)
  have el:nodePos l t (2*p) lev=merkleAt l t (leftIx pi) v:=nodePos_small _ _ _ _ (by omega) v.isLt
  have er:nodePos l t (2*p+1) lev=merkleAt l t (rightIx pi) v:=nodePos_small _ _ _ _ ix v.isLt
  have matched : a.frame.Matches (lowTable w):=by
    intro x m
    change x∈[_,_] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · change (siblingLabel (Frames.asWide (loNode left))).Matches (lowTable w (merkleAt l t (leftIx pi) v))
      rw [←el];exact low_answer left
    · change (siblingLabel (Frames.asWide (loNode right))).Matches (lowTable w (merkleAt l t (rightIx pi) v))
      rw [←er];exact low_answer right
  have eq:=plant_at key w base (.gate a) small matched
  rw [pair_eval]
  have shape : pairQuery l t (2*p) lev (atNode w l t (2*p) lev) (atNode w l t (2*p+1) lev)=a.query := by
    simp only [pairQuery,ordered,Nat.mul_mod_right,if_true,Nat.mul_div_cancel_left _ (by decide : 0<2)]
    rfl
  rw [shape]
  change Frames.asWide (loNode (plantRef key w base a.query))=Frames.asWide (loNode (w (nodePos l t p (lev+1))))
  rw [nodePos_succ _ _ _ _ (by omega) (by omega)]
  exact congrArg (fun y=>Frames.asWide (loNode y)) eq

theorem merkle_planted (w : V3.SecPlanting.Words Site) (base : Hash) (key : Node) (l : Fin 4)
    (t : Word) (n lev i : Nat) (xs : Table) (height : lev+n=htH l)
    (matched : ∀ j<2^n,xs j=atNode w l t j lev) :
    (run (plantRef key w base) (merkle 2 l t lev n i xs)).1=atNode w l t 0 (htH l) := by
  induction n generalizing lev i xs with
  | zero=>exact (matched 0 (by decide)).trans (congrArg (atNode w l t 0) height)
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
    exact ih (lev+1) (i/2) (extend zero vals) kheight source

theorem tree_planted (w : V3.SecPlanting.Words Site) (base : Hash) (sk : SecretKey) (l : Fin 4)
    (t : Word) (i : Nat) (d : Fin (htL l)→Nat) (bound : i<2^htH l) :
    (run (plantRef (Frames.seed sk) w base) (htTree sk l i t d)).1=atNode w l t 0 (htH l) := by
  let h:=plantRef (Frames.seed sk) w base
  have source (j : Nat) (sj:j<2^htH l) : leafTable h sk l t j=atNode w l t j 0 :=
    (show leafTable h sk l t j=leafLabel h sk l t j from dif_pos sj).trans
      (honest_leaf_planted w base sk l t ⟨j,sj.trans_le (stepBound l).2.2⟩ sj)
  have root:=merkle_planted w base (Frames.seed sk) l t (htH l) 0 i _ (Nat.zero_add _) source
  exact (congrArg Prod.fst (eval_htTree h sk l t i d bound)).trans root

end ShrincsGolfCandidate.Sparse2928.UpperSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.tree_planted
