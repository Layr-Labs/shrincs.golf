import ShrincsGolfCandidate.Sparse2928.Proof.SparseHtReplay

namespace ShrincsGolfCandidate.Sparse2928.PublicSign
open ShrincsGolf OracleComp V3.Requests PublicVerify
open _root_.Sparse2928.Digits
set_option maxHeartbeats 600000

def Narrow (x : Label) := x.2.2=0

theorem narrow_reset (x : Label) (hx : Narrow x) : Frames.asWide (node129To128 x)=x := by
  rcases x with ⟨a,b,c⟩; change c=0 at hx;cases hx;rfl

theorem parent_narrow (h : Hash) (kind layer i depth : Nat) (addr : Word) (a b : Label)
    (kind_ok : kind=2 ∨ kind=6 ∨ (kind=5 ∧ layer=0 ∧ depth=0)) :
    Narrow (run h (parent kind layer i depth addr a b)) := by
  simp only [run,parent,evalWithAnswerFn_bind,evalWithAnswerFn_pure,if_pos kind_ok];rfl

theorem merkle_narrow (h : Hash) (kind layer : Nat) (addr : Word) (level n ix : Nat) (tab : Table)
    (ht : kind=2 ∨ kind=6) (source : ∀ i, Narrow (tab i)) :
    let r:=run h (merkle kind layer addr level n ix tab)
    Narrow r.1 ∧ ∀ x∈r.2,Narrow x := by
  induction n generalizing level ix tab with
  | zero => exact ⟨source 0,by simp [run,merkle]⟩
  | succ n ih =>
    let vals := fun j : Fin (2^n) => run h (parent kind layer (2*j.val) level addr (tab (2*j.val)) (tab (2*j.val+1)))
    have ns (i : Nat) : Narrow (extend zero vals i) := by
      unfold extend;split
      · apply parent_narrow;rcases ht with a|b;exact Or.inl a;exact Or.inr (Or.inl b)
      · rfl
    have e:=ih (level+1) (ix/2) (extend zero vals) ns
    simp only [run,merkle,evalWithAnswerFn_bind,evalWithAnswerFn_pure,PublicKeygen.eval_gather,List.mem_cons]
    exact ⟨e.1,fun x hx=>hx.elim (fun eq=>eq ▸ source (ix^^^1)) (fun mem=>e.2 x mem)⟩

theorem ht_auth_narrow (h : Hash) (sk : SecretKey) (l : Fin 4) (addr : Word) (i : Nat)
    (ds : Fin (htL l)→Nat) (bound : i<2^htH l) (j : Nat) :
    Narrow ((run h (htTree sk l i addr ds)).2.getD (htL l+j) zero) := by
  let tab:=leafTable h sk l addr
  have na (k : Nat) : Narrow (tab k) := by unfold tab leafTable extend;split <;> rfl
  have result:=merkle_narrow h 2 l.val addr 0 (htH l) i tab (Or.inl rfl) na
  rw [eval_htTree h sk l addr i ds bound]
  rw [List.getD_append_right _ _ _ _ (by simp),List.length_ofFn,Nat.add_sub_cancel_left]
  let sig:=(run h (merkle 2 l.val addr 0 (htH l) i tab)).2
  change Narrow (sig.getD j zero)
  by_cases small : j<sig.length
  · rw [List.getD_eq_getElem _ _ small]; exact result.2 _ (List.getElem_mem small)
  · rw [List.getD_eq_default _ _ (by omega)]; rfl

theorem top_build (h : Hash) (sk : SecretKey) (n level i : Nat) (tab : Table)
    (source : ∀ k<2^n, tab k=Frames.asWide (Frames.topNode h sk level k)) :
    (run h (merkle 2 3 0 level n i tab)).1=Frames.asWide (Frames.topNode h sk (level+n) 0) := by
  induction n generalizing level i tab with
  | zero => exact source 0 (by decide)
  | succ n ih =>
    let vals := fun j : Fin (2^n) => run h (parent 2 3 (2*j.val) level 0 (tab (2*j.val)) (tab (2*j.val+1)))
    have ns (k : Nat) (hk : k<2^n) : extend zero vals k=Frames.asWide (Frames.topNode h sk (level+1) k) := by
      rw [extend,dif_pos hk]
      unfold vals; simp only [run,parent,ordered,Nat.mul_mod_right,if_true,Nat.mul_div_cancel_left _ (by decide : 0<2),
        evalWithAnswerFn_bind, evalWithAnswerFn_pure,eval_queryH,true_or]
      rw [source (2*k) (by rw [pow_succ];omega),source (2*k+1) (by rw [pow_succ];omega)]
      rfl
    have e:=ih (level+1) (i/2) (extend zero vals) ns
    simp only [run,merkle,evalWithAnswerFn_bind,evalWithAnswerFn_pure,PublicKeygen.eval_gather]
    exact (show _ from e).trans (by rw [show level+1+n=level+(n+1) by omega])

theorem from_wide (x : Node) : node129To128 (Frames.asWide x)=x := by cases x; rfl

theorem top_leaf_eq (h : Hash) (sk : SecretKey) (k : Nat) : leafLabel h sk 3 0 k = Frames.asWide (Frames.topLeaf h sk k) := by
  rfl

theorem top_zero (h : Hash) (sk : SecretKey) (k : Nat) : Frames.topLeaf h sk k=Frames.topNode h sk 0 k := rfl
theorem key_public (h : Hash) (sk : SecretKey) :
    V3.Spec.packNode16 (Frames.topNode h sk 8 0)=run h (PublicKeygen.keygen sk) := (PublicKeygen.eval_keygen h sk).symm
attribute [local irreducible] Frames.topNode Frames.topLeaf Frames.keygenF merkle htTree PublicKeygen.keygen V3.Spec.packNode16
theorem ht_final_pk (h : Hash) (sk : SecretKey) (ix : Nat) (small : ix<256) (ds : Fin (htL 3)→Nat) :
    V3.Spec.packNode16 (node129To128 (run h (htTree sk 3 ix 0 ds)).1) = run h (PublicKeygen.keygen sk) := by
  have lookup (k : Nat) (hk : k < 2^htH (3 : Fin 4)) :
      leafTable h sk 3 0 k=leafLabel h sk 3 0 k := dif_pos hk
  have source (k : Nat) (hk:k<2^8) : leafTable h sk 3 0 k=Frames.asWide (Frames.topNode h sk 0 k) :=
    (lookup k hk).trans ((top_leaf_eq h sk k).trans (congrArg Frames.asWide (top_zero h sk k)))
  have root := top_build h sk 8 0 ix (leafTable h sk 3 0) source
  have tree := congrArg Prod.fst (eval_htTree h sk 3 0 ix ds small)
  have canonical : (run h (htTree sk 3 ix 0 ds)).1=Frames.asWide (Frames.topNode h sk 8 0) := tree.trans root
  exact (congrArg (fun x=>V3.Spec.packNode16 (node129To128 x)) canonical).trans
    ((congrArg V3.Spec.packNode16 (from_wide (Frames.topNode h sk 8 0))).trans (key_public h sk))

end ShrincsGolfCandidate.Sparse2928.PublicSign
