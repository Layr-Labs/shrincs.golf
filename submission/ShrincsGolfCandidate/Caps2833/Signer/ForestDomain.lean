import ShrincsGolfCandidate.Caps2833.Signer.ForestEval

set_option Elab.async false

namespace ShrincsGolfCandidate.Caps2833.Forest.Domain
open ShrincsGolf
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192

abbrev Agree (a b : Hash) := ∀q : Query, q.2.toNat%256≠36 → a q=b q
private theorem bind_id {α β : Type} (x : Id α) (f : α → Id β) : (x >>= f) = f x := rfl
private theorem pure_id {α : Type} (x : α) : (pure x : Id α) = x := rfl

private theorem frameTag (h a b c d e f g : Nat) : (frame h a b c d e f g).2.toNat%256=h%256 := by
  unfold frame;simp only [BitVec.toNat_ofNat];omega

section
variable {a b : Hash} (hb : Agree a b)
include hb

private theorem seed_congr (sk : SecretKey) (msg : Message) : a (seedQuery sk msg) = b (seedQuery sk msg) :=
  hb _ (by rw [seedQuery,frameTag];decide)
private theorem hmsg_congr (salt : Nat) (msg : Message) : a (hmsgQuery salt msg) = b (hmsgQuery salt msg) :=
  hb _ (by rw [hmsgQuery,frameTag];omega)
private theorem private_congr (sk : SecretKey) (pos r i : Nat) :
    a (privateQuery sk pos r i)=b (privateQuery sk pos r i) := hb _ (by rw [privateQuery,frameTag];omega)
private theorem node_congr (pos tag left right : Nat) (top : Bool) (ht : tag%256≠36) :
    a (nodeQuery pos tag left right top)=b (nodeQuery pos tag left right top) := by
  apply hb
  cases top <;> simpa [nodeQuery,frameTag] using ht

private theorem chain_congr (pos tag shift : Nat) (ht : tag%256≠36) (hs : shift=24 ∨ shift=28)
    (start node n : Nat) : chainM (m:=Id) a pos tag shift start node n=chainM (m:=Id) b pos tag shift start node n := by
  induction n generalizing start node with
  | zero=>rfl
  | succ n ih=>
    simp only [chainM,bind_id]
    rw [node_congr hb _ _ _ _ _ (by rcases hs with rfl|rfl <;> omega)]
    apply ih

private theorem open_congr (pos tag shift n node : Nat) (save : Option (Nat×Nat))
    (ht : tag%256≠36) (hs : shift=24 ∨ shift=28) :
    chainOpen (m:=Id) a pos tag shift n node save=chainOpen (m:=Id) b pos tag shift n node save := by
  cases save with
  | none=>simp only [chainOpen,bind_id,pure_id,chain_congr hb pos tag shift ht hs]
  | some p=>rcases p with ⟨x,y⟩;simp only [chainOpen,bind_id,pure_id,chain_congr hb pos tag shift ht hs]

private theorem guard_congr (sk : SecretKey) (d : Decoded) (r : Fin 12) :
    guardTape (m:=Id) a sk d r=guardTape (m:=Id) b sk d r := by
  simp only [guardTape,bind_id,pure_id,Evaluation.id_fold,private_congr hb]

private theorem tree_congr (d : Decoded) (r : Fin 12) (ow : Nat) (next guards : Array Nat) (n i : Nat) :
    treeM (m:=Id) a d r ow next guards n i=treeM (m:=Id) b d r ow next guards n i := by
  induction n generalizing i with
  | zero => simp (disch := first | decide | omega) only [treeM,bind_id,pure_id,open_congr hb,node_congr hb]
  | succ n ih => simp (disch := first | decide | omega) only [treeM,bind_id,pure_id,ih,open_congr hb,node_congr hb]

private theorem signrow_congr (sk : SecretKey) (d : Decoded) (s : Array Nat×Saved) (r : Fin 12) :
    signRow (m:=Id) a sk d s r=signRow (m:=Id) b sk d s r := by
  simp only [signRow,bind_id,pure_id,Evaluation.id_fold,guard_congr hb,tree_congr hb]

private theorem top_congr (d : Decoded) (j : Nat) (vals : Array Nat) (s : Saved) (n : Nat) :
    topBuild (m:=Id) a d j vals s n=topBuild (m:=Id) b d j vals s n := by
  induction n generalizing j vals s with
  | zero=>rfl
  | succ n ih=>simp (disch := omega) only [topBuild,bind_id,pure_id,Evaluation.id_fold,node_congr hb,ih]

private theorem salt_congr (msg : Message) (initial j n : Nat) :
    seekSalt (m:=Id) a msg initial j n=seekSalt (m:=Id) b msg initial j n := by
  induction n generalizing j with
  | zero=>rfl
  | succ n ih=>simp only [seekSalt,bind_id,hmsg_congr hb,ih]

theorem sign_congr (sk : SecretKey) (msg : Message) : sign a sk msg=sign b sk msg := by
  simp only [sign,signWith,bind_id,pure_id,seed_congr hb,salt_congr hb]
  cases seekSalt (m:=Id) b msg (initialSalt (b (seedQuery sk msg))) 0 (2^25) with
  | none=>rfl
  | some v=>
    rcases v with ⟨salt,n,d⟩
    have f : signRow (m:=Id) a sk d=signRow (m:=Id) b sk d := funext (fun z=>funext (signrow_congr hb sk d z))
    simp only [Evaluation.id_fold,f,top_congr hb]

private theorem row_congr (d : Decoded) (o : Nat→Nat) (cur : Nat) (r : Fin 12) :
    rowM (m:=Id) a d o cur r=rowM (m:=Id) b d o cur r := by
  simp (disch := first | decide | omega) only [rowM,Evaluation.id_fold,bind_id,pure_id,chain_congr hb,node_congr hb]

private theorem finish_congr (d : Decoded) (o : Nat→Nat) (j limit cur n : Nat) :
    finishM (m:=Id) a d o j limit cur n=finishM (m:=Id) b d o j limit cur n := by
  induction n generalizing j cur with
  | zero => rfl
  | succ n ih => simp (disch := omega) only [finishM,bind_id,pure_id,node_congr hb,ih]

theorem verify_congr (d : Decoded) (op : Fin (52+d.route.toNat)→Nat) : verify a d op=verify b d op := by
  have f : rowM (m:=Id) a d (openAt op)=rowM (m:=Id) b d (openAt op) := funext (fun z=>funext (row_congr hb d _ z))
  simp only [verify,verifyWith,bind_id,Evaluation.id_fold,f,finish_congr hb]

end
#print axioms sign_congr
#print axioms verify_congr
end ShrincsGolfCandidate.Caps2833.Forest.Domain
