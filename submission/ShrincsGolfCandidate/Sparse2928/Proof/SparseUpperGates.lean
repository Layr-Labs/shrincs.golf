import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperRisk

namespace ShrincsGolfCandidate.Sparse2928.UpperSecurity
open ShrincsGolf V3.Requests V3.SparseBlindGame
open _root_.Sparse2928.Digits
set_option maxHeartbeats 800000

inductive Gate where
  | step (l : Fin 4) (t : Word) (i : Fin 4096) (j : Fin 32) (k : Fin 128) (x : Node129)
  | leaf (l : Fin 4) (t : Word) (i : Fin 4096) (tips : Fin (htL l)→Node129)
  | branch (l : Fin 4) (t : Word) (p : Fin 2048) (h : Fin 32) (valid : h.val<htH l) (a b : Node)

def Gate.query : Gate → Query
  | .step l t i j k x => Frames.stepRequest 0 l i j k t x
  | .leaf l t i tips => Frames.leafRequest l i t tips
  | .branch l t p h _ a b => Frames.pairRequest 2 l p h t (Frames.asWide a) (Frames.asWide b)

def Gate.frame : Gate → Frame Site
  | .step l t i j k x => chainFrame l t i j k x
  | .leaf l t i tips => leafFrame l t i tips
  | .branch l t p h _ a b => merkleFrame l t p h (Frames.asWide a) (Frames.asWide b)

theorem Gate.output (g : Gate) : decodeSite g.query = some g.frame.site := by
  cases g with
  | step => exact step_site ..
  | leaf => exact leaf_site ..
  | branch l t p h _ a b => exact branch_site l t ⟨p.val,by omega⟩ h _ _

theorem Gate.ready {seen : V3.BlindCore.Record Site} {history : List Issued}
    (sync : Synchronized seen history) (g : Gate) : BindingReady g.query seen g.frame := by
  cases g with
  | step l t i j k x => exact ready_chain seen l t i j k x
  | leaf l t i x => exact ready_leaf seen history sync l t i x
  | branch l t p h valid a b => exact ready_merkle seen history sync l t p h valid _ _

def readWord (q : Query) (i : Nat) : Word := q.2.extractLsb' (64*i) 64

theorem block_read (a b c d e f g h : Word) (i : Fin 8) :
    readWord (qBlock1 a b c d e f g h) i.val = ![a,b,c,d,e,f,g,h] i := by
  simpa only [readWord,qBlock1,unpackWord] using unpackWord_packWords ![a,b,c,d,e,f,g,h] i

private theorem top_unique (l : BitVec 40) (x y : BitVec 1)
    (e : Frames.header l (topBit64 x)=Frames.header l (topBit64 y)) : x=y := by
  have eq := congrArg (fun w : Word=>w.extractLsb' 40 24) e
  simp only [Frames.header,BitVec.extractLsb'_append_eq_left] at eq
  apply BitVec.eq_of_toNat_eq
  have v := congrArg BitVec.toNat eq
  simp only [BitVec.extractLsb'_toNat,topBit64_toNat,Nat.shiftRight_zero] at v
  have hx:=x.isLt;have hy:=y.isLt
  omega

theorem step_injective (l : Fin 4) (t : Word) (i : Fin 4096) (j : Fin 32) (k : Fin 128) :
    Function.Injective (Frames.stepRequest 0 l i j k t) := by
  intro x y e
  have get (n : Fin 8) := congrArg (fun q=>readWord q n.val) e
  have a:=get 2;have b:=get 3
  simp only [Frames.stepRequest,block_read] at a b
  have z:=congrArg word0Of e
  simp only [Frames.stepRequest,word0Of_qBlock1] at z
  exact Prod.ext a (Prod.ext b (top_unique _ _ _ z))

theorem pair_injective (l : Fin 4) (t : Word) (p : Fin 2048) (h : Fin 32) (a b c d : Node)
    (eq : Frames.pairRequest 2 l p h t (Frames.asWide a) (Frames.asWide b)=
      Frames.pairRequest 2 l p h t (Frames.asWide c) (Frames.asWide d)) : a=c ∧ b=d := by
  have get (n : Fin 8) := congrArg (fun q=>readWord q n.val) eq
  have ha:=get 2;have hb:=get 3;have hc:=get 4;have hd:=get 5
  simp only [Frames.pairRequest,block_read] at ha hb hc hd
  exact ⟨Prod.ext ha hb,Prod.ext hc hd⟩

private theorem mk_site (l : Fin 4) (t : Word) (i : Fin 4096) (n : Nat) (h : n≤22)
    (x y : Fin n → Node129) (e : Frames.leafRequest l i t x=Frames.leafRequest l i t y) : x=y :=
  Frames.leafRequest_injective h l i t e

theorem query_injective : Function.Injective Gate.query := by
  intro a rhs eq
  have tags : some a.frame.site=some rhs.frame.site := a.output.symm.trans ((congrArg decodeSite eq).trans rhs.output)
  cases a with
  | step l t i j k x =>
    cases rhs with
    | step l' t' i' j' k' y =>
      change some (Site.link l t i j k)=some (Site.link l' t' i' j' k') at tags
      simp only [Option.some.injEq,Site.link.injEq] at tags
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩:=tags
      rw [step_injective _ _ _ _ _ eq]
    | leaf | branch => cases tags
  | leaf l t i x =>
    cases rhs with
    | step | branch => cases tags
    | leaf l' t' i' y =>
      change some (Site.leaf l t i)=some (Site.leaf l' t' i') at tags
      simp only [Option.some.injEq,Site.leaf.injEq] at tags
      obtain ⟨rfl,rfl,rfl⟩:=tags
      have bound := htL_le_22 l
      rw [mk_site _ _ _ _ bound x y eq]
  | branch l t p h valid a b =>
    cases rhs with
    | step | leaf => cases tags
    | branch l' t' p' h' valid' c d =>
      change some (Site.branch l t ⟨p.val,by omega⟩ h)=
        some (Site.branch l' t' ⟨p'.val,by omega⟩ h') at tags
      simp only [Option.some.injEq,Site.branch.injEq] at tags
      obtain ⟨rfl,rfl,ix,rfl⟩:=tags
      have e : p=p' := Fin.ext (congrArg (fun z : Fin 4096 => z.val) ix)
      subst p'
      obtain ⟨rfl,rfl⟩:=pair_injective l t p h a b c d eq
      rfl

noncomputable def decode (q : Query) : Option (Frame Site) := by
  classical
  exact if hit : ∃ g : Gate, g.query=q then some hit.choose.frame else none

theorem decode_gate (g : Gate) : decode g.query=some g.frame := by
  classical
  have hit : ∃ f : Gate, f.query=g.query := ⟨g,rfl⟩
  simp only [decode,dif_pos hit]
  exact congrArg (fun f : Gate => some f.frame) (query_injective hit.choose_spec)

theorem decode_ready {q : Query} {f : Frame Site} (yes : decode q=some f)
    {seen : V3.BlindCore.Record Site} {history : List Issued} (sync : Synchronized seen history) :
    BindingReady q seen f := by
  classical
  unfold decode at yes
  split at yes
  · rename_i hit
    have eq:=hit.choose_spec
    have ef:=Option.some.inj yes
    rw [←eq,←ef]
    exact hit.choose.ready sync
  · cases yes

end ShrincsGolfCandidate.Sparse2928.UpperSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.decode_ready
