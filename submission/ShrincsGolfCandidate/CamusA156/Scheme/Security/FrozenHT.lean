-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Security.HardPath
import ShrincsGolfCandidate.CamusA156.Scheme.Security.FtsFrozen
import ShrincsGolfCandidate.CamusA156.Scheme.Security.EarlyFalling
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.C4DigestRate
import ShrincsGolfCandidate.CamusA156.Scheme.Security.PolySigner
import ShrincsGolfCandidate.CamusA156.Scheme.Security.UsableFlow
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
section
namespace A156.Frozen.HT
open A156.Flow A156.Sampling A156.Trace A156.Paid A156.Window
theorem entry_chunk {A : Type} (bs : List (List A)) (n : Nat) (z : A)
    (lengths : ∀ b ∈ bs,b.length=4) :
    bs.flatten.getD n z=(bs.getD (n/4) []).getD (n%4) z:=by
  induction bs generalizing n with
  | nil=>simp [List.getD]
  | cons b bs ih =>
    have len:=lengths b List.mem_cons_self
    rw [List.flatten_cons]
    by_cases h : n < 4
    · rw [List.getD_eq_getElem?_getD,List.getElem?_append_left (by omega),
        Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h,List.getD_cons_zero,List.getD_eq_getElem?_getD]
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),len,
      ←List.getD_eq_getElem?_getD,ih _ (fun a m=>lengths a (List.mem_cons_of_mem _ m))]
    rw [show n/4=(n-4)/4+1 by omega,List.getD_cons_succ,show (n-4)%4=n%4 by omega]
theorem lf_lt (p : Position) (l : Layer) : leafAt p l < N l.val:=by
 rcases four_layers l with rfl|rfl|rfl|rfl
 · exact p.f0.isLt
 · exact p.f1.isLt
 · exact p.f2.isLt
 · exact p.f3.isLt
theorem opposite (i : Nat) : (i^^^1)/2=i/2∧((i^^^1)%2=1 ↔ ¬ i%2=1):=by
 rw [Nat.xor_div_two]
 simp
theorem neighbor_index (p : Position) (l : Layer) :
   atLeaf l.val (shorten l.val (leafAt p l)) (leafIndex l.val (leafAt p l) ^^^ 1) =
     (leafAt p l ^^^ 1):=by
 have e:=even_depth l
 obtain ⟨a,b⟩:=opposite (leafAt p l)
 obtain ⟨c,d⟩:=opposite (deep l.val/2 + (leafAt p l-deep l.val))
 unfold atLeaf shorten leafIndex
 split
 · simp; omega
 simp
theorem xor_lt (l : Layer) (lf : Nat) (bound : lf < N l.val) : lf^^^1 < N l.val:=by
 have:=complete_groups l
 have:=(opposite lf).1
 omega
theorem batch_get {A : Type} (h : World) (l : Layer) (job : Nat→ CoreJob (List A))
    (len : ∀ g,(eval h (job g)).length=4)
    (lf : Nat) (bound : lf < N l.val) (z : A) :
    ((eval h (many job (N l.val/4) 0)).flatten.getD lf z) =
      (eval h (job (lf/4))).getD (lf%4) z:=by
  have ok : lf/4 < N l.val/4:=by have:=complete_groups l; omega
  rw [eval_many,entry_chunk,range_entry _ _ _ _ ok,Nat.zero_add]
  intro bs mem
  obtain ⟨g,_,rfl⟩:=List.mem_map.mp mem
  exact len g
def coefficient (h : World) (seed : Key) (l : Layer) (t lf : Nat) :=
 eval h (coeffs seed l t (lf/4))
attribute [local irreducible] fullLeaf coeffs
theorem canonical_at (h : World) (seed : Key) (l : Layer) (t lf : Nat)
   (bound : lf < N l.val) :
   (eval h (canon seed l t)).getD lf 0 =
     (eval h (fullLeaf l t lf (coefficient h seed l t lf))).node:=by
 have len (g : Nat) : (eval h (fullGroup seed l t g)).length=4:=by
   simp only [fullGroup,eval_bind,eval_many,List.length_map,List.length_range']
 rw [canon,eval_bind,eval_pure,batch_get h l _ len lf bound]
 rw [fullGroup,eval_bind,eval_many,range_entry _ _ _ _ (show lf%4 < 4 by omega),Nat.zero_add,
   Nat.div_add_mod,eval_bind,eval_pure,coefficient]
theorem first_eq (h : World) (seed : Key) (p : Position) (l : Layer) :
  neighbor l.val (leafAt p l) (eval h (canon seed l (treeAt p l))) =
   (eval h (sibling seed l (treeAt p l) (leafAt p l))).node:=by
 have shift : (leafAt p l^^^1)/4=leafAt p l/4:=by have:=(opposite (leafAt p l)).1; omega
 rw [neighbor,neighbor_index,canonical_at h _ _ _ _ (xor_lt l _ (lf_lt p l)),coefficient,shift,
  sibling,eval_bind,eval_bind,eval_pure]
theorem active_row (h : World) (seed : Key) (p : Position) (l : Layer) :
  let lf:=leafAt p l
  let t:=treeAt p l
  let pre:=eval h (sibling seed l t lf)
  (eval h (rows seed l t pre)).getD lf default =
   row h p l (coefficient h seed l t lf):=by
 let lf:=leafAt p l
 let t:=treeAt p l
 let pre:=eval h (sibling seed l t lf)
 have len (g : Nat) : (eval h (group seed l t g pre)).length=4:=by
  simp only [group,eval_bind,eval_many,List.length_map,List.length_range']
 change (eval h (rows seed l t pre)).getD lf default=_
 have preIndex : pre.lf=lf^^^1:=by simp only [pre,sibling,eval_bind,eval_pure]
 have preCoeff : pre.coeff=coefficient h seed l t lf:=by
  simp only [pre,sibling,eval_bind,eval_pure,coefficient]
 have same : pre.lf/4=lf/4:=by rw [preIndex]; have:=(opposite lf).1; omega
 have ne : pre.lf ≠ lf:=by rw [preIndex]; have:=(opposite lf).2; omega
 rw [rows,eval_bind,eval_pure,batch_get h l _ len lf (lf_lt p l)]
 rw [group,if_pos same,eval_bind,eval_pure,eval_many,
  range_entry _ _ _ _ (show lf%4 < 4 by omega),Nat.zero_add,Nat.div_add_mod,if_neg ne,preCoeff]
 rfl
theorem first_small (h : World) (seed : Key) (p : Position) (l : Layer) :
  (neighbor l.val (leafAt p l) (eval h (canon seed l (treeAt p l)))).toNat <
   176*2^120:=by
 rw [first_eq,sibling,eval_bind,eval_bind,eval_pure]
 simp only [fullLeaf,eval_bind,eval_pure]
 exact Fts.project_lt 120 (by decide) _
end A156.Frozen.HT
end
section
namespace A156.Frozen
open A156.Flow A156.Window A156.Sampling
open A156.Fts (uLog ValidOwnerPick ValidOwnerVT)
theorem owner_join (p : Position) (k d i : Nat)
   (hk : k+1+d=uLog p) (hi : i < 2^d) :
   ∃ n,shape 4 (2^uLog p) (k+1) d i =
     .join (Route156.matched (f1 p) (f3 p) k) n
      (shape 4 (2^uLog p) k (d+1) (2*i))
      (shape 4 (2^uLog p) k (d+1) (2*i+1)):=by
 have m:=Fts.ownerShape_matched_eq p k d i hk hi
 dsimp only at m
 rw [shape] at m ⊢
 split
 · rename_i e
   rw [if_pos e] at m
   exact False.elim m
 · rename_i e
   rw [if_neg e] at m
   dsimp only at m
   rw [m]
   exact ⟨_,rfl⟩
theorem owner_live {h : World} {p : Position} {tops : List Pair}
    {k d i : Nat} {w : VT} (hk : k+d=uLog p) (hi : i < 2^d)
    (ok : ValidVT h (ownerCtx (positionWord p) tops) (shape 4 (2^uLog p) k d i) k i w) :
    ValidOwnerVT h p tops k i w:=by
  induction k generalizing d i w with
  | zero =>
    rw [shape] at ok
    cases ok with
    | low nonce value =>
      rw [value]
      exact .low nonce
  | succ k ih =>
    obtain ⟨cap,e⟩:=owner_join p k d i hk hi
    rw [e] at ok
    cases ok with
    | up left right same value =>
      rw [value]
      exact .up (ih (d:=d+1) (by omega) (by rw [Nat.pow_succ]; omega) left)
        (ih (d:=d+1) (by omega) (by rw [Nat.pow_succ]; omega) right) same
theorem owner_pick {h : World} {p : Position} {tops : List Pair} {pick : Pick}
    (ok : ValidPick h (ownerCtx (positionWord p) tops) (ownerShape (ownerLog p)) (ownerLog p) 0 pick) :
    ValidOwnerPick h p tops pick:=by
  rw [← Fts.uLog_eq_frozen_ownerLog,ownerShape] at ok
  have hu:=Fts.uLog_bounds p
  let k:=uLog p-1
  have high : k+1=uLog p:=by unfold k; omega
  obtain ⟨n,e⟩:=owner_join p k 0 0 (by omega) (by decide)
  rw [high] at e
  rw [e,ValidPick] at ok
  exact ⟨owner_live (d:=1) (by omega) (by decide) ok.1,
    owner_live (d:=1) (by omega) (by decide) ok.2.1,ok.2.2⟩
end A156.Frozen
end
section
namespace A156.Fts
open A156.Flow A156.Sampling A156.Window
open A156.Frozen (VT Pick Forest Selected)
private theorem zero_lt120 : (0 : Node).toNat < 176 * 2 ^ 120:=by
 decide +kernel
theorem validOwnerVT_path_bounds {h : World} {p : Position} {tops : List Pair}
    {k idx : Nat} {t : VT} (ht : ValidOwnerVT h p tops k idx t) (o : Nat) :
    let res:=t.path (A156.Frozen.route k o)
    res.1.length=k ∧
    res.2 < A156.Frozen.R 4 ∧
    (∀ j,(res.1.getD j 0).toNat < 176 * 2 ^ 120):=by
  induction ht with
  | @low i n hn =>
    refine ⟨rfl,hn,fun j => ?_⟩
    change (([] : List Node).getD j 0).toNat < 176 * 2 ^ 120
    rw [List.getD_eq_getElem?_getD,List.getElem?_nil,Option.getD_none]
    exact zero_lt120
  | @up k i l r hl hr _ ihl ihr =>
    dsimp only at ihl ihr ⊢
    rw [A156.Frozen.HT.route_head o k,VT.path]
    cases hb : o.testBit k with
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      refine ⟨by rw [List.length_append,List.length_singleton,ihl.1],ihl.2.1,fun j => ?_⟩
      by_cases hjk : j < k
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
          ← List.getD_eq_getElem?_getD]
        exact ihl.2.2 j
      · by_cases heq : j=k
        · subst heq
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), ihl.1,
            Nat.sub_self,List.getElem?_cons_zero,Option.getD_some]
          exact validOwnerVT_lt hr
        · have hge : ((l.path (A156.Frozen.route k o)).1 ++ [r.val]).length ≤ j:=by
            rw [List.length_append,List.length_singleton,ihl.1]
            omega
          rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none hge,Option.getD_none]
          exact zero_lt120
    | true =>
      simp only [ite_true]
      refine ⟨by rw [List.length_append,List.length_singleton,ihr.1],ihr.2.1,fun j => ?_⟩
      by_cases hjk : j < k
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
          ← List.getD_eq_getElem?_getD]
        exact ihr.2.2 j
      · by_cases heq : j=k
        · subst heq
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), ihr.1,
            Nat.sub_self,List.getElem?_cons_zero,Option.getD_some]
          exact validOwnerVT_lt hl
        · have hge : ((r.path (A156.Frozen.route k o)).1 ++ [l.val]).length ≤ j:=by
            rw [List.length_append,List.length_singleton,ihr.1]
            omega
          rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none hge,Option.getD_none]
          exact zero_lt120
theorem ownerPick_openPair_bounds {h : World} {p : Position} {tops : List Pair} {pick : Pick}
    (hpick : ValidOwnerPick h p tops pick) (o : Nat) :
    let opening:=A156.Frozen.openPair pick (A156.Frozen.route (A156.Frozen.ownerLog p) o)
    opening.1.length=uLog p ∧
    opening.2 < A156.Frozen.R 4 ∧
    (∀ j,(opening.1.getD j 0).toNat < 176 * 2 ^ 120):=by
  have hu:=uLog_bounds p
  let kTop:=uLog p - 1
  have huEq : uLog p=kTop + 1:=by omega
  have hL:=validOwnerVT_path_bounds hpick.left o
  have hR:=validOwnerVT_path_bounds hpick.right o
  dsimp only at hL hR ⊢
  rw [← uLog_eq_frozen_ownerLog p,huEq,A156.Frozen.HT.route_head o kTop,A156.Frozen.openPair]
  cases hb : o.testBit kTop with
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    refine ⟨by rw [List.length_append,List.length_singleton,hL.1],hL.2.1,fun j => ?_⟩
    by_cases hjk : j < kTop
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hL.1]; omega),
        ← List.getD_eq_getElem?_getD]
      exact hL.2.2 j
    · by_cases heq : j=kTop
      · subst heq
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hL.1]; omega), hL.1,
          Nat.sub_self,List.getElem?_cons_zero,Option.getD_some]
        exact validOwnerVT_lt hpick.right
      · have hge : ((pick.1.path (A156.Frozen.route kTop o)).1 ++ [pick.2.val]).length ≤ j:=by
          rw [List.length_append,List.length_singleton,hL.1]
          omega
        rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none hge,Option.getD_none]
        exact zero_lt120
  | true =>
    simp only [ite_true]
    refine ⟨by rw [List.length_append,List.length_singleton,hR.1],hR.2.1,fun j => ?_⟩
    by_cases hjk : j < kTop
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hR.1]; omega),
        ← List.getD_eq_getElem?_getD]
      exact hR.2.2 j
    · by_cases heq : j=kTop
      · subst heq
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hR.1]; omega), hR.1,
          Nat.sub_self,List.getElem?_cons_zero,Option.getD_some]
        exact validOwnerVT_lt hpick.left
      · have hge : ((pick.2.path (A156.Frozen.route kTop o)).1 ++ [pick.1.val]).length ≤ j:=by
          rw [List.length_append,List.length_singleton,hR.1]
          omega
        rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none hge,Option.getD_none]
        exact zero_lt120
theorem validPick_openPair_bounds {h : World} {p : Position} {tops : List Pair} {pick : Pick}
    (ok : A156.Frozen.ValidPick h (A156.Frozen.ownerCtx (positionWord p) tops)
      (A156.Frozen.ownerShape (A156.Frozen.ownerLog p)) (A156.Frozen.ownerLog p) 0 pick)
    (o : Nat) :
    let opening:=A156.Frozen.openPair pick (A156.Frozen.route (A156.Frozen.ownerLog p) o)
    opening.1.length=uLog p ∧
    opening.2 < A156.Frozen.R 4 ∧
    (∀ j,(opening.1.getD j 0).toNat < 176 * 2 ^ 120) :=
  ownerPick_openPair_bounds (A156.Frozen.owner_pick ok) o
theorem owner_opening_bounds {h : World} {d : Draw} {tops : List Pair} {x : Selected}
    (ok : A156.Frozen.ValidPick h (A156.Frozen.ownerCtx (positionWord d.pos) tops)
      (A156.Frozen.ownerShape (A156.Frozen.ownerLog d.pos)) (A156.Frozen.ownerLog d.pos) 0 x.pick) :
    let op:=A156.Frozen.ownerOpening d x
    op.chains.length=45 ∧
    op.siblings.length=uLog d.pos ∧
    op.nonce < A156.Frozen.R 4 ∧
    (∀ j,(op.siblings.getD j 0).toNat < 176 * 2 ^ 120):=by
  have hb:=validPick_openPair_bounds ok d.owner.val
  dsimp only at hb ⊢
  unfold A156.Frozen.ownerOpening
  exact ⟨A156.Frozen.fts_count d _,hb.1,hb.2.1,hb.2.2⟩
end A156.Fts
end
section
namespace A156.Fts
open A156.Flow A156.Sampling A156.Window A156.Paid A156.Trace
open A156.Codec (CodecValue)
open A156.Frozen (Pick Forest Selected Opening Openings Row)
theorem wire_header_chain (o : Openings) (hlen : o.fts.chains.length=45)
  {i : Nat} (hi : i < 45) :
  Frozen.Wire.chainNode o i=o.fts.chains.getD i 0:=by
 simp only [Frozen.Wire.chainNode,A156.Frozen.joinedChains,List.getD_eq_getElem?_getD,
  List.getElem?_append_left (by omega : i < o.fts.chains.length)]
theorem wire_read_owner_chain (r : Salt) (d : Draw) (o : Openings)
  (hlen : o.fts.chains.length=45) {i : Nat} (hi : i < 45)
  (bound : (o.fts.chains.getD i 0).toNat < 176 * 2 ^ 121) :
  chainAt (Frozen.Wire.value r d o) i=o.fts.chains.getD i 0:=by
 have he:=wire_header_chain o hlen hi
 rw [← he] at bound ⊢
 exact Frozen.Wire.chainAt r d o (by omega) bound
theorem wire_header_path (o : Openings) {n : Nat} (hlen : o.fts.siblings.length=n)
    {j : Nat} (hj : j < n) :
    Frozen.Wire.pathNode o j=o.fts.siblings.getD j 0 :=
  Frozen.Wire.in_head o.fts.siblings (Frozen.Wire.tail o) (by omega)
theorem ownerOpening_eq_of_fields (d : Draw) (x : Selected) (f : Forest) (pick : Pick)
  (hbasis : x.basis = .fts f) (hpick : x.pick=pick) :
  A156.Frozen.ownerOpening d x=A156.Frozen.ownerOpening d ⟨.fts f,pick,0⟩:=by
 cases x with
 | mk b p rk =>
  dsimp only at hbasis hpick
  subst hbasis hpick
  rfl
theorem wire_honestFtsPack (h : World) (seed : Key) (r : Salt) (d : Draw)
   (pick : Pick) (rank : Nat) (o : Openings)
   (hfts : o.fts=A156.Frozen.ownerOpening d
     ⟨.fts (A156.Frozen.eval h (A156.Frozen.forest seed d.pos)),pick,rank⟩)
   (ok : A156.Frozen.ValidPick h
     (A156.Frozen.ownerCtx (positionWord d.pos)
       (A156.Frozen.ownerPairs (A156.Frozen.eval h (A156.Frozen.forest seed d.pos))))
     (A156.Frozen.ownerShape (A156.Frozen.ownerLog d.pos))
     (A156.Frozen.ownerLog d.pos) 0 pick) :
   HonestFtsPack d (A156.Frozen.eval h (A156.Frozen.forest seed d.pos)) pick (Frozen.Wire.value r d o):=by
 have hb:=validPick_openPair_bounds ok d.owner.val
 have hu:=uLog_bounds d.pos
 have hch_len : o.fts.chains.length=45:=by
   rw [hfts,A156.Frozen.ownerOpening]
   exact A156.Frozen.fts_count d _
 have hsib_len : o.fts.siblings.length=uLog d.pos:=by
   rw [hfts,A156.Frozen.ownerOpening]
   exact hb.1
 refine ⟨?_,?_,?_⟩
 · intro i
   have hc:=wire_read_owner_chain r d o hch_len i.isLt (by
     rw [hfts,A156.Frozen.ownerOpening]
     exact forest_ftsChains_lt h seed d i.val)
   rw [chainAt,dif_pos (by omega : i.val < 131)] at hc
   rw [hc,hfts]
   rfl
 · have hn:=Frozen.Wire.owner_nonce r d o (by
     rw [hfts,A156.Frozen.ownerOpening]
     exact hb.2.1)
   rw [hn,hfts]
   rfl
 · intro k hk
   have hpath : Frozen.Wire.pathNode o k =
       (A156.Frozen.openPair pick (A156.Frozen.route (A156.Frozen.ownerLog d.pos) d.owner.val)).1.getD k 0:=by
     rw [wire_header_path o hsib_len hk,hfts]
     rfl
   have hhi:=Frozen.Wire.high r d o (by omega : k < 36) (by rw [hpath]; exact hb.2.2 k)
   rw [matchedHigh,dif_pos (by omega : k < 36),hpath] at hhi
   have hext:=Frozen.Wire.extract o d.pos (by omega : k < 36)
   change ((Frozen.Wire.value r d o).stream.extractLsb'
     (R1R2.Wire.offset (Route156.sent (f1 d.pos) (f3 d.pos)) k)
     (Route156.sent (f1 d.pos) (f3 d.pos) k)).toNat =
       (Frozen.Wire.pathNode o k).toNat % 2 ^ 120 / 2 ^ (Route156.matched (f1 d.pos) (f3 d.pos) k) at hext
   rw [hpath] at hext
   exact ⟨hhi,hext⟩
theorem complete_body_pathShape_header {h : World} {d : Draw} {tops : List Pair}
    {pickTop : Pick} {t : Top} {xs : List Selected} {topRow : Row}
    (ok : A156.Frozen.ValidPick h (A156.Frozen.ownerCtx (positionWord d.pos) tops)
      (A156.Frozen.ownerShape (A156.Frozen.ownerLog d.pos)) (A156.Frozen.ownerLog d.pos) 0
      (xs.getD 0 default).pick) :
    (A156.Frozen.complete pickTop d (A156.Frozen.body d t xs topRow)).fts.siblings.length =
      uLog d.pos :=
  (owner_opening_bounds ok).2.1
theorem complete_body_fts_reconstruct (h : World) (seed : Key) (r : Salt) (d : Draw)
  (pickTop : Pick) (t : Top) (xs : List Selected) (topRow : Row) (pick : Pick)
  (hx0_basis : (xs.getD 0 default).basis = .fts (A156.Frozen.eval h (A156.Frozen.forest seed d.pos)))
  (hx0_pick : (xs.getD 0 default).pick=pick)
  (ok : A156.Frozen.ValidPick h
   (A156.Frozen.ownerCtx (positionWord d.pos)
    (A156.Frozen.ownerPairs (A156.Frozen.eval h (A156.Frozen.forest seed d.pos))))
   (A156.Frozen.ownerShape (A156.Frozen.ownerLog d.pos))
   (A156.Frozen.ownerLog d.pos) 0 pick) :
  let o:=A156.Frozen.complete pickTop d (A156.Frozen.body d t xs topRow)
  let v:=Frozen.Wire.value r d o
  (play h (fts d v)).2=A156.Frozen.nodes pick ∧
  HonestFtsPack d (A156.Frozen.eval h (A156.Frozen.forest seed d.pos)) pick v ∧
  Frozen.Wire.ChainShape o ∧
  o.fts.siblings.length=uLog d.pos ∧
  Codec.decodeBytes (Codec.encodeBytes (Frozen.Wire.pack r d o).val)=some v:=by
 let o:=A156.Frozen.complete pickTop d (A156.Frozen.body d t xs topRow)
 have hfts : o.fts=A156.Frozen.ownerOpening d
   ⟨.fts (A156.Frozen.eval h (A156.Frozen.forest seed d.pos)),pick,0⟩ :=
  ownerOpening_eq_of_fields d (xs.getD 0 default) _ pick hx0_basis hx0_pick
 have hpack:=wire_honestFtsPack h seed r d pick 0 o hfts ok
 have hrec:=honest_fts_reconstruct h seed d pick (Frozen.Wire.value r d o)
  (A156.Frozen.owner_pick ok) hpack
 have hhdr : o.fts.siblings.length=uLog d.pos :=
  complete_body_pathShape_header (hx0_pick.symm ▸ ok)
 exact ⟨hrec,hpack,Frozen.Wire.real_chains pickTop d t xs topRow,hhdr,Frozen.Wire.reads_pack r d o⟩
end A156.Fts
end
section
namespace A156.Frozen.HT
open A156.Flow A156.Sampling A156.Trace A156.Paid A156.Window
theorem series_values {A : Type} (h : World) (f : Nat→ Job A) (n j : Nat) :
    (play h (series f n j)).2 = (List.range' j n).map (fun i => (play h (f i)).2) := by
  induction n generalizing j with
  | zero=>rfl
  | succ n ih =>
    rw [series,link_result,link_result,done_result,ih,List.range'_succ,List.map_cons]
theorem whole_value {h : World} {step : Nat→ Node→ CoreJob Node} {mk : Nat→ Node→ Query}
    (co : Correspond h step mk) (n i : Nat) (x : Node) :
    (play h (chain mk n i x)).2=(eval h (walk step n i x)).finish:=by
  rw [(walk_whole co n i x).2]; rfl
theorem top_low (h : World) (c lf j : Nat) :
  (play h (ordinary c lf j)).2 =
   (eval h (walk (fun i x=>hash 121 0 3 0 lf j i [x]) 42 0 (start c lf j))).finish:=by
 let s:=fun i x=>hash 121 0 3 0 lf j i [x]
 let mk:=fun i x=>circuit 0 3 0 lf j i [x]
 have co : Correspond h s mk:=fun _ _=>rfl
 exact whole_value co 42 0 (start c lf j)
theorem top_high (h : World) (c lf : Nat) (es : Nodes) (j : Nat) :
  (play h (absorb c lf es j)).2 =
   (eval h (walk (fun i x=>let k:=2*((41-i)%8); hash 121 1 3 0 lf j i [x,es.getD k 0,es.getD (k+1) 0]) 42 0 (start c lf j))).finish:=by
 let s:=fun i x=>let k:=2*((41-i)%8); hash 121 1 3 0 lf j i [x,es.getD k 0,es.getD (k+1) 0]
 let mk:=fun i x=>let k:=2*((41-i)%8); circuit 1 3 0 lf j i [x,es.getD k 0,es.getD (k+1) 0]
 have co : Correspond h s mk:=fun _ _=>rfl
 exact whole_value co 42 0 (start c lf j)
theorem top_finish (h : World) (c lf : Nat) (es ms : Nodes) (j : Nat) :
  (play h (topEnd c lf es ms j)).2 =
   (eval h (walk (fun i x=>let z:=topPair es ms i; hash 121 1 3 0 lf j i [x,z.1,z.2]) 42 0 (start c lf j))).finish:=by
 let s:=fun i x=>let z:=topPair es ms i; hash 121 1 3 0 lf j i [x,z.1,z.2]
 let mk:=fun i x=>let z:=topPair es ms i; circuit 1 3 0 lf j i [x,z.1,z.2]
 have co : Correspond h s mk:=fun _ _=>rfl
 exact whole_value co 42 0 (start c lf j)
attribute [local irreducible] ordinary absorb topEnd walk
theorem top_leaf (h : World) (c lf : Nat) :
  (play h (topLeaf c lf)).2=(eval h (fullLeaf 3 0 lf c)).node:=by
 simp only [topLeaf,link_result,series_values,ask_result,done_result,top_low,top_high,top_finish,
  fullLeaf,eval_bind,eval_many,eval_pure,List.map_map,Function.comp_def]
 rfl
theorem top_group (h : World) (seed : Key) (g : Nat) :
  (play h (topGroup seed g)).2=eval h (fullGroup seed 3 0 g):=by
 simp only [topGroup,link_result,series_values,top_leaf,fullGroup,coeffs,
  eval_bind,eval_pure,eval_many]
 rfl
theorem top_canon (h : World) (seed : Key) :
  (play h (topRows seed)).2=eval h (canon seed 3 0):=by
 simp only [topRows,link_result,done_result,series_values,top_group,
  canon,eval_bind,eval_pure,eval_many]
 rfl
theorem top_upper (h : World) (seed : Key) (p : Position) :
  eval h (upper seed p.f3.val)=row h p 3 (coefficient h seed 3 0 p.f3.val):=by
 rw [upper,eval_bind]; rfl
end A156.Frozen.HT
end
section
noncomputable section
namespace A156.Weights
open A156.Trace A156.Frequency A156.Sampling A156.Window A156.Counts
open scoped Classical
def totalWeight (ps : List Position):=(ps.map slots).sum
def hits (t : Target) (ps : List Position) (a : Answer) : Prop :=
  Pass (fun _ ↦ True) t a∧(readDraw a).pos ∈ ps
def Stable (x : Query) (E : World→ Prop) : Prop :=
 ∀ g a b,E (swap x a b g) ↔ E g
variable {xs : List World} {x : Query} {E : World→ Prop}
theorem off (g : World) (a b : Answer) {y : Query} (ne : y ≠ x) :
    swap x a b g y=g y:=by simp [swap,put,ne]
theorem split_cell (bal : Balanced xs x) (unchanged : Stable x E) (a b : Answer) :
  mass xs (fun g ↦ E g∧g x=a)=mass xs (fun g ↦ E g∧g x=b):=by
 let c:=fun g : World ↦ E g∧g x=a
 have same : mass (xs.map (swap x a b)) c=mass xs c :=
  List.Perm.countP_eq _ (bal a b)
 change mass xs c=_
 rw [← same,mass,List.countP_map]
 apply List.countP_congr
 intro g _
 simp only [Function.comp_apply,decide_eq_true_eq,c,unchanged g a b]
 have ab : swap x a b g x=a ↔ g x=b:=by
  rw [swap,put_self]
  unfold Frequency.flip
  split <;> grind
 rw [ab]
theorem all_cells (bal : Balanced xs x) (unchanged : Stable x E) :
  mass xs E=2^256 * mass xs (fun g ↦ E g∧g x=0):=by
 let e:=fun i : Fin (2^256) ↦ BitVec.ofFin i
 have inj : ∀ i j,e i=e j→ i=j:=fun _ _ eq ↦ congrArg BitVec.toFin eq
 rw [← count_fibers xs E (fun g ↦ g x) e inj _ (fun a ↦ split_cell bal unchanged a 0)]
 apply mass_congr
 exact fun g ↦ ⟨fun hg ↦ ⟨hg,(g x).toFin,rfl⟩,And.left⟩
theorem weight (bal : Balanced xs x) (unchanged : Stable x E)
  (t : Target) (ps : List Position) (nd : ps.Nodup) :
  2^256 * mass xs (fun g ↦ E g∧hits t ps (g x)) =
   totalWeight ps * unitMass * mass xs E:=by
 let A:=fun p g ↦ E g∧Pass (fun _ ↦ True) t (g x)∧(readDraw (g x)).pos=p
 let K:=mass xs (fun g ↦ E g∧g x=0)
 have one (p : Position) : mass xs (A p)=total p * K:=by
  obtain ⟨inj,row⟩:=exact_position (fun _ ↦ True) t p
  rw [← count_fibers xs E (fun g ↦ g x) _ inj K (fun a ↦ split_cell bal unchanged a 0)]
  apply mass_congr
  intro g
  simp only [A,row,true_and]
 have many : mass xs (fun g ↦ E g∧hits t ps (g x))=(ps.map total).sum*K:=by
  induction ps with
  | nil=>simp [hits,mass]
  | cons p ps ih =>
   obtain ⟨no,tail⟩:=List.nodup_cons.mp nd
   rw [List.map_cons,List.sum_cons,Nat.add_mul,← one,← ih tail]
   have dis (g : World) (a : A p g) (b : E g∧hits t ps (g x)) : False:=no (a.2.2 ▸ b.2.2)
   rw [← mass_sum xs _ _ dis]
   apply mass_congr
   intro g
   simp [hits,A,and_or_left]
 rw [many,sum_position,all_cells bal unchanged]
 unfold totalWeight K
 ac_rfl
end A156.Weights
end
end
section
noncomputable section
namespace A156.Fuel
open A156.Trace A156.Frequency A156.Sampling A156.Window A156.Weights A156.Counts
open A156.Paid (Message)
open scoped Classical
abbrev salt (r : BitVec 97) (j : Nat):=r + BitVec.ofNat 97 j
structure Line where
 target : Target
 good : List Position
 unique : good.Nodup
 key : Message→ Nat→ Query
def FreshLine (L : Line) (xs : List World) (E : World→ Prop) : Prop :=
 ∀ (m : Message) (i : Nat),i < 2^26→
  Balanced xs (L.key m i)∧Stable (L.key m i) E ∧
   ∀ j < i,L.key m j ≠ L.key m i
def Miss (L : Line) (m : Message) (k : Nat) (g : World) : Prop :=
 ∀ i < k,¬ hits L.target L.good (g (L.key m i))
def out (L : Line) (m : Message) (g : World):=Miss L m (2^26) g
variable {L : Line} {xs : List World} {E : World→ Prop} {Y : Nat}
theorem next (law : FreshLine L xs E) (heavy : Y ≤ totalWeight L.good)
   (m : Message) (i : Nat) (hi : i < 2^26) :
   2^256 * mass xs (fun g ↦ E g∧Miss L m (i+1) g) ≤
   (2^256 - Y*unitMass) * mass xs (fun g ↦ E g∧Miss L m i g):=by
 let A:=fun g ↦ E g∧Miss L m i g
 let H:=fun g : World ↦ hits L.target L.good (g (L.key m i))
 obtain ⟨bal,stable,ne⟩:=law m i hi
 have pre : Stable (L.key m i) A:=by
   intro g a b
   apply and_congr (stable g a b)
   unfold Miss
   exact forall_congr' fun j ↦ forall_congr' fun hj ↦ by rw [off g a b (ne j hj)]
 have obs : mass xs (fun g ↦ E g∧Miss L m (i+1) g) =
     mass xs (fun g ↦ A g ∧ ¬ H g):=by
   apply mass_congr
   intro g
   exact ⟨fun ⟨e,h⟩ ↦ ⟨⟨e,fun j hj ↦ h j (by omega)⟩,h i (by omega)⟩,
     fun ⟨⟨e,f⟩,w⟩ ↦ ⟨e,fun j hj ↦ by
       by_cases eq : j=i
       · subst j; exact w
       · exact f j (by omega)⟩⟩
 have eq : 2^256 * mass xs (fun g ↦ A g∧H g) =
     totalWeight L.good * unitMass * mass xs A:=weight bal pre _ _ L.unique
 have splitAll:=congrArg (fun z : Nat ↦ 2^256*z) (Counts.split (xs:=xs) A H)
 rw [Nat.mul_add,eq] at splitAll
 rw [obs,Nat.sub_mul]
 have lb:=Nat.mul_le_mul_right (mass xs A) (Nat.mul_le_mul_right unitMass heavy)
 change _ ≤ _ * mass xs A - _ * mass xs A
 omega
theorem tail {t : Nat} (law : FreshLine L xs E) (heavy : Y ≤ totalWeight L.good)
    (price : 2^t * Rounds.bound (2^1024) (2^256) (2^256-Y*unitMass) 26 ≤ 2^1024)
    (m : Message) : 2^t * mass xs (fun g ↦ E g∧out L m g) ≤ mass xs E:=by
  have h:=Rounds.survive (Nat.two_pow_pos 1024) (Nat.two_pow_pos 256)
    (fun i ↦ mass xs (fun g ↦ E g∧Miss L m i g)) (next law heavy m) price
  have eq : mass xs (fun g ↦ E g∧Miss L m 0 g)=mass xs E:=by
    apply mass_congr
    simp [Miss]
  rw [eq] at h
  exact h
theorem simultaneous {b : Nat} (law : FreshLine L xs E) (heavy : Y ≤ totalWeight L.good)
    (price : 2^(b+256) * Rounds.bound (2^1024) (2^256) (2^256-Y*unitMass) 26 ≤ 2^1024) :
    2^b * mass xs (fun g ↦ E g ∧ ∃ m,out L m g) ≤ mass xs E:=by
  have eq : mass xs (fun g ↦ E g ∧ ∃ m,out L m g) =
      mass xs (fun g ↦ ∃ m,E g∧out L m g):=by
    apply mass_congr
    exact fun _ ↦ ⟨fun ⟨e,m,h⟩ ↦ ⟨m,e,h⟩,fun ⟨m,e,h⟩ ↦ ⟨e,m,h⟩⟩
  rw [eq]
  exact each_message (p:=fun m g ↦ E g∧out L m g) (tail law heavy price)
end A156.Fuel
end
end
section
noncomputable section
namespace A156.Masks
open A156.Frequency A156.Sampling A156.Window A156.Weights A156.Counts A156.Fuel
open scoped Classical
variable {B : Type} {xs : List World} (tag : World→ B) (line : B→ Line)
theorem mix {Y b : Nat} (ok : B→ Prop)
    (law : ∀ j,ok j→ FreshLine (line j) xs (fun g ↦ tag g=j))
    (heavy : ∀ j,ok j→ Y ≤ totalWeight (line j).good)
    (price : 2^(b+256) * Rounds.bound (2^1024) (2^256) (2^256-Y*unitMass) 26 ≤ 2^1024) :
    2^b * mass xs (fun g ↦ ok (tag g) ∧ ∃ m,out (line (tag g)) m g) ≤
      mass xs (fun g ↦ ok (tag g)):=by
  apply stratify tag
  intro j
  by_cases good : ok j
  · have left : mass xs (fun g ↦ tag g=j∧ok (tag g) ∧ ∃ m,out (line (tag g)) m g) =
        mass xs (fun g ↦ tag g=j ∧ ∃ m,out (line j) m g):=by
      apply mass_congr
      intro g
      apply and_congr_right
      intro h
      rw [h,and_iff_right good]
    have right : mass xs (fun g ↦ tag g=j∧ok (tag g))=mass xs (fun g ↦ tag g=j):=by
      apply mass_congr
      exact fun _ ↦ ⟨And.left,fun e ↦ ⟨e,e.symm ▸ good⟩⟩
    rw [left,right]
    exact simultaneous (law j good) (heavy j good) price
  · have bad : mass xs (fun g ↦ tag g=j∧ok (tag g) ∧ ∃ m,out (line (tag g)) m g) =
        mass xs (fun _ ↦ False):=by
      apply mass_congr
      intro g
      exact iff_false_intro (fun h ↦ good (h.1 ▸ h.2.1))
    rw [bad]
    simp [mass]
end A156.Masks
end
end
section
noncomputable section
namespace A156.Pattern
open A156.Frequency A156.Sampling A156.Window A156.Weights A156.Counts A156.Fuel A156.Sums
open scoped Classical
structure Menu (W : Type) where
 items : List W
 paths : W→ List Position
 nd : ∀ w,(paths w).Nodup
 mayRepeat : W→ Prop
 price : W→ Nat
variable {W : Type} (T : Menu W)
def legal (D : List W) (w : W):=w ∉ D∨T.mayRepeat w
def wt (w : W):=totalWeight (T.paths w)
def fee (D : List W) (w : W):=if legal T D w then wt T w else 0
def factor (Z : Nat) (D : List W) (w : W):=if w ∈ D then Z else T.price w
def credit (Z : Nat) : List W→ Nat
 | []=>1
 | w::D=>factor T Z D w * credit Z D
def score (fail : W→ Prop) : Nat→ List W→ Nat
 | 0,D=>if ∀ w ∈ D,fail w then 1 else 0
 | n+1,D=>sum T.items fun w ↦ fee T D w * score fail n (w::D)
def charges (L : Line) (fail : W→ Prop) (g : World) :
  List Query→ Nat→ List W→ Prop
 | _,0,D => ∀ w ∈ D,fail w
 | [],_+1,_=>False
 | x::xs,n+1,D =>
   (¬ hits L.target L.good (g x)∧charges L fail g xs (n+1) D) ∨
   ∃ w ∈ T.items,legal T D w∧hits L.target (T.paths w) (g x) ∧
    charges L fail g xs n (w::D)
termination_by qs _ _=>qs.length
theorem reads (L : Line) (fail : W→ Prop) (g h : World) (qs : List Query)
  (same : ∀ x ∈ qs,g x=h x) (n : Nat) (D : List W) :
  charges T L fail g qs n D ↔ charges T L fail h qs n D:=by
 induction qs generalizing n D with
 | nil=>cases n <;> rw [charges,charges]
 | cons x qs ih =>
  obtain ⟨eq,tail⟩:=List.forall_mem_cons.mp same
  cases n with
  | zero=>rw [charges,charges]
  | succ n =>
   simp only [charges,eq,ih tail (n+1)]
   exact or_congr Iff.rfl (exists_congr fun w ↦
    and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (ih tail n (w::D)))))
def admissible (Z Wt : Nat) : Prop :=
 ∀ D : List W,D.length ≤ 25→
  sum T.items (fun w ↦ fee T D w * factor T Z D w) ≤ Z * Wt
def joint {A : Type} (Z : Nat) (xs : List A) (failure : A→ W→ Prop) : Prop :=
  ∀ D : List W,D.length ≤ 26→
    Z^D.length * mass xs (fun g ↦ ∀ w ∈ D,failure g w) ≤ credit T Z D * xs.length
variable {Z Wt : Nat}
theorem average {A : Type} (xs : List A) (failure : A→ W→ Prop)
    (pos : 0 < Z) (pay : admissible T Z Wt) (law : joint T Z xs failure)
    (n : Nat) (D : List W) (len : D.length + n ≤ 26) :
    Z^D.length * sum xs (fun g ↦ score T (failure g) n D) ≤
      Wt^n * credit T Z D * xs.length:=by
  induction n generalizing D with
  | zero =>
    simp only [score,Nat.pow_zero,Nat.one_mul]
    have eq : sum xs (fun g ↦ if ∀ w ∈ D,failure g w then 1 else 0) =
        mass xs (fun g ↦ ∀ w ∈ D,failure g w):=by
      rw [← ind]
      apply congrArg (sum xs)
      funext g
      by_cases h : ∀ w ∈ D,failure g w <;> simp [h]
    rw [eq]
    exact law D len
  | succ n ih =>
    apply Nat.le_of_mul_le_mul_left _ pos
    let k:=Wt^n * credit T Z D * xs.length
    simp only [score]
    rw [exch,← Nat.mul_assoc,times]
    calc
      _ ≤ sum T.items (fun w ↦ fee T D w * factor T Z D w * k):=by
        apply Sums.le
        intro w _
        have step:=ih (w::D) (by rw [List.length_cons]; omega)
        rw [List.length_cons,Nat.pow_succ,credit] at step
        rw [← times]
        calc
          _=fee T D w * ((Z^D.length * Z) * sum xs (fun g ↦ score T (failure g) n (w::D))):=by ac_rfl
          _ ≤ _:=Nat.mul_le_mul_left _ step
          _=_:=by unfold k; ac_rfl
      _=_:=(timesR T.items k _).symm
      _ ≤ Z * Wt * k:=Nat.mul_le_mul_right k (pay D (by omega))
      _=_:=by unfold k; rw [Nat.pow_succ]; ac_rfl
end A156.Pattern
end
end
section
noncomputable section
namespace A156.Charge
open A156.Frequency A156.Sampling A156.Window A156.Weights A156.Counts A156.Fuel A156.Sums A156.Pattern
open scoped Classical
theorem combine {M Y U n p q t s : Nat} (pos : 0 < M) (enough : Y*U ≤ M)
    (cover : M*t ≤ (M-Y*U)*p + U*q)
    (skip : Y^(n+1)*p ≤ s) (take : Y^n*q ≤ s) : Y^(n+1)*t ≤ s:=by
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _=Y^(n+1)*(M*t):=by ac_rfl
    _ ≤ Y^(n+1)*((M-Y*U)*p + U*q):=Nat.mul_le_mul_left _ cover
    _=(M-Y*U)*(Y^(n+1)*p) + Y*U*(Y^n*q):=by
      rw [Nat.mul_add,Nat.pow_succ]
      ac_rfl
    _ ≤ (M-Y*U)*s + Y*U*s:=Nat.add_le_add (Nat.mul_le_mul_left _ skip) (Nat.mul_le_mul_left _ take)
    _=M*s:=by rw [← Nat.add_mul,Nat.sub_add_cancel enough]
variable {W : Type} (T : Menu W) (L : Line) (fail : W→ Prop)
  {xs : List World} {E : World→ Prop} {Y : Nat}
def path (xs : List World) (E : World→ Prop) (qs : List Query) :=
 qs.Nodup ∧ ∀ x ∈ qs,Balanced xs x∧Stable x E
theorem stay {qs : List Query} {x : Query} (h : Stable x E) (ne : x ∉ qs) (n : Nat) (D : List W) :
    Stable x (fun g ↦ E g∧charges T L fail g qs n D) :=
  fun g a b ↦ and_congr (h g a b) (Pattern.reads T L fail (swap x a b g) g qs
    (fun y hy ↦ off g a b (y:=y) (x:=x) (fun eq : y=x ↦ ne (eq ▸ hy))) _ _)
theorem omit_cell {x : Query} (F : World→ Prop) (bal : Balanced xs x) (st : Stable x F)
    (heavy : Y ≤ totalWeight L.good) :
    2^256 * mass xs (fun g ↦ F g ∧ ¬ hits L.target L.good (g x)) ≤
      (2^256-Y*unitMass)*mass xs F:=by
  have obs:=congrArg (fun z : Nat ↦ 2^256*z)
    (Counts.split (xs:=xs) F (fun g ↦ hits L.target L.good (g x)))
  rw [Nat.mul_add,weight bal st _ _ L.unique] at obs
  rw [Nat.sub_mul]
  have lb:=Nat.mul_le_mul_right (mass xs F) (Nat.mul_le_mul_right unitMass heavy)
  omega
def demand (qs : List Query) (n : Nat) (D : List W) (g : World) :=
  E g∧charges T L fail g qs n D
theorem cover {x : Query} {qs : List Query} (law : path xs E (x::qs))
    (heavy : Y ≤ totalWeight L.good) (n : Nat) (D : List W) :
    2^256 * mass xs (demand T L fail (E:=E) (x::qs) (n+1) D) ≤
    (2^256-Y*unitMass) * mass xs (demand T L fail (E:=E) qs (n+1) D) +
    unitMass * sum T.items (fun w ↦ fee T D w * mass xs (demand T L fail (E:=E) qs n (w::D))):=by
  let F:=demand T L fail (E:=E) qs (n+1) D
  let G:=fun w ↦ demand T L fail (E:=E) qs n (w::D)
  let R:=fun w g ↦ legal T D w∧G w g∧hits L.target (T.paths w) (g x)
  let skip:=fun g ↦ F g ∧ ¬ hits L.target L.good (g x)
  have sub : mass xs (demand T L fail (E:=E) (x::qs) (n+1) D) ≤
      mass xs (fun g ↦ skip g ∨ ∃ w ∈ T.items,R w g):=by
    apply mono
    intro g h
    obtain ⟨e,c⟩:=h
    rw [charges] at c
    rcases c with ⟨no,hc⟩ | ⟨w,mem,ok,hit,hc⟩
    · exact .inl ⟨⟨e,hc⟩,no⟩
    · exact .inr ⟨w,mem,ok,⟨e,hc⟩,hit⟩
  obtain ⟨bal,st⟩:=law.2 x List.mem_cons_self
  have ne:=(List.nodup_cons.mp law.1).1
  have cont : 2^256 * mass xs skip ≤ (2^256-Y*unitMass)*mass xs F :=
    omit_cell L F bal (stay T L fail st ne _ _) heavy
  have pick : 2^256 * sum T.items (fun w ↦ mass xs (R w)) ≤
      unitMass * sum T.items (fun w ↦ fee T D w * mass xs (G w)):=by
    rw [times,times]
    apply Sums.le
    intro w _
    by_cases ok : legal T D w
    · have eq : mass xs (R w)=mass xs (fun g ↦ G w g∧hits L.target (T.paths w) (g x)):=by
        apply mass_congr
        simp [R,ok]
      have stable : Stable x (G w):=stay T L fail st ne _ _
      rw [eq,weight bal stable _ _ (T.nd w)]
      simp only [fee,ok,if_true,wt]
      exact Nat.le_of_eq (by ac_rfl)
    · simp [mass,R,ok]
  have all:=Nat.le_trans sub (Nat.le_trans (union _ _) (Nat.add_le_add_left (Sums.any xs T.items R) _))
  have tot:=Nat.mul_le_mul_left (2^256) all
  rw [Nat.mul_add] at tot
  exact Nat.le_trans tot (Nat.add_le_add cont pick)
theorem base (qs : List Query) (D : List W) :
   Y^0 * mass xs (demand T L fail (E:=E) qs 0 D) ≤ score T fail 0 D * mass xs E:=by
 by_cases ok : ∀ w ∈ D,fail w
 · have same : mass xs (demand T L fail (E:=E) qs 0 D)=mass xs E:=by
     apply mass_congr
     intro g
     rw [demand,charges,and_iff_left ok]
   rw [same,score,if_pos ok,Nat.pow_zero]
   exact Nat.le_refl _
 · simp [demand,charges,ok,mass]
theorem fixed (qs : List Query) (law : path xs E qs) (heavy : Y ≤ totalWeight L.good)
  (small : Y*unitMass ≤ 2^256) (n : Nat) (D : List W) :
  Y^n * mass xs (demand T L fail (E:=E) qs n D) ≤ score T fail n D * mass xs E:=by
 induction qs generalizing n D with
 | nil =>
  cases n with
  | zero=>exact base T L fail _ D
  | succ n=>simp [demand,charges,mass]
 | cons x qs ih =>
  cases n with
  | zero=>exact base T L fail _ D
  | succ n =>
   have tail : path xs E qs:=⟨(List.nodup_cons.mp law.1).2,
    fun y hy ↦ law.2 y (List.mem_cons.mpr (.inr hy))⟩
   apply combine (Nat.two_pow_pos 256) small
    (cover T L fail law heavy n D) (ih tail _ D)
   rw [times,score,timesR]
   apply Sums.le
   intro w _
   rw [Nat.mul_left_comm,Nat.mul_assoc]
   exact Nat.mul_le_mul_left _ (ih tail n (w::D))
end A156.Charge
end
end
section
noncomputable section
namespace A156.Ceiling
open A156.Frequency A156.Sampling A156.Window A156.Weights A156.Counts A156.Fuel A156.Sums A156.Pattern
open A156.Paid (Message)
open scoped Classical
def probes (L : Line) (m : Message) (i n : Nat) := (List.range' i n).map (L.key m)
variable {xs : List World} {L : Line} {E : World→ Prop}
theorem plan (law : FreshLine L xs E) (m : Message) :
   Charge.path xs E (probes L m 0 (2^26)):=by
 constructor
 · apply List.pairwise_map.mpr
   apply List.Pairwise.imp_of_mem _ (List.pairwise_lt_range' 1)
   intro i j _ hj lt
   have bj:=(List.mem_range'_1.mp hj).2
   rw [Nat.zero_add] at bj
   exact (law m j bj).2.2 i lt
 · intro x hx
   obtain ⟨i,h,rfl⟩:=List.mem_map.mp hx
   have b:=(List.mem_range'_1.mp h).2
   rw [Nat.zero_add] at b
   exact ⟨(law m i b).1,(law m i b).2.1⟩
variable {W B : Type} (T : Menu W) (tag : World→ B) (sig : B→ Line)
    (bad : B→ W→ Prop) (good : B→ Prop) {Z C Y : Nat}
def capped (m : Message) (g : World) : Prop :=
 good (tag g)∧charges T (sig (tag g)) (bad (tag g)) g
  (probes (sig (tag g)) m 0 (2^26)) 26 []
end A156.Ceiling
end
end
section
noncomputable section
namespace A156.Space
open A156.Frequency A156.Sampling A156.Weights A156.Sums
open scoped Classical
theorem card {A : Type} (xs : List A) (nd : xs.Nodup) (f : A→ Nat) (M : Nat)
    (bound : ∀ x ∈ xs,f x < M)
    (inj : ∀ x ∈ xs,∀ y ∈ xs,f x=f y→ x=y) : xs.length ≤ M:=by
  have nodup : (xs.map f).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp_of_mem
      (fun {x y} hx hy ne e ↦ ne (inj _ hx _ hy e)) nd)
  have sub : xs.map f ⊆ List.range M:=by
    intro i hi
    obtain ⟨x,h,rfl⟩:=List.mem_map.mp hi
    exact List.mem_range.mpr (bound _ h)
  simpa using nodup.length_le_of_subset sub
def region (i j : Nat) (p : Position):=i ≤ p.f1.val∧j ≤ p.f3.val
def cell (p : Position):=p.f0.val + 512*p.f2.val
def addr (i j : Nat) (p : Position) :=
 cell p + 262144*((p.f1.val-i)+(992-i)*(p.f3.val-j))
theorem address (i j : Nat) (p : Position) :
   addr i j p < 262144*((992-i)*(412-j)) ∨ ¬region i j p:=by
 by_cases h : region i j p
 · left
   have b:=p.f1.isLt
   have b' := p.f3.isLt
   have low : p.f1.val-i < 992-i:=by unfold region at h; omega
   have high : p.f3.val-j+1 ≤ 412-j:=by unfold region at h; omega
   have ht:=Nat.mul_le_mul_left (992-i) high
   rw [Nat.mul_succ] at ht
   unfold addr cell
   omega
 · exact .inr h
theorem addr_inj (i j : Nat) (x y : Position) (h : region i j x) (g : region i j y)
  (eq : addr i j x=addr i j y) : x=y:=by
 unfold region at h g
 unfold addr cell at eq
 have b : 0 < 992-i:=by omega
 have high : (x.f1.val-i)+(992-i)*(x.f3.val-j) =
   (y.f1.val-i)+(992-i)*(y.f3.val-j):=by omega
 have a:=congrArg (fun n ↦ n / (992-i)) high
 simp only [Nat.add_mul_div_left _ _ b,
  Nat.div_eq_of_lt (show x.f1.val-i < 992-i by omega),
  Nat.div_eq_of_lt (show y.f1.val-i < 992-i by omega)] at a
 have same : x.f3.val=y.f3.val:=by omega
 rw [same] at high
 have e0 : x.f0=y.f0:=Fin.ext (by omega)
 have e1 : x.f1=y.f1:=Fin.ext (by omega)
 have e2 : x.f2=y.f2:=Fin.ext (by omega)
 have e3 : x.f3=y.f3:=Fin.ext same
 cases x; cases y
 simp_all only
 all_goals grind
theorem cells (ps : List Position) (nd : ps.Nodup) (i j : Nat) :
   mass ps (region i j) ≤ 262144*((992-i)*(412-j)):=by
 rw [mass,List.countP_eq_length_filter]
 apply card _ (List.Pairwise.filter _ nd) (addr i j)
 · intro p hp
   exact (address i j p).resolve_right (not_not_intro (of_decide_eq_true (List.mem_filter.mp hp).2))
 · intro x hx y hy
   exact addr_inj i j x y (of_decide_eq_true (List.mem_filter.mp hx).2)
     (of_decide_eq_true (List.mem_filter.mp hy).2)
theorem expansion (ps : List Position) :
  totalWeight ps =
   25 * mass ps (region 0 0) + 5 * mass ps (region 960 0) +
   5 * mass ps (region 0 312) + mass ps (region 960 312):=by
 induction ps with
 | nil=>rfl
 | cons p ps ih =>
  simp only [totalWeight,mass,List.map_cons,List.sum_cons,List.countP_cons] at *
  rw [ih]
  have h (u v : Nat) : u < v ↔ ¬ v ≤ u:=by omega
  by_cases a : 960 ≤ p.f1.val <;> by_cases b : 312 ≤ p.f3.val <;>
   simp only [slots,Sampling.weight,region,h,a,b,Nat.zero_le,and_self,true_and,and_true,
    and_false,not_false_eq_true,not_true_eq_false,decide_true,decide_false,
    Bool.false_eq_true,if_true,if_false] <;> omega
theorem weight_all (ps : List Position) (nd : ps.Nodup) : totalWeight ps ≤ 2826625351680:=by
 rw [expansion]
 have f:=cells ps nd
 have a:=f 0 0
 have b:=f 960 0
 have c:=f 0 312
 have d:=f 960 312
 omega
end A156.Space
end
end
section
noncomputable section
namespace A156.Leaves
open A156.Sampling A156.Weights A156.Sums A156.Pattern
open A156.Flow (treeAt leafAt)
open scoped Classical
abbrev Leaf:=Fin 4 × Nat × Nat
def lookup (p : Position) (l : Fin 4) : Leaf:=(l,treeAt p l,leafAt p l)
def slab (ps : List Position) (w : Leaf) :=
 ps.filter fun p ↦ decide (lookup p w.1=w)
def price (l : Fin 4) : Nat :=
 match l with
 | 0=>5391361
 | 1=>336961
 | 2=>10531
 | _=>166
structure Atlas where
 ps : List Position
 nd : ps.Nodup
 all : ∀ p,p ∈ ps
 ws : List Leaf
 distinct : ws.Nodup
 full : ∀ p l,lookup p l ∈ ws
def menu (a : Atlas) : Menu Leaf where
 items:=a.ws
 paths:=slab a.ps
 nd _:=List.Pairwise.filter _ a.nd
 mayRepeat:=fun w ↦ w.1.val < 2
 price:=fun w ↦ price w.1
variable (a : Atlas)
theorem mem (p : Position) (w : Leaf) :
  p ∈ (menu a).paths w ↔ lookup p w.1=w:=by simp [menu,slab,a.all p]
theorem same_low (p q : Position) (l : Fin 4) (low : l.val < 2)
  (eq : lookup p l=lookup q l) (d : p.f0=q.f0) : p=q:=by
 have parts : (treeAt p l,leafAt p l)=(treeAt q l,leafAt q l):=congrArg Prod.snd eq
 have e : l=0∨l=1:=by omega
 rcases e with h|h <;> subst l <;> simp [treeAt,leafAt] at parts <;>
  cases p <;> cases q <;> simp_all only <;> congr 1 <;> omega
theorem low_weight (w : Leaf) (h : (menu a).mayRepeat w) : wt (menu a) w ≤ 18432:=by
 let xs:=(menu a).paths w
 have len : xs.length ≤ 512:=by
   apply Space.card xs ((menu a).nd _) (fun p ↦ p.f0.val)
   · exact fun p _ ↦ p.f0.isLt
   · intro p hp q hq eq
     exact same_low p q w.1 h (((mem a _ _).mp hp).trans ((mem a _ _).mp hq).symm) (Fin.ext eq)
 have small (ys : List Position) : totalWeight ys ≤ 36*ys.length:=by
   induction ys with
   | nil=>exact Nat.le_refl _
   | cons p ps ih =>
     have hs : slots p ≤ 36:=by
       unfold slots Sampling.weight
       split <;> split <;> decide
     rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
     exact Nat.add_le_add hs ih
 exact Nat.le_trans (small xs) (Nat.mul_le_mul_left _ len)
theorem slab_weight (ps : List Position) (w : Leaf) :
  totalWeight (slab ps w)=sum ps (fun p ↦ if lookup p w.1=w then slots p else 0):=by
 induction ps with
 | nil=>rfl
 | cons p ps ih =>
  by_cases h : lookup p w.1=w <;>
   simp [totalWeight,slab,sum,h] at ih ⊢ <;> exact ih
def layer (l : Fin 4) (w : Leaf):=if w.1=l then wt (menu a) w else 0
theorem layer_sum (l : Fin 4) : sum (menu a).items (layer a l)=totalWeight a.ps:=by
 have eq:=total_by a.ps (fun p ↦ lookup p l) slots a.ws a.distinct (fun p _ ↦ a.full p l)
 change sum a.ws _=sum a.ps slots
 rw [eq]
 apply congrArg (sum a.ws)
 funext w
 by_cases h : w.1=l
 · subst l
   rw [layer,if_pos rfl]
   apply Eq.trans (slab_weight a.ps w)
   apply congrArg (sum a.ps)
   funext p
   by_cases eqp : lookup p w.1=w <;> simp [eqp]
 · rw [layer,if_neg h]
   have no (p : Position) : lookup p l ≠ w:=fun e ↦ h (congrArg Prod.fst e.symm)
   simp only [no,if_false]
   exact (Sums.zero a.ps).symm
theorem decompose (w : Leaf) :
  wt (menu a) w * (menu a).price w =
   layer a 0 w * 5391361 + layer a 1 w * 336961 +
   layer a 2 w * 10531 + layer a 3 w * 166:=by
 have e : w.1=0∨w.1=1∨w.1=2∨w.1=3:=by omega
 change _ * price w.1=_
 rcases e with e | e | e | e <;> simp [layer,e,price]
theorem combined : sum (menu a).items (fun w ↦ wt (menu a) w * (menu a).price w) ≤
  2826625351680*5739019:=by
 simp only [decompose,Sums.add,← timesR,layer_sum]
 have h:=Space.weight_all a.ps a.nd
 omega
end A156.Leaves
end
end
section
noncomputable section
namespace A156.Retire
open A156.Pattern A156.Leaves A156.Frequency A156.Trace A156.Sampling A156.Window A156.Weights A156.Flow
open A156.Paid (Message play_link)
open scoped Classical
structure Sheet where
 target : Target
 gates : Gates
 salt0 : Message→ Salt
variable (a : Atlas) (b : Sheet)
def line : A156.Fuel.Line where
 target:=b.target
 good:=a.ps.filter fun p ↦ decide (keep b.gates p)
 unique:=List.Pairwise.filter _ a.nd
 key m i:=hashMsg (salt (b.salt0 m) i) m
def failed (w : Leaf) : Prop := ∃ p,lookup p w.1=w∧code b.gates p=some w.1.val
theorem hit (z : Answer) :
  hits (line a b).target (line a b).good z ↔ keep b.gates (readDraw z).pos ∧
   matchesTarget b.target z:=by
 unfold hits
 rw [matches_pass]
 simp only [true_and,line,List.mem_filter,a.all,decide_eq_true_eq]
 exact and_comm
theorem actual {A : Type} {h : World} {job : Attempt A} (cl : Agrees h b.gates job)
    (r : Salt) (d : Draw) (l : Nat) (hf : (play h (job r d)).2 = .inl l) :
    l < 4∧code b.gates d.pos=some l:=by
  have e : code b.gates d.pos=some l:=by rw [← cl r d,hf]; rfl
  refine ⟨?_,e⟩
  unfold code at e
  repeat' first | split at e | (simp only [Option.some.injEq] at e; omega) | contradiction
def protectedBy (D : List Leaf) (d : Dead) : Prop :=
 ∀ (p : Position) (l : Fin 4),2 ≤ l.val→ lookup p l ∈ D→ skip d p
theorem monotone (d : Dead) (p q : Position) (l : Nat) (old : skip d p) :
  skip (retire d q l) p:=by
 unfold skip retire at *
 split <;> split <;> simp_all <;> grind
theorem extend (d : Dead) (D : List Leaf) (old : protectedBy D d)
   (p : Position) (l : Fin 4) :
   protectedBy (lookup p l :: D) (retire d p l.val):=by
 intro q k high hk
 rcases List.mem_cons.mp hk with e | tail
 · have same : k=l:=congrArg Prod.fst e
   subst k
   have bound : l=2∨l=3:=by omega
   rcases bound with h|h <;> subst l <;>
     simp [lookup,treeAt,leafAt] at e <;> simp [skip,retire] <;> grind
 · exact monotone _ _ _ _ (old q k high tail)
theorem permitted (d : Dead) (D : List Leaf) (old : protectedBy D d)
   (p : Position) (l : Fin 4) (active : ¬ skip d p) :
   legal (menu a) D (lookup p l):=by
 by_cases high : 2 ≤ l.val
 · exact .inl (fun e ↦ active (old p l high e))
 · exact .inr (Nat.lt_of_not_ge high)
end A156.Retire
end
end
section
noncomputable section
namespace A156.Abort
open A156.Pattern A156.Leaves A156.Frequency A156.Trace A156.Sampling A156.Window A156.Weights A156.Flow
open A156.Paid (Message play_link)
open A156.Retire A156.Ceiling
open scoped Classical
variable {A : Type} (a : Atlas) (b : Sheet) (h : World)
def empty (qs : List Query) := ∀ x ∈ qs,¬hits b.target (line a b).good (h x)
def debt (qs : List Query) (k : Nat) (D : List Leaf) :=
 empty a b h qs∨charges (menu a) (line a b) (failed b) h qs k D
theorem reject {x : Query} {qs : List Query} {k : Nat} {D : List Leaf}
    (no : ¬ hits b.target (line a b).good (h x))
    (later : debt a b h qs (k+1) D) : debt a b h (x::qs) (k+1) D:=by
  rcases later with none|many
  · exact .inl (List.forall_mem_cons.mpr ⟨no,none⟩)
  · right
    rw [charges]
    exact .inl ⟨no,many⟩
theorem charge {x : Query} {qs : List Query} {k : Nat} {D : List Leaf}
    (no : ¬ hits b.target (line a b).good (h x)) (l : Fin 4)
    (match0 : matchesTarget b.target (h x))
    (legal0 : legal (menu a) D (lookup (readDraw (h x)).pos l))
    (later : debt a b h qs k (lookup (readDraw (h x)).pos l::D)) :
    debt a b h (x::qs) (k+1) D:=by
  rcases later with none|many
  · exact .inl (List.forall_mem_cons.mpr ⟨no,none⟩)
  · right
    rw [charges]
    refine .inr ⟨_,a.full _ l,legal0,?_,many⟩
    exact ⟨(matches_pass _ _ _).mpr ⟨trivial,match0⟩,(Leaves.mem a _ _).mpr rfl⟩
theorem skipped {z : Answer} {d : Dead} (ok : Sound (keep b.gates) d)
    (test : ¬(matchesTarget b.target z ∧ ¬skip d (readDraw z).pos)) :
    ¬ hits b.target (line a b).good z:=by
  intro target
  have e:=(hit a b z).mp target
  exact test ⟨e.2,fun hs ↦ ok _ hs e.1⟩
theorem link (m : Message) (job : Attempt A)
   (agrees : Agrees h b.gates job) (n i j k : Nat) (d : Dead) (D : List Leaf)
   (length : j + (k+1)=26)
   (old : ∀ w ∈ D,failed b w) (ret : protectedBy D d) (ok : Sound (keep b.gates) d)
   (stop : (play h (scan b.target m (b.salt0 m) job n i j d)).2=none) :
   debt a b h (probes (line a b) m i n) (k+1) D:=by
 induction n generalizing i j k d D with
 | zero=>exact .inl (by simp [empty,probes])
 | succ n ih =>
   let r:=salt (b.salt0 m) i
   let x:=hashMsg r m
   let z:=h x
   let p:=(readDraw z).pos
   let qs:=probes (line a b) m (i+1) n
   have pr : probes (line a b) m i (n+1)=x::qs:=by
     rw [probes,List.range'_succ,List.map_cons]
     rfl
   rw [pr]
   rw [scan] at stop
   simp only [play] at stop
   by_cases test : matchesTarget b.target z ∧ ¬skip d p
   · simp only [p,z,x,r] at test
     simp only [if_pos test,play_link] at stop
     cases eq : (play h (job r (readDraw z))).2 with
     | inr v =>
       simp only [z,x,r] at eq
       simp only [eq,play] at stop
       contradiction
     | inl l =>
       obtain ⟨lt,why⟩:=actual b agrees r (readDraw z) l eq
       let leaf : Fin 4:=⟨l,lt⟩
       let w:=lookup p leaf
       have nextOld : ∀ u ∈ w::D,failed b u :=
         List.forall_mem_cons.mpr ⟨⟨p,rfl,why⟩,old⟩
       have no : ¬ hits b.target (line a b).good z:=fun hg ↦
         (law_of_gates agrees).failed _ _ _ eq ((hit a b z).mp hg).1
       refine charge a b h no leaf test.1 (permitted a d D ret p leaf test.2) ?_
       cases k with
       | zero =>
         right
         rw [charges]
         exact nextOld
       | succ k =>
         have cont : ¬ (3 < l∨j+1 > 25):=by omega
         have sond:=sound_retire ok p l
           (fun e ↦ (law_of_gates agrees).upper _ _ (e ▸ eq))
           (fun e ↦ (law_of_gates agrees).middle _ _ (e ▸ eq))
         simp only [z,x,r] at eq
         simp only [eq,if_neg cont] at stop
         exact ih (i+1) (j+1) k _ (w::D) (by omega) nextOld (extend d D ret p leaf) sond stop
   · simp only [p,z,x,r] at test
     simp only [if_neg test] at stop
     exact reject a b h (skipped a b ok test) (ih (i+1) j k d D length old ret ok stop)
end A156.Abort
end
end
section
noncomputable section
namespace A156.Run
open A156.Pattern A156.Leaves A156.Frequency A156.Trace A156.Sampling A156.Window A156.Weights A156.Flow
open A156.Paid (Message)
open A156.Retire A156.Ceiling
open scoped Classical
variable {M : Type} (s : Signer M) (sk : Secret) (a : Atlas) (b : Sheet)
def Available (g : World) : Prop :=
 ∃ rows top,(play g (table s (seedOf sk))).2=(rows,some top) ∧
  top.target=b.target ∧
  (∀ m,saltOf (g (secretMsg (prfOf sk) m))=b.salt0 m) ∧
  Agrees g b.gates (attempt s (seedOf sk) rows top)
def Missing (g : World) := ∃ m,(play g (sign s sk m)).2=none
theorem no_digest (m : Message) (g : World)
  (no : Abort.empty a b g (probes (line a b) m 0 (2^26))) :
  Fuel.out (line a b) m g:=by
 intro i hi
 exact no _ (List.mem_map.mpr ⟨i,List.mem_range'_1.mpr ⟨Nat.zero_le _,by simpa⟩,rfl⟩)
theorem alternatives (g : World) (ok : Available s sk b g) (m : Message)
  (stop : (play g (sign s sk m)).2=none) :
  Fuel.out (line a b) m g ∨
  charges (menu a) (line a b) (failed b) g (probes (line a b) m 0 (2^26)) 26 []:=by
 obtain ⟨rows,top,found,tar,starts,agrees⟩:=ok
 rw [sign,sign_result s g sk m rows top _ found,tar,starts,encoded,Option.map_eq_none_iff] at stop
 have link:=Abort.link a b g m _ agrees (2^26) 0 0 25 ⟨[],[]⟩ []
  rfl (by simp) (by simp [protectedBy]) (sound_empty _) stop
 exact Or.imp (no_digest a b m g) id link
variable {B : Type} (xs : List World) (tag : World→ B) (tab : B→ Sheet) (good : B→ Prop)
def Separate : Prop :=
 ∀ g h,(∀ x,(∀ r m,x ≠ hashMsg r m)→ g x=h x)→ tag g=tag h
def Uniform : Prop :=
 ∀ j,good j→ ∀ m i,i < 2^26→ Balanced xs ((line a (tab j)).key m i)
theorem fresh (sep : Separate tag) (uni : Uniform a xs tab good) :
   ∀ j,good j→ Fuel.FreshLine (line a (tab j)) xs (fun g ↦ tag g=j):=by
 intro j ok msg i hi
 refine ⟨uni j ok msg i hi,?_,?_⟩
 · intro g u v
   have e:=sep (swap ((line a (tab j)).key msg i) u v g) g
     (fun x away ↦ off g u v (away _ _))
   exact iff_of_eq (congrArg (fun t ↦ t=j) e)
 · intro k hk eq
   have e:=no_repeat ((tab j).salt0 msg) msg (Nat.lt_trans hk hi) hi eq
   omega
def exhausted (g : World) :=
 good (tag g) ∧ ∃ m,Fuel.out (line a (tab (tag g))) m g
def rejected (g : World) :=
 ∃ m,capped (menu a) tag (fun j ↦ line a (tab j)) (fun j ↦ failed (tab j)) good m g
theorem classify (ok : ∀ g ∈ xs,good (tag g)→ Available s sk (tab (tag g)) g) :
   mass xs (fun g ↦ good (tag g)∧Missing s sk g) ≤
     mass xs (exhausted a tag tab good) + mass xs (rejected a tag tab good):=by
 apply Nat.le_trans _ (Counts.union _ _)
 apply List.countP_mono_left
 intro g hg
 simp only [decide_eq_true_eq]
 rintro ⟨e,m,h⟩
 rcases alternatives s sk a _ g (ok g hg e) m h with miss | cap
 · exact .inl ⟨e,m,miss⟩
 · exact .inr ⟨m,e,cap⟩
end A156.Run
end
end
section
namespace A156.Numbers
open A156.Leaves A156.Sampling A156.Rounds
def nx (l : Fin 4) : Nat :=
 match l with
 | 0=>0xc41857aa4359a5fad3fbaa6fae2d | 1=>0xb95714e13c5425c951829c453708 | 2=>0xc8f599a62f8ba8814e24efb94e1b | _=>0xa0746084304fbb4d0189825df491
def ns (l : Fin 4) : Nat :=
 match l with
 | 0=>0xc401414490310b267633f2d86d0f | 1=>0xb90aa18dfae16f40d7e90277abe4 | 2=>0xc8ddbbed8b5e85b79dc51fbef93e | _=>0xa012310f0957b19761a0f77f4aa7
def bits (l : Fin 4) : Nat :=
 match l with
 | 0=>19
 | 1=>23
 | 2=>28
 | _=>34
def denom (l : Fin 4) : Nat :=
 match l with
 | 0=>2^19
 | 1=>2^23
 | 2=>2^28
 | _=>1019*2^24
def den (l : Fin 4):=denom l * nx l ^ 14
def num (l : Fin 4):=nx l ^ 14 + denom l * (nx l - ns l)^14
def z : Nat:=2826625351680
def c : Nat:=6199818
theorem leaf : ∀ l : Fin 4,0 < den l∧z * num l ≤ price l * den l:=by decide +kernel
theorem unit_price : unitMass=0x30fccce235511bcdf5e5e6d4606f07a8000000000000000000:=by decide +kernel
theorem conservative_slots : 2296633098240 * unitMass ≤ 2^256:=by decide +kernel
theorem conservative_fuel :
  2^585*bound (2^1024) (2^256) (2^256-2296633098240*unitMass) 26 ≤ 2^1024:=by decide +kernel
end A156.Numbers
end
section
noncomputable section
namespace A156.Products
open A156.Numbers A156.Leaves A156.Pattern A156.Frequency
open scoped Classical
def mult (f : Fin 4→ Nat) : List Leaf→ Nat
 | []=>1
 | w::D=>(if w ∈ D then 1 else f w.1) * mult f D
end A156.Products
end
end
section
noncomputable section
namespace A156.Census
open A156.Leaves A156.Pattern A156.Sampling A156.Weights A156.Sums A156.Flow
open scoped Classical
def total : Nat:=107139301376
def encode (p : Position):=p.f0.val + 512*p.f1.val + 507904*p.f2.val + 260046848*p.f3.val
def decode (n : Nat) : Position :=
 ⟨⟨n%512,by omega⟩, ⟨n/512%992,by omega⟩,
   ⟨n/507904%512,by omega⟩,⟨n/260046848%412,by omega⟩⟩
theorem encode_lt (p : Position) : encode p < total:=by unfold encode total; omega
theorem right_inv (i : Nat) (h : i < total) : encode (decode i)=i:=by
 unfold total at h
 simp only [encode,decode]
 omega
theorem left_inv (p : Position) : decode (encode p)=p:=by
 cases p
 simp only [decode,encode]
 congr 1 <;> exact Fin.ext (by simp only; omega)
theorem exists_atlas : Nonempty Atlas:=by
 obtain ⟨ps,nd,inc⟩:=Counts.names ((List.range total).map decode)
 have cover (p : Position) : p ∈ ps :=
  inc _ (List.mem_map.mpr ⟨encode p,List.mem_range.mpr (encode_lt p),left_inv p⟩)
 obtain ⟨ws,dis,mem⟩:=Counts.names (ps.flatMap fun p ↦ (List.finRange 4).map (lookup p))
 exact ⟨ps,nd,cover,ws,dis,fun p l ↦ mem _ (List.mem_flatMap.mpr
  ⟨p,cover p,List.mem_map.mpr ⟨l,List.mem_finRange _,rfl⟩⟩)⟩
variable (a : Atlas)
theorem size : total ≤ a.ps.length:=by
 have sub : List.range total ⊆ a.ps.map encode:=by
  intro n hn
  exact List.mem_map.mpr ⟨decode n,a.all _,right_inv n (List.mem_range.mp hn)⟩
 simpa only [List.length_map,List.length_range] using
  (List.nodup_range.length_le_of_subset sub)
theorem bounds (ps : List Position) :
  25 * ps.length ≤ totalWeight ps∧totalWeight ps ≤ 36 * ps.length:=by
 induction ps with
 | nil=>simp [totalWeight]
 | cons p ps ih =>
  have lo : 25 ≤ slots p∧slots p ≤ 36:=by
   unfold slots Sampling.weight
   split <;> split <;> decide
  change 25 * (ps.length + 1) ≤ slots p + totalWeight ps ∧
   slots p + totalWeight ps ≤ 36 * (ps.length + 1)
  omega
theorem base_weight : 2678482534400 ≤ totalWeight a.ps :=
 Nat.le_trans (Nat.mul_le_mul_left 25 (size a)) (bounds a.ps).1
theorem single_weight (w : Leaf) : wt (menu a) w ≤ 9361686528:=by
 let ps:=(menu a).paths w
 let f:=fun p : Position ↦ p.f0.val + 512*p.f1.val + 507904*p.f2.val
 have hlen : ps.length ≤ 260046848:=by
   apply Space.card ps ((menu a).nd _) f
   · intro p _
     unfold f
     omega
   · intro p hp q hq eq
     have same : lookup p w.1=lookup q w.1 :=
       ((Leaves.mem a _ _).mp hp).trans ((Leaves.mem a _ _).mp hq).symm
     have e : w.1=0∨w.1=1∨w.1=2∨w.1=3:=by omega
     have top : p.f3.val=q.f3.val:=by
       rcases e with h|h|h|h <;> simp [lookup,h,treeAt,leafAt] at same <;> omega
     rw [← left_inv p,← left_inv q]
     exact congrArg decode (by unfold f at eq; unfold encode; omega)
 exact Nat.le_trans (bounds ps).2 (Nat.mul_le_mul_left 36 hlen)
end A156.Census
end
end
section
noncomputable section
namespace A156.Loss
open A156.Leaves A156.Pattern A156.Sampling A156.Weights A156.Sums A156.Flow A156.Retire
open scoped Classical
theorem part {A : Type} (xs : List A) (f : A→ Nat) (x : A) (h : x ∈ xs) :
    f x ≤ sum xs f:=by
  induction xs with
  | nil=>contradiction
  | cons a xs ih =>
    change f x ≤ f a + sum xs f
    rcases List.mem_cons.mp h with e | e
    · subst a
      exact Nat.le_add_right ..
    · exact Nat.le_trans (ih e) (Nat.le_add_left ..)
variable (a : Atlas) (b : Sheet)
def lost (p : Position):=if keep b.gates p then 0 else slots p
def missing (D : List Leaf) (w : Leaf) :=
 if w ∉ D∧failed b w then wt (menu a) w else 0
def cost (w : Leaf) (p : Position) :=
 if failed b w then (if lookup p w.1=w then slots p else 0) else 0
theorem witness (p : Position) (reject : ¬ keep b.gates p) :
   ∃ l : Fin 4,failed b (lookup p l):=by
 have e : ∃ l : Fin 4,code b.gates p=some l.val:=by
   unfold keep code at reject
   unfold code
   split
   · split
     · split
       · split
         · simp_all
         · exact ⟨3,rfl⟩
       · exact ⟨2,rfl⟩
     · exact ⟨1,rfl⟩
   · exact ⟨0,rfl⟩
 obtain ⟨l,h⟩:=e
 exact ⟨l,p,rfl,h⟩
theorem lost_le (p : Position) : lost b p ≤ sum a.ws (fun w ↦ cost b w p):=by
 by_cases why : keep b.gates p
 · simp [lost,why]
 · obtain ⟨l,h⟩:=witness b p why
   have q:=part a.ws (fun w ↦ cost b w p) _ (a.full p l)
   have eq : lost b p=cost b (lookup p l) p:=by
     simp only [lost,if_neg why,cost,if_pos h]
     exact (if_pos rfl).symm
   exact Nat.le_trans (Nat.le_of_eq eq) q
theorem full (ps : List Position) :
  totalWeight ps=totalWeight (ps.filter fun p ↦ decide (keep b.gates p)) + sum ps (lost b):=by
 induction ps with
 | nil=>rfl
 | cons p ps ih =>
  by_cases h : keep b.gates p <;>
   simp [totalWeight,sum,lost,h] at ih ⊢ <;> omega
theorem pay (w : Leaf) : sum a.ps (fun p ↦ cost b w p)=missing a b [] w:=by
 by_cases bad : failed b w
 · simp only [cost,if_pos bad,missing,List.not_mem_nil,not_false_eq_true,true_and]
   exact (slab_weight a.ps w).symm
 · simp [cost,missing,bad,zero]
theorem cover : 2678482534400 ≤ totalWeight (line a b).good + sum a.ws (missing a b []):=by
 have h:=Census.base_weight a
 rw [full b] at h
 apply Nat.le_trans h
 apply Nat.add_le_add_left
 have bound:=Sums.le a.ps _ _ (fun p _ ↦ lost_le a b p)
 rw [exch] at bound
 simpa only [pay] using bound
end A156.Loss
end
end
section
noncomputable section
namespace A156.Tiers
open A156.Leaves A156.Pattern A156.Frequency A156.Sampling A156.Weights
open A156.Flow A156.Retire A156.Loss
open scoped Classical
variable (a : Atlas) (b : Sheet)
def eligible (D : List Leaf) (l : Fin 4) (w : Leaf) : Prop :=
 w.1=l∧failed b w∧legal (menu a) D w
def count (D : List Leaf) (l : Fin 4):=mass a.ws (eligible a b D l)
def level (w : Leaf):=if w.1=2 then 4 else if w.1=3 then 14 else 0
def power (D : List Leaf):=4 * count a b D 2 + 14 * count a b D 3
def light (D : List Leaf) :=
 count a b D 0 < 600000∧count a b D 1 < 180 ∧
 count a b D 2 < 16∧count a b D 3 < 6
variable (D : List Leaf) (w : Leaf)
theorem down (l : Fin 4) (v : Leaf) (h : eligible a b (w::D) l v) :
  eligible a b D l v :=
 ⟨h.1,h.2.1,Or.imp_left (fun n m ↦ n (List.mem_cons.mpr (.inr m))) h.2.2⟩
theorem mono (l : Fin 4) : count a b (w::D) l ≤ count a b D l :=
 Counts.mono (down a b D w l)
theorem preserve (h : light a b D) : light a b (w::D) :=
 ⟨Nat.lt_of_le_of_lt (mono a b D w 0) h.1,Nat.lt_of_le_of_lt (mono a b D w 1) h.2.1,
  Nat.lt_of_le_of_lt (mono a b D w 2) h.2.2.1,Nat.lt_of_le_of_lt (mono a b D w 3) h.2.2.2⟩
theorem strict (hw : w ∈ a.ws) (bad : failed b w) (law : legal (menu a) D w)
   (l : Fin 4) (hi : 2 ≤ l.val) (e : w.1=l) :
   count a b (w::D) l + 1 ≤ count a b D l:=by
 let p:=eligible a b (w::D) l
 let q:=fun v ↦ v=w
 have hit : 1 ≤ mass a.ws q:=by
   rw [← Sums.ind]
   have h:=part a.ws (fun v ↦ @ite Nat (q v) (Classical.propDecidable _) 1 0) w hw
   rw [if_pos (show q w from rfl)] at h
   exact h
 have dis : ∀ v,p v→ q v→ False:=by
   intro v hv eq
   change v=w at eq
   subst v
   rcases hv.2.2 with no | rep
   · exact no List.mem_cons_self
   · change w.1.val < 2 at rep
     omega
 change mass a.ws p + 1 ≤ _
 apply Nat.le_trans (Nat.add_le_add_left hit _)
 rw [← mass_sum _ _ _ dis]
 apply Counts.mono
 intro v hv
 rcases hv with h | h
 · exact down a b D w l v h
 · change v=w at h
   exact h.symm ▸ (show eligible a b D l w from ⟨e,bad,law⟩)
theorem drop (hw : w ∈ a.ws) (bad : failed b w) (law : legal (menu a) D w) :
   level w + power a b (w::D) ≤ power a b D:=by
 have eq:=mono a b D w 2
 have eq' := mono a b D w 3
 unfold level power
 split
 · rename_i e
   have h:=strict a b D w hw bad law 2 (by decide) e
   omega
 · split
   · rename_i e
     have h:=strict a b D w hw bad law 3 (by decide) e
     omega
   · omega
end A156.Tiers
end
end
section
noncomputable section
namespace A156.Tolls
open A156.Leaves A156.Pattern A156.Frequency A156.Sampling A156.Weights A156.Sums
open A156.Flow A156.Retire A156.Tiers
open scoped Classical
variable (a : Atlas) (b : Sheet) (D : List Leaf) (w : Leaf)
theorem small (l : Fin 4) (e : w.1=l) (up : l=0∨l=2) :
   wt (menu a) w ≤ (if l=0 then 1 else 507904) * 36:=by
 let ps:=(menu a).paths w
 let f:=fun p : Position ↦ if l=0 then 0 else p.f0.val + 512*p.f1.val
 have len : ps.length ≤ if l=0 then 1 else 507904:=by
   apply Space.card ps ((menu a).nd _) f
   · intro p _
     unfold f
     split <;> omega
   · intro p hp q hq eq
     have same : lookup p w.1=lookup q w.1 :=
       ((Leaves.mem a _ _).mp hp).trans ((Leaves.mem a _ _).mp hq).symm
     rw [← Census.left_inv p,← Census.left_inv q]
     apply congrArg Census.decode
     unfold Census.encode
     rcases up with h|h <;> simp [lookup,e,h,treeAt,leafAt,f] at same eq <;> omega
 rw [Nat.mul_comm]
 exact Nat.le_trans (Census.bounds ps).2 (Nat.mul_le_mul_left _ len)
def raw (w : Leaf) : Nat:=if w.1=0 then 36 else if w.1=1 then 18432 else
 if w.1=2 then 18284544 else 9361686528
def toll (w : Leaf) : Nat:=if w.1=0 then 36 else if w.1=1 then 18432 else
 if w.1=2 then 1142784 else 571392
theorem cost : wt (menu a) w ≤ raw w:=by
 have e : w.1=0∨w.1=1∨w.1=2∨w.1=3:=by omega
 rcases e with e|e|e|e <;> simp [raw,e]
 · exact small a w 0 e (.inl rfl)
 · exact low_weight a w (by change w.1.val < 2; omega)
 · exact small a w 2 e (.inr rfl)
 · exact Census.single_weight a w
theorem discount : raw w=toll w * 2^level w:=by
 have e : w.1=0∨w.1=1∨w.1=2∨w.1=3:=by omega
 rcases e with e|e|e|e <;> simp [raw,toll,level,e]
def bill (f : Leaf→ Nat):=if failed b w∧legal (menu a) D w then f w else 0
def one (l : Fin 4) := @ite Nat (eligible a b D l w) (Classical.propDecidable _) 1 0
theorem delta (l : Fin 4) : sum a.ws (fun v ↦ one a b D v l)=count a b D l :=
 ind a.ws (eligible a b D l)
theorem raw_one : bill a b D w raw =
  36 * one a b D w 0 + 18432 * one a b D w 1 + 18284544 * one a b D w 2 + 9361686528 * one a b D w 3:=by
 have e : w.1=0∨w.1=1∨w.1=2∨w.1=3:=by omega
 rcases e with e|e|e|e <;> by_cases h : failed b w∧legal (menu a) D w <;>
  simp [bill,raw,one,Tiers.eligible,e,h]
theorem raw_sum : sum a.ws (fun v ↦ bill a b D v raw) =
  36 * count a b D 0 + 18432 * count a b D 1 + 18284544 * count a b D 2 + 9361686528 * count a b D 3:=by
 simp only [raw_one,Sums.add,← times,delta]
theorem toll_one : bill a b D w toll =
  36 * one a b D w 0 + 18432 * one a b D w 1 + 1142784 * one a b D w 2 + 571392 * one a b D w 3:=by
 have e : w.1=0∨w.1=1∨w.1=2∨w.1=3:=by omega
 rcases e with e|e|e|e <;> by_cases h : failed b w∧legal (menu a) D w <;>
  simp [bill,toll,one,Tiers.eligible,e,h]
theorem toll_sum : sum a.ws (fun v ↦ bill a b D v toll) =
  36 * count a b D 0 + 18432 * count a b D 1 + 1142784 * count a b D 2 + 571392 * count a b D 3:=by
 simp only [toll_one,Sums.add,← times,delta]
theorem cost_sum (h : light a b D) :
  sum a.ws (fun v ↦ bill a b D v toll) ≤ 45000000:=by
 rw [toll_sum]
 unfold light at h
 omega
theorem retain (h : light a b []) : 2296633098240 ≤ totalWeight (line a b).good:=by
 have bound : sum a.ws (Loss.missing a b []) ≤ sum a.ws (fun v ↦ bill a b [] v raw):=by
  apply Sums.le
  intro v _
  have ok : legal (menu a) [] v := .inl (by simp)
  by_cases bad : failed b v <;> simp [Loss.missing,bill,bad,ok]
  exact cost a v
 rw [raw_sum] at bound
 have q:=Loss.cover a b
 unfold light at h
 omega
end A156.Tolls
end
end
section
noncomputable section
namespace A156.MaskFloor
open A156.Sampling A156.Weights A156.Sums A156.Frequency
open A156.Leaves A156.Pattern A156.Flow A156.Retire A156.Tiers
open scoped Classical
def decodeRegion (i j n : Nat) : Position :=
 let c:=n % 262144
 let q:=n / 262144
 let w1:=992 - i
 ⟨⟨c % 512, by omega⟩,
  ⟨(i + q % w1) % 992,by omega⟩,
  ⟨c / 512 % 512,by omega⟩,
  ⟨(j + q / w1) % 412,by omega⟩⟩
theorem decodeRegion_mem {i j n : Nat} (hi : i < 992) (hj : j < 412)
    (hn : n < 262144 * ((992 - i) * (412 - j))) :
    Space.region i j (decodeRegion i j n)∧Space.addr i j (decodeRegion i j n)=n:=by
  have hw1 : 0 < 992 - i:=by omega
  have hq : n / 262144 < (992 - i) * (412 - j):=by
    have : 0 < 262144:=by decide
    omega
  have hq_div : n / 262144 / (992 - i) < 412 - j :=
    Nat.div_lt_of_lt_mul hq
  have hq_mod : n / 262144 % (992 - i) < 992 - i:=Nat.mod_lt _ hw1
  have hf1_lt : i + n / 262144 % (992 - i) < 992:=by omega
  have hf3_lt : j + n / 262144 / (992 - i) < 412:=by omega
  have hc_div : n % 262144 / 512 < 512:=by omega
  have hdivmod : (n / 262144) % (992 - i) + (992 - i) * ((n / 262144) / (992 - i))=n / 262144:=by
    have h:=Nat.div_add_mod (n / 262144) (992 - i)
    omega
  constructor
  · unfold Space.region decodeRegion
    dsimp only
    rw [Nat.mod_eq_of_lt hf1_lt,Nat.mod_eq_of_lt hf3_lt]
    exact ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩
  · unfold Space.addr Space.cell decodeRegion
    dsimp only
    rw [Nat.mod_eq_of_lt hf1_lt,Nat.mod_eq_of_lt hf3_lt,Nat.mod_eq_of_lt hc_div,
        Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,hdivmod]
    omega
theorem region_exact (a : Atlas) {i j : Nat} (hi : i < 992) (hj : j < 412) :
    mass a.ps (Space.region i j)=262144 * ((992 - i) * (412 - j)):=by
  apply Nat.le_antisymm (Space.cells a.ps a.nd i j)
  rw [mass,List.countP_eq_length_filter]
  let M:=262144 * ((992 - i) * (412 - j))
  have sub : List.range M ⊆
      (a.ps.filter fun p=>decide (Space.region i j p)).map (Space.addr i j):=by
    intro n hn
    have hlt : n < M:=List.mem_range.mp hn
    obtain ⟨hreg,haddr⟩:=decodeRegion_mem hi hj hlt
    refine List.mem_map.mpr ⟨decodeRegion i j n,?_,haddr⟩
    exact List.mem_filter.mpr ⟨a.all _,decide_eq_true hreg⟩
  simpa only [List.length_map,List.length_range] using
    List.nodup_range.length_le_of_subset sub
theorem atlas_totalWeight (a : Atlas) : totalWeight a.ps=2826625351680:=by
 rw [Space.expansion]
 rw [region_exact a (by decide) (by decide),
     region_exact a (by decide) (by decide),
     region_exact a (by decide) (by decide),
     region_exact a (by decide) (by decide)]
def penalty : Fin 4→ Nat
 | 0=>36
 | 1=>18432
 | 2=>15335424
 | 3=>7851737088
private theorem slots_le_30_add_6 (ps : List Position) :
   totalWeight ps ≤ 30 * ps.length + 6 * mass ps (fun p=>960 ≤ p.f1.val):=by
 induction ps with
 | nil=>simp [totalWeight,mass]
 | cons p ps ih =>
   simp only [totalWeight,List.map_cons,List.sum_cons,List.length_cons,
     mass,List.countP_cons] at ih ⊢
   by_cases h1 : 960 ≤ p.f1.val
   · have hs : slots p ≤ 36:=by
       unfold slots Sampling.weight
       split <;> split <;> decide
     simp only [h1,decide_true,ite_true]
     omega
   · have hs : slots p ≤ 30:=by
       unfold slots Sampling.weight
       have hlt : p.f1.val < 960:=by omega
       simp only [hlt,ite_true]
       split <;> decide
     simp only [h1,decide_false,Bool.false_eq_true,ite_false]
     omega
private theorem slab_layer2_bounds (a : Atlas) (w : Leaf) (hw : w.1=2) :
   ((menu a).paths w).length ≤ 507904 ∧
   mass ((menu a).paths w) (fun p=>960 ≤ p.f1.val) ≤ 16384:=by
 let ps:=(menu a).paths w
 have hsame : ∀ p ∈ ps,∀ q ∈ ps,p.f2=q.f2∧p.f3=q.f3:=by
   intro p hp q hq
   have eq:=((Leaves.mem a p w).mp hp).trans ((Leaves.mem a q w).mp hq).symm
   simp only [lookup,hw,treeAt,leafAt] at eq
   have h1 : p.f3.val=q.f3.val:=by
     have:=congrArg (fun x=>x.2.1) eq
     simpa using this
   have h2 : p.f2.val=q.f2.val:=by
     have:=congrArg (fun x=>x.2.2) eq
     simpa using this
   exact ⟨Fin.ext h2,Fin.ext h1⟩
 constructor
 · apply Space.card ps ((menu a).nd w) (fun p=>p.f0.val + 512 * p.f1.val) 507904
   · intro p _
     have:=p.f0.isLt
     have:=p.f1.isLt
     omega
   · intro p hp q hq eq
     obtain ⟨h2,h3⟩:=hsame p hp q hq
     have:=p.f0.isLt; have:=q.f0.isLt
     have h0 : p.f0=q.f0:=Fin.ext (by omega)
     have h1 : p.f1=q.f1:=Fin.ext (by omega)
     cases p; cases q
     simp only at h0 h1 h2 h3
     rw [h0,h1,h2,h3]
 · rw [mass,List.countP_eq_length_filter]
   apply Space.card _ (List.Pairwise.filter _ ((menu a).nd w))
     (fun p=>p.f0.val + 512 * (p.f1.val - 960)) 16384
   · intro p hp
     have hge : 960 ≤ p.f1.val:=by simpa using (List.mem_filter.mp hp).2
     have:=p.f0.isLt
     have:=p.f1.isLt
     omega
   · intro p hp q hq eq
     have hp_ps : p ∈ ps:=(List.mem_filter.mp hp).1
     have hq_ps : q ∈ ps:=(List.mem_filter.mp hq).1
     have hp_ge : 960 ≤ p.f1.val:=by simpa using (List.mem_filter.mp hp).2
     have hq_ge : 960 ≤ q.f1.val:=by simpa using (List.mem_filter.mp hq).2
     obtain ⟨h2,h3⟩:=hsame p hp_ps q hq_ps
     have:=p.f0.isLt; have:=q.f0.isLt
     have h0 : p.f0=q.f0:=Fin.ext (by omega)
     have h1 : p.f1=q.f1:=Fin.ext (by omega)
     cases p; cases q
     simp only at h0 h1 h2 h3
     rw [h0,h1,h2,h3]
private theorem slab_layer3_bounds (a : Atlas) (w : Leaf) (hw : w.1=3) :
   ((menu a).paths w).length ≤ 260046848 ∧
   mass ((menu a).paths w) (fun p=>960 ≤ p.f1.val) ≤ 8388608:=by
 let ps:=(menu a).paths w
 have hsame : ∀ p ∈ ps,∀ q ∈ ps,p.f3=q.f3:=by
   intro p hp q hq
   have eq:=((Leaves.mem a p w).mp hp).trans ((Leaves.mem a q w).mp hq).symm
   simp only [lookup,hw,treeAt,leafAt] at eq
   have h3 : p.f3.val=q.f3.val:=by
     have:=congrArg (fun x=>x.2.2) eq
     simpa using this
   exact Fin.ext h3
 constructor
 · apply Space.card ps ((menu a).nd w)
     (fun p=>p.f0.val + 512 * p.f1.val + 507904 * p.f2.val) 260046848
   · intro p _
     have:=p.f0.isLt; have:=p.f1.isLt; have:=p.f2.isLt
     omega
   · intro p hp q hq eq
     have h3:=hsame p hp q hq
     have:=p.f0.isLt; have:=q.f0.isLt
     have:=p.f1.isLt; have:=q.f1.isLt
     have:=p.f2.isLt; have:=q.f2.isLt
     have h0 : p.f0=q.f0:=Fin.ext (by omega)
     have h1 : p.f1=q.f1:=Fin.ext (by omega)
     have h2 : p.f2=q.f2:=Fin.ext (by omega)
     cases p; cases q
     simp only at h0 h1 h2 h3
     rw [h0,h1,h2,h3]
 · rw [mass,List.countP_eq_length_filter]
   apply Space.card _ (List.Pairwise.filter _ ((menu a).nd w))
     (fun p=>p.f0.val + 512 * (p.f1.val - 960) + 16384 * p.f2.val) 8388608
   · intro p hp
     have hge : 960 ≤ p.f1.val:=by simpa using (List.mem_filter.mp hp).2
     have:=p.f0.isLt; have:=p.f1.isLt; have:=p.f2.isLt
     omega
   · intro p hp q hq eq
     have hp_ps : p ∈ ps:=(List.mem_filter.mp hp).1
     have hq_ps : q ∈ ps:=(List.mem_filter.mp hq).1
     have hp_ge : 960 ≤ p.f1.val:=by simpa using (List.mem_filter.mp hp).2
     have hq_ge : 960 ≤ q.f1.val:=by simpa using (List.mem_filter.mp hq).2
     have h3:=hsame p hp_ps q hq_ps
     have:=p.f0.isLt; have:=q.f0.isLt
     have:=p.f1.isLt; have:=q.f1.isLt
     have:=p.f2.isLt; have:=q.f2.isLt
     have h0 : p.f0=q.f0:=Fin.ext (by omega)
     have h1 : p.f1=q.f1:=Fin.ext (by omega)
     have h2 : p.f2=q.f2:=Fin.ext (by omega)
     cases p; cases q
     simp only at h0 h1 h2 h3
     rw [h0,h1,h2,h3]
theorem slab_weight_le_penalty (a : Atlas) (w : Leaf) : wt (menu a) w ≤ penalty w.1:=by
 have e : w.1=0∨w.1=1∨w.1=2∨w.1=3:=by omega
 rcases e with e | e | e | e
 · rw [e]; exact Tolls.small a w 0 e (.inl rfl)
 · rw [e]; exact Leaves.low_weight a w (by change w.1.val < 2; omega)
 · rw [e]
   obtain ⟨h1,h2⟩:=slab_layer2_bounds a w e
   have h3:=slots_le_30_add_6 ((menu a).paths w)
   change totalWeight ((menu a).paths w) ≤ 15335424
   omega
 · rw [e]
   obtain ⟨h1,h2⟩:=slab_layer3_bounds a w e
   have h3:=slots_le_30_add_6 ((menu a).paths w)
   change totalWeight ((menu a).paths w) ≤ 7851737088
   omega
theorem exact_cover (a : Atlas) (b : Sheet) :
  2826625351680 ≤ totalWeight (line a b).good + sum a.ws (Loss.missing a b []):=by
 have h:=atlas_totalWeight a
 rw [Loss.full b] at h
 rw [← h]
 apply Nat.add_le_add_left
 have bound:=Sums.le a.ps _ _ (fun p _=>Loss.lost_le a b p)
 rw [Sums.exch] at bound
 simpa only [Loss.pay] using bound
theorem missing_le_penalty_sum (a : Atlas) (b : Sheet) :
   sum a.ws (Loss.missing a b []) ≤
     36 * Tiers.count a b [] 0 + 18432 * Tiers.count a b [] 1 +
     15335424 * Tiers.count a b [] 2 + 7851737088 * Tiers.count a b [] 3:=by
 have hpoint : ∀ w ∈ a.ws,
     Loss.missing a b [] w ≤
       36 * Tolls.one a b [] w 0 + 18432 * Tolls.one a b [] w 1 +
       15335424 * Tolls.one a b [] w 2 + 7851737088 * Tolls.one a b [] w 3:=by
   intro w _
   have hok : legal (menu a) [] w := .inl (by simp)
   have hpen:=slab_weight_le_penalty a w
   have e : w.1=0∨w.1=1∨w.1=2∨w.1=3:=by omega
   by_cases hbad : failed b w
   · rcases e with e | e | e | e <;>
       simp [Loss.missing,Tolls.one,Tiers.eligible,hbad,hok,e] at hpen ⊢ <;>
       exact hpen
   · simp [Loss.missing,Tolls.one,Tiers.eligible,hbad]
 have hsum:=Sums.le a.ws _ _ hpoint
 simp only [Sums.add,← Sums.times,Tolls.delta] at hsum
 exact hsum
theorem retained_add_penalties (a : Atlas) (b : Sheet) :
   2826625351680 ≤ totalWeight (line a b).good +
     (36 * Tiers.count a b [] 0 + 18432 * Tiers.count a b [] 1 +
      15335424 * Tiers.count a b [] 2 + 7851737088 * Tiers.count a b [] 3) :=
 Nat.le_trans (exact_cover a b) (Nat.add_le_add_left (missing_le_penalty_sum a b) _)
private theorem perm_sum_eq {xs ys : List Nat} (h : xs.Perm ys) : xs.sum=ys.sum:=by
  induction h with
  | nil=>rfl
  | cons x _ ih=>simp [ih]
  | swap x y l=>simp; omega
  | trans _ _ ih1 ih2=>exact ih1.trans ih2
private theorem totalWeight_filter_le (E : List Position) (P : Position→ Bool) :
  totalWeight (E.filter P) ≤ totalWeight E:=by
 induction E with
 | nil=>simp [totalWeight]
 | cons p ps ih =>
  cases h : P p <;> simp [totalWeight,h] at ih ⊢ <;> omega
theorem totalWeight_good_le_of_cover (a : Atlas) (b : Sheet) (E : List Position)
  (nd : E.Nodup) (cov : ∀ p,keep b.gates p→ p ∈ E) :
  totalWeight (line a b).good ≤ totalWeight E:=by
 let P : Position→ Bool:=fun p=>decide (keep b.gates p)
 have hperm : (line a b).good.Perm (E.filter P):=by
  apply (List.perm_ext_iff_of_nodup (line a b).unique (List.Pairwise.filter _ nd)).mpr
  intro p
  simp only [line,P,List.mem_filter,a.all p,true_and,decide_eq_true_eq]
  exact ⟨fun hk=>⟨cov p hk,hk⟩,And.right⟩
 have heq : totalWeight (line a b).good=totalWeight (E.filter P) :=
  perm_sum_eq (hperm.map slots)
 rw [heq]
 exact totalWeight_filter_le E P
end A156.MaskFloor
end
end
section
noncomputable section
namespace A156.Potential
open A156.Leaves A156.Pattern A156.Frequency A156.Sums A156.Retire A156.Tiers A156.Tolls
open scoped Classical
variable (a : Atlas) (b : Sheet) (D : List Leaf) (w : Leaf)
theorem void (n : Nat) (h : ¬∀ u ∈ D,failed b u) :
  score (menu a) (failed b) n D=0:=by
 induction n generalizing D with
 | zero=>rw [score,if_neg h]
 | succ n ih =>
  have sub (v : Leaf) : score (menu a) (failed b) n (v::D)=0 :=
   ih _ (fun bad ↦ h (List.forall_mem_cons.mp bad).2)
  simp only [score,sub,Nat.mul_zero,Sums.zero]
def limit : Nat:=45000000
def weight:=2^power a b D
theorem amortized (hw : w ∈ a.ws) (bad : failed b w) (law : legal (menu a) D w) :
  wt (menu a) w * weight a b (w::D) ≤ toll w * weight a b D:=by
 have bound : 2^(level w + power a b (w::D)) ≤ 2^power a b D :=
  Nat.pow_le_pow_right (by decide) (drop a b D w hw bad law)
 apply Nat.le_trans (Nat.mul_le_mul_right _ (Tolls.cost a w))
 rw [discount,Nat.mul_assoc,weight,← Nat.pow_add]
 exact Nat.mul_le_mul_left _ bound
theorem cap (n : Nat) (h : light a b D) :
   score (menu a) (failed b) n D ≤ limit^n * weight a b D:=by
 induction n generalizing D with
 | zero =>
   rw [score,Nat.pow_zero,Nat.one_mul]
   split
   · exact Nat.two_pow_pos _
   · exact Nat.zero_le _
 | succ n ih =>
   rw [score,Nat.pow_succ,Nat.mul_comm (limit^n),Nat.mul_assoc]
   apply Nat.le_trans _ (Nat.mul_le_mul_right _ (cost_sum a b D h))
   rw [timesR]
   apply Sums.le
   intro v hv
   by_cases bad : failed b v
   · by_cases law : legal (menu a) D v
     · rw [fee,if_pos law,bill,if_pos (And.intro bad law)]
       apply Nat.le_trans (Nat.mul_le_mul_left _ (ih (v::D) (preserve a b D v h)))
       rw [Nat.mul_left_comm,Nat.mul_left_comm (toll v)]
       exact Nat.mul_le_mul_left _ (amortized a b D v hv bad law)
     · simp [fee,law]
   · have neq:=void a b (v::D) n (fun y ↦ bad (List.forall_mem_cons.mp y).1)
     simp [neq]
theorem split :
   weight a b D ≤ 2^(10 * count a b D 2) + 2^(25 * count a b D 3):=by
 unfold weight power
 by_cases h : 10*count a b D 2 ≤ 25*count a b D 3
 · apply Nat.le_trans _ (Nat.le_add_left ..)
   exact Nat.pow_le_pow_right (by decide) (by omega)
 · apply Nat.le_trans _ (Nat.le_add_right ..)
   exact Nat.pow_le_pow_right (by decide) (by omega)
end A156.Potential
end
end
section
noncomputable section
namespace A156.Pools
open A156.Leaves A156.Frequency A156.Sampling A156.Flow A156.Retire
open A156.Tiers A156.Numbers
open scoped Classical
def size (l : Fin 4) : Nat := match l with
  | 0=>107139301376 | 1=>209256448 | 2=>210944 | _=>412
def width (l : Fin 4) : Nat := match l with
  | 0=>512 | 1=>992 | 2=>512 | _=>412
def depth (l : Fin 4) : Nat := match l with
  | 0=>120 | 1=>100 | 2=>16 | _=>6
def index (l : Fin 4) (w : Leaf) :=
 if l=0 then w.2.2 + 512*(w.2.1%1024 + 992*(w.2.1/1024))
 else w.2.2 + width l*w.2.1
theorem idx (l : Fin 4) (p : Position) : index l (lookup p l) < size l:=by
 have e : l=0∨l=1∨l=2∨l=3:=by omega
 rcases e with rfl|rfl|rfl|rfl <;> simp [index,size,lookup,treeAt,leafAt,width] <;> omega
theorem unique (l : Fin 4) (p q : Position)
  (eq : index l (lookup p l)=index l (lookup q l)) : lookup p l=lookup q l:=by
 have e : l=0∨l=1∨l=2∨l=3:=by omega
 rcases e with rfl|rfl|rfl|rfl <;> simp [index,lookup,treeAt,leafAt,width] at eq ⊢ <;> omega
variable (a : Atlas)
def pool (l : Fin 4):=a.ws.filter fun w ↦ decide (∃ p,lookup p l=w)
theorem nd (l : Fin 4) : (pool a l).Nodup:=List.Pairwise.filter _ a.distinct
theorem pop (l : Fin 4) : (pool a l).length ≤ size l:=by
 apply Space.card _ (nd a l) (index l)
 · intro w hw
   obtain ⟨p,rfl⟩:=of_decide_eq_true (List.mem_filter.mp hw).2
   exact idx l p
 · intro v hv w hw
   obtain ⟨p,rfl⟩:=of_decide_eq_true (List.mem_filter.mp hv).2
   obtain ⟨q,rfl⟩:=of_decide_eq_true (List.mem_filter.mp hw).2
   exact unique l p q
theorem equal_count (b : Sheet) (l : Fin 4) :
   count a b [] l=mass (pool a l) (failed b):=by
 rw [Tiers.count,pool,mass,mass,List.countP_filter]
 apply List.countP_congr
 intro w _
 simp only [Bool.and_eq_true,decide_eq_true_eq]
 constructor
 · rintro ⟨e,f,_⟩
   exact ⟨f,by rw [← e]; exact ⟨f.choose,f.choose_spec.1⟩⟩
 · rintro ⟨f,⟨p,h⟩⟩
   exact ⟨congrArg Prod.fst h.symm,f,.inl (by simp)⟩
def drive (l : Fin 4) : Nat := match l with
  | 0=>205000 | 1=>25 | _=>1
def scale (l : Fin 4) : Nat := match l with
  | 0=>1 | 1=>1 | 2=>2^10 | _=>2^25
theorem cost : ∀ l : Fin 4,
  scale l * (num l * size l) ≤ den l * drive l:=by decide +kernel
def sameLayer {A : Type} (xs : List A) (view : A→ Sheet) : Prop :=
  ∀ l : Fin 4,∀ k ≤ depth l,∀ D : List Leaf,D.Nodup→ D ⊆ pool a l→ D.length=k→
    den l ^ k * mass xs (fun x ↦ ∀ w ∈ D,failed (view x) w) ≤ num l ^ k * xs.length
end A156.Pools
end
end
section
noncomputable section
namespace A156.Offer
open A156.Flow A156.Frequency A156.Sampling A156.Window A156.Trace A156.Numbers
open scoped Classical
def M:=(2:Nat)^144
def H:=95325
def reject (l : Layer):=nx l - ns l
def deficit (l : Layer):=M - H * ns l
def floor (l : Layer) : Nat :=
 match l with | 0=>775069 | 1=>1011686 | 2=>1114532 | _=>1697908
def least (l : Layer) : Nat :=
 match l with | 0=>775000 | 1=>993742 | 2=>1114464 | _=>1697819
theorem values : ∀ l : Layer,
  0 < nx l∧0 < ns l∧ns l < nx l∧H*nx l ≤ M ∧
  Usable.weight144 l .miss=M-H*nx l ∧
  Usable.weight144 l .refuse=H*reject l ∧
  Usable.weight144 l .take=H*ns l ∧
  (M-H*nx l)+H*reject l=deficit l ∧
  0 < least l∧least l ≤ floor l∧floor l ≤ limit l∧limit l < 2^21:=by
 decide +kernel
theorem mpos : 0 < M:=by decide
def times (up x y : Nat):=x*y/M + up
def approx (up a : Nat) : Nat→ Nat→ Nat
 | 0,_=>M
 | d+1,n =>
  let t:=approx up a d (n/2)
  let z:=times up t t
  if n%2=0 then z else times up z a
theorem mul_up {x X u y Y v : Nat} (f : M*x ≤ u*X) (g : M*y ≤ v*Y) :
    M * (x*y) ≤ times 1 u v * (X*Y):=by
  apply Nat.le_of_mul_le_mul_left _ mpos
  calc
    _=(M*x)*(M*y):=by ac_rfl
    _ ≤ u*X*(v*Y):=Nat.mul_le_mul f g
    _=u*v*(X*Y):=by ac_rfl
    _ ≤ M * times 1 u v * (X*Y) :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.lt_mul_div_succ _ mpos))
    _=_:=by ac_rfl
theorem mul_lo {x X u y Y v : Nat} (f : u*X ≤ M*x) (g : v*Y ≤ M*y) :
    times 0 u v * (X*Y) ≤ M * (x*y):=by
  apply Nat.le_of_mul_le_mul_left _ mpos
  calc
    _=M * times 0 u v * (X*Y):=by ac_rfl
    _ ≤ u*v*(X*Y):=Nat.mul_le_mul_right _ (Nat.mul_div_le (u*v) M)
    _=u*X*(v*Y):=by ac_rfl
    _ ≤ (M*x)*(M*y):=Nat.mul_le_mul f g
    _=_:=by ac_rfl
theorem sandwich (a d n : Nat) (h : n < 2^d) :
   approx 0 a d n * M^n ≤ M * a^n∧M*a^n ≤ approx 1 a d n * M^n:=by
 induction d generalizing n with
 | zero =>
   rw [Nat.pow_zero] at h
   rw [show n=0 by omega]
   simp [approx]
 | succ d ih =>
   rw [Nat.pow_succ] at h
   obtain ⟨lo,hi⟩:=ih (n/2) (by omega)
   have upper:=mul_up hi hi
   have lower:=mul_lo lo lo
   have one : M*a ≤ a*M:=Nat.le_of_eq (Nat.mul_comm ..)
   have two : a*M ≤ M*a:=Nat.le_of_eq (Nat.mul_comm ..)
   rcases (show n%2=0∨n%2=1 by omega) with e|e
   · simp only [approx,e,if_true]
     have pow (x : Nat) : x^n=x^(n/2)*x^(n/2):=by
       rw [← Nat.pow_add,show n/2+n/2=n by omega]
     rw [pow M,pow a]
     exact ⟨lower,upper⟩
   · simp only [approx,e,Nat.one_ne_zero,if_false]
     have pow (x : Nat) : x^n=x^(n/2)*x^(n/2)*x:=by
       rw [← Nat.pow_add,← Nat.pow_succ,show (n/2+n/2).succ=n by omega]
     rw [pow M,pow a]
     exact ⟨mul_lo lower two,mul_up upper one⟩
theorem price_check : ∀ l : Layer,
  denom l * approx 1 (deficit l) 21 (floor l) ≤ M ∧
  denom l * approx 1 (deficit l) 21 (least l) ≤ M ∧
  M < denom l * approx 0 (deficit l) 21 (least l-1):=by
 decide +kernel
theorem price_bound (l : Layer) (n : Nat) (size : n < 2^21)
  (ok : denom l * approx 1 (deficit l) 21 n ≤ M) :
  denom l * (deficit l)^n ≤ M^n:=by
 apply Nat.le_of_mul_le_mul_left _ mpos
 calc
  _=denom l * (M*(deficit l)^n):=by ac_rfl
  _ ≤ denom l * (approx 1 (deficit l) 21 n * M^n) :=
   Nat.mul_le_mul_left _ (sandwich _ _ _ size).2
  _=denom l * approx 1 (deficit l) 21 n * M^n:=by ac_rfl
  _ ≤ M * M^n:=Nat.mul_le_mul_right _ ok
theorem range_ok : ∀ l : Layer,least l ≤ floor l∧floor l ≤ limit l∧limit l < 2^21:=by
 decide +kernel
theorem floor_bound (l : Layer) : denom l * (deficit l)^(floor l) ≤ M^(floor l):=by
 obtain ⟨_,a,b⟩:=range_ok l
 exact price_bound l _ (by omega) (price_check l).1
theorem threshold (l : Layer) :
  denom l * (deficit l)^(least l) ≤ M^(least l) ∧
  M^(least l-1) < denom l * (deficit l)^(least l-1):=by
 obtain ⟨c,a,b⟩:=range_ok l
 refine ⟨price_bound l _ (by omega) (price_check l).2.1,?_⟩
 let n:=least l-1
 have h : n < 2^21:=by unfold n; omega
 apply Nat.lt_of_mul_lt_mul_left
 calc
  M*M^n < denom l * approx 0 (deficit l) 21 n * M^n :=
   Nat.mul_lt_mul_of_pos_right (price_check l).2.2 (Nat.pow_pos mpos)
  _=denom l * (approx 0 (deficit l) 21 n * M^n):=by ac_rfl
  _ ≤ denom l * (M*(deficit l)^n):=Nat.mul_le_mul_left _ (sandwich _ _ _ h).1
  _=M*(denom l * (deficit l)^n):=by ac_rfl
end A156.Offer
end
end
section
noncomputable section
namespace A156.Offer
open A156.Flow A156.Frequency A156.Sampling A156.Window A156.Trace A156.Numbers
open scoped Classical
structure Rates (l : Layer) (m a b : Nat) : Prop where
 miss : M*a ≤ (M-H*nx l)*m
 refuse : M*b ≤ H*reject l*m
theorem both {l : Layer} {m a b : Nat} (r : Rates l m a b) :
    M*(a+b) ≤ deficit l*m:=by
  rw [Nat.mul_add]
  refine Nat.le_trans (Nat.add_le_add r.miss r.refuse) ?_
  rw [← Nat.add_mul]
  have eq : (M-H*nx l)+H*reject l=deficit l:=by
    exact (values l).2.2.2.2.2.2.2.1
  rw [eq]
  exact Nat.le_refl _
theorem weighted {l : Layer} {m a b : Nat} (r : Rates l m a b) :
    reject l*(M*a)+nx l*(M*b) ≤ M*reject l*m:=by
  have bound:=(values l).2.2.2.1
  refine Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ r.miss) (Nat.mul_le_mul_left _ r.refuse)) ?_
  calc
    _=((M-H*nx l) + H*nx l)*reject l*m:=by
      simp only [Nat.add_mul]; ac_rfl
    _ ≤ _:=by rw [Nat.sub_add_cancel bound]; exact Nat.le_refl _
def val (l : Layer) (n j u f : Nat) :=
 M^n * nx l^j * f ≤ ((deficit l)^n * nx l^j + M^n * reject l^j) * u
theorem combine {l : Layer} {m a b fa fb n j : Nat}
    (r : Rates l m a b) (ma : val l n (j+1) a fa) (rb : val l n j b fb) :
    val l (n+1) (j+1) m (fa+fb):=by
  unfold val at *
  rw [Nat.pow_succ M,Nat.pow_succ (deficit l),Nat.pow_succ (nx l),Nat.pow_succ (reject l)]
  rw [Nat.pow_succ (nx l),Nat.pow_succ (reject l)] at ma
  calc
    _=M*(M^n * (nx l^j * nx l)*fa) + M*nx l*(M^n * nx l^j*fb):=by
      rw [Nat.mul_add]; ac_rfl
    _ ≤ M*(((deficit l)^n*(nx l^j*nx l)+M^n*(reject l^j*reject l))*a) +
        M*nx l*(((deficit l)^n*nx l^j+M^n*reject l^j)*b) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ ma) (Nat.mul_le_mul_left _ rb)
    _=(deficit l)^n*(nx l^j*nx l)*(M*(a+b)) +
        M^n * reject l^j * (reject l*(M*a)+nx l*(M*b)):=by
      simp only [Nat.mul_add,Nat.add_mul]; ac_rfl
    _ ≤ (deficit l)^n*(nx l^j*nx l)*(deficit l*m) + M^n * reject l^j * (M*reject l*m) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (both r)) (Nat.mul_le_mul_left _ (weighted r))
    _=_:=by rw [Nat.add_mul]; ac_rfl
theorem price {l : Layer} {n m f : Nat}
    (p : denom l * (deficit l)^n ≤ M^n) (v : val l n 14 m f) :
    den l * f ≤ num l * m:=by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < M^n from Nat.pow_pos mpos)
  unfold val at v
  unfold den num
  change _ ≤ M^n * ((nx l^14 + denom l * reject l^14) * m)
  calc
    _=denom l * (M^n * nx l^14*f):=by ac_rfl
    _ ≤ denom l * (((deficit l)^n * nx l^14 + M^n * reject l^14) * m) :=
      Nat.mul_le_mul_left _ v
    _=((denom l * (deficit l)^n)*nx l^14 + M^n*(denom l*reject l^14))*m:=by
      simp only [Nat.add_mul,Nat.mul_add]; ac_rfl
    _ ≤ (M^n*nx l^14 + M^n*(denom l*reject l^14))*m :=
      Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_right _ p) (Nat.le_refl _))
    _=_:=by rw [← Nat.mul_add,Nat.mul_assoc]
end A156.Offer
end
end
section
noncomputable section
namespace A156.Offer
open A156.Flow A156.Frequency A156.Sampling A156.Window A156.Trace A156.Numbers
open scoped Classical
variable {A : Type}
abbrev Test (A : Type):=Nat→ A→ Decision
def branch (E : A→ Prop) (d : Test A) (i : Nat) (v : Decision) :=
 fun g=>E g∧d i g=v
inductive Path (d : Test A) (E : A→ Prop) : Nat→ Nat→ (A→ Prop)→ Prop where
 | start : Path d E 0 14 E
 | miss {i j F} : Path d E i (j+1) F→ Path d E (i+1) (j+1) (branch F d i .miss)
 | refuse {i j F} : Path d E i (j+1) F→ Path d E (i+1) j (branch F d i .refuse)
theorem earlier {d : Test A} {E F : A→ Prop} {i j : Nat} (q : Path d E i j F)
    {g h : A} (arrive : F g) (prev : E g→ E h)
    (eq : ∀ k < i,d k h=d k g) : F h:=by
  induction q with
  | start=>exact prev arrive
  | @miss i j F _ ih =>
    exact ⟨ih arrive.1 (fun k hk=>eq k (by omega)),(eq i (by omega)).trans arrive.2⟩
  | @refuse i j F _ ih =>
    exact ⟨ih arrive.1 (fun k hk=>eq k (by omega)),(eq i (by omega)).trans arrive.2⟩
theorem root {d : Test A} {E F : A→ Prop} {i j : Nat} (q : Path d E i j F)
    {g : A} (arrive : F g) : E g:=by
  induction q with
  | start=>exact arrive
  | miss _ ih | refuse _ ih=>exact ih arrive.1
def loss (d : Test A) : Nat→ Nat→ Nat→ A→ Prop
 | 0,_,_,_=>True
 | _+1,_,0,_=>True
 | n+1,i,j+1,g=>(d i g = .miss∧loss d n (i+1) (j+1) g) ∨
                    (d i g = .refuse∧loss d n (i+1) j g)
def Law (xs : List A) (E : A→ Prop) (l : Layer) (d : Test A) (N : Nat) : Prop :=
 ∀ i < N,∀ j F,Path d E i (j+1) F→ Rates l (mass xs F)
  (mass xs (branch F d i .miss)) (mass xs (branch F d i .refuse))
variable {xs : List A} {E : A→ Prop} {l : Layer} {d : Test A} {N : Nat}
theorem run_bound (law : Law xs E l d N) {F : A→ Prop} {n i j : Nat}
    (room : i+n ≤ N) (path : Path d E i j F) :
    val l n j (mass xs F) (mass xs (fun g=>F g∧loss d n i j g)):=by
  induction n generalizing i j F with
  | zero =>
    simp only [val,loss,and_true,Nat.pow_zero,Nat.one_mul,Nat.add_mul]
    exact Nat.le_add_right ..
  | succ n ih =>
    cases j with
    | zero =>
      simp only [val,loss,and_true,Nat.pow_zero,Nat.mul_one,Nat.add_mul]
      exact Nat.le_add_left ..
    | succ j =>
      have split : mass xs (fun g=>F g∧loss d (n+1) i (j+1) g) =
          mass xs (fun g=>branch F d i .miss g∧loss d n (i+1) (j+1) g) +
          mass xs (fun g=>branch F d i .refuse g∧loss d n (i+1) j g):=by
        rw [← mass_sum xs _ _ (fun g a b=>by
          have bad:=a.1.2.symm.trans b.1.2
          contradiction)]
        apply mass_congr
        intro g
        simp only [loss,branch,and_or_left,and_assoc]
      rw [split]
      exact combine (law i (by omega) j F path) (ih (by omega) path.miss) (ih (by omega) path.refuse)
theorem single (law : Law xs E l d (floor l)) (bad : A→ Prop)
  (cover : ∀ g,E g→ bad g→ loss d (floor l) 0 14 g) :
  den l * mass xs (fun g=>E g∧bad g) ≤ num l * mass xs E:=by
 have ub:=price (floor_bound l) (run_bound law (n:=floor l) (by omega) Path.start)
 apply Nat.le_trans _ ub
 exact Nat.mul_le_mul_left _ (Counts.mono (fun g h=>⟨h.1,cover g h.1 h.2⟩))
end A156.Offer
end
end

