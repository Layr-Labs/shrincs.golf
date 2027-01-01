-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Security.PolySigner
import ShrincsGolfCandidate.CamusA156.Scheme.Security.TraceUniform
import ShrincsGolfCandidate.CamusA156.Scheme.Security.EarlyFalling
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.C4DigestRate
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.SamplingFiber
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
section
namespace A156.Usable
open A156.Flow A156.Sampling
private theorem many_nodup {A C : Type} (xs : List A) (f : A→ List C)
    (h : xs.Nodup) (each : ∀ i,(f i).Nodup)
    (sep : ∀ i j c,c ∈ f i→ c ∈ f j→ i=j) : (xs.flatMap f).Nodup:=by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun i _=>each i,List.Pairwise.imp ?_ h⟩
  intro i j ne c hc d hd eq
  subst d
  exact ne (sep i j c hc hd)
private theorem many_count {A C : Type} (xs : List A) (f : A→ List C)
    (p : C→ Bool) (n : Nat) (each : ∀ i,((f i).filter p).length=n) :
    ((xs.flatMap f).filter p).length=xs.length * n:=by
  induction xs with
  | nil=>simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.filter_append,List.length_append,each,ih,List.length_cons,
      Nat.succ_mul,Nat.add_comm]
def slice (l : Layer) (nd : Node) (u : Upper) (k : Bucket) :=
 (List.range (nRanks l)).map (input l nd u k)
def bucketList (l : Layer) (nd : Node) (u : Upper) :=
 (List.finRange 110376).flatMap (slice l nd u)
def hitList (l : Layer) (nd : Node) :=
 (List.finRange (2^112)).flatMap (bucketList l nd)
theorem slice_member (l : Layer) (nd : Node) (u : Upper) (k : Bucket) (z : Answer) :
  z ∈ slice l nd u k ↔ ∃ r < nRanks l,input l nd u k r=z:=by
 simp only [slice,List.mem_map,List.mem_range]
theorem bucket_member (l : Layer) (nd : Node) (u : Upper) (z : Answer) :
  z ∈ bucketList l nd u ↔ ∃ k,∃ r < nRanks l,input l nd u k r=z:=by
 simp only [bucketList,List.mem_flatMap,List.mem_finRange,true_and,slice_member]
theorem hit_member (l : Layer) (nd : Node) (z : Answer) :
  z ∈ hitList l nd ↔ hit l nd z:=by
 rw [all_hits]
 simp only [hitList,List.mem_flatMap,List.mem_finRange,true_and,bucket_member]
theorem slice_nodup (l : Layer) (nd : Node) (u : Upper) (k : Bucket) :
  (slice l nd u k).Nodup:=by
 have general (xs : List Nat) (h : xs.Nodup) (b : ∀ i ∈ xs,i < nRanks l) :
   (xs.map (input l nd u k)).Nodup:=by
  induction xs with
  | nil=>exact List.nodup_nil
  | cons i xs ih =>
   obtain ⟨no,ok⟩:=List.nodup_cons.mp h
   have t : ∀ j ∈ xs,j < nRanks l:=fun _ a=>b _ (List.mem_cons_of_mem _ a)
   rw [List.map_cons,List.nodup_cons]
   refine ⟨?_,ih ok t⟩
   intro hi
   obtain ⟨j,hj,e⟩:=List.mem_map.mp hi
   have p:=(unique_hit l nd (t j hj) (b i List.mem_cons_self) e).2.2
   exact no (p ▸ hj)
 exact general _ List.nodup_range (fun _ h=>List.mem_range.mp h)
theorem bucket_nodup (l : Layer) (nd : Node) (u : Upper) :
  (bucketList l nd u).Nodup:=by
 refine many_nodup _ _ (List.nodup_finRange _) (slice_nodup l nd u) ?_
 intro k j z a b
 obtain ⟨r,hr,e⟩:=(slice_member _ _ _ _ _).mp a
 obtain ⟨s,hs,f⟩:=(slice_member _ _ _ _ _).mp b
 exact (unique_hit l nd hr hs (e.trans f.symm)).2.1
theorem hit_nodup (l : Layer) (nd : Node) : (hitList l nd).Nodup:=by
 refine many_nodup _ _ (List.nodup_finRange _) (bucket_nodup l nd) ?_
 intro u v z a b
 obtain ⟨k,r,hr,e⟩:=(bucket_member _ _ _ _).mp a
 obtain ⟨j,s,hs,f⟩:=(bucket_member _ _ _ _).mp b
 exact (unique_hit l nd hr hs (e.trans f.symm)).1
theorem hit_count (l : Layer) (nd : Node) (p : Answer→ Bool) (n : Nat)
  (test : ∀ u k,((slice l nd u k).filter p).length=n) :
  ((hitList l nd).filter p).length=2^112*110376*n:=by
 rw [hitList,Nat.mul_assoc]
 have each : ∀ u,((bucketList l nd u).filter p).length=110376*n:=by
  intro u
  rw [bucketList]
  simpa only [List.length_finRange] using
   many_count (List.finRange 110376) (slice l nd u) p n (test u)
 simpa only [List.length_finRange] using
  many_count (List.finRange (2^112)) (bucketList l nd) p _ each
theorem all_count (l : Layer) (nd : Node) :
  (hitList l nd).length=2^112*110376*nRanks l:=by
 have plain (xs : List Answer) : xs.filter (fun _=>true)=xs:=by
  apply List.filter_eq_self.mpr
  intro _ _
  rfl
 rw [← plain (hitList l nd)]
 apply hit_count
 intro u k
 rw [plain,slice,List.length_map,List.length_range]
theorem take_count (l : Layer) (nd : Node) :
  ((hitList l nd).filter (fun z=>decide (judge l nd z = .take))).length =
   2^112*110376*nUsable l:=by
 apply hit_count
 intro u k
 rw [slice,List.filter_map,List.length_map]
 exact count_take l nd u k
theorem refuse_count (l : Layer) (nd : Node) :
  ((hitList l nd).filter (fun z=>decide (judge l nd z = .refuse))).length =
   2^112*110376*(nRanks l-nUsable l):=by
 apply hit_count
 intro u k
 rw [slice,List.filter_map,List.length_map]
 exact count_refuse l nd u k
end A156.Usable
end
section
noncomputable section
namespace A156.Usable
open A156.Flow A156.Sampling
open A156.Frequency (mass_congr mass_sum count_fibers)
open scoped Classical
variable {A : Type} {xs : List A} {E : A→ Prop} {val : A→ Answer} {k : Nat}
def EqualCells (xs : List A) (E : A→ Prop) (val : A→ Answer) (k : Nat) :=
 ∀ z,Frequency.mass xs (fun g=>E g∧val g=z)=k
theorem cells_total (flat : EqualCells xs E val k) : Frequency.mass xs E=2^256*k:=by
 let e:=fun i : Fin (2^256)=>BitVec.ofFin i
 have inj : ∀ i j,e i=e j→ i=j:=fun _ _ eq=>congrArg BitVec.toFin eq
 rw [← count_fibers xs E val e inj k flat]
 apply mass_congr
 exact fun g=>⟨fun hg=>⟨hg,(val g).toFin,rfl⟩,And.left⟩
theorem distinct (zs : List Answer) (nd : zs.Nodup) :
  ∀ i j,zs.get i=zs.get j→ i=j:=by
 have h:=List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp nd)
 intro i j eq
 apply Fin.ext
 have nh : ¬i.val < j.val:=fun lt=>h _ _ i.isLt j.isLt lt eq
 have nl : ¬j.val < i.val:=fun lt=>h _ _ j.isLt i.isLt lt eq.symm
 omega
theorem cells_in (flat : EqualCells xs E val k) (zs : List Answer)
  (nd : zs.Nodup) (p : Answer→ Prop) (iff : ∀ z,p z ↔ z ∈ zs) :
  Frequency.mass xs (fun g=>E g∧p (val g))=zs.length*k:=by
 rw [← count_fibers xs E val zs.get (distinct zs nd) k flat]
 apply mass_congr
 intro g
 exact and_congr_right fun _=>(iff _).trans List.mem_iff_get
def weight144 (l : Layer) : Decision→ Nat
 | .take=>110376 * nUsable l
 | .refuse=>110376 * (nRanks l - nUsable l)
 | .miss=>2^144 - 110376 * nRanks l
theorem cells_hit (flat : EqualCells xs E val k) (l : Layer) (nd : Node) :
  Frequency.mass xs (fun g=>E g∧hit l nd (val g)) =
   (2^112*110376*nRanks l)*k:=by
 rw [← all_count l nd]
 apply cells_in flat _ (hit_nodup l nd)
 exact fun z=>(hit_member l nd z).symm
theorem cells_decision (flat : EqualCells xs E val k) (l : Layer) (nd : Node) (d : Decision) :
   Frequency.mass xs (fun g=>E g∧judge l nd (val g)=d) =
     (2^112*weight144 l d)*k:=by
 have row (j : Decision) (ne : j ≠ .miss) :
     Frequency.mass xs (fun g=>E g∧judge l nd (val g)=j) =
       ((hitList l nd).filter (fun z=>decide (judge l nd z=j))).length*k:=by
   apply cells_in flat _ ((hit_nodup l nd).sublist List.filter_sublist) (fun z=>judge l nd z=j)
   intro z
   simp only [List.mem_filter,hit_member,decide_eq_true_eq]
   refine ⟨fun eq=>⟨?_,eq⟩,And.right⟩
   apply Classical.byContradiction
   intro nh
   exact ne (eq.symm.trans ((miss_iff l nd z).mpr nh))
 cases d with
 | take=>rw [row .take (by decide),take_count,weight144,Nat.mul_assoc (2^112) 110376]
 | refuse=>rw [row .refuse (by decide),refuse_count,weight144,Nat.mul_assoc (2^112) 110376]
 | miss =>
   have split : Frequency.mass xs E =
       Frequency.mass xs (fun g=>E g∧hit l nd (val g)) +
       Frequency.mass xs (fun g=>E g∧judge l nd (val g) = .miss):=by
     rw [← mass_sum xs _ _ (fun g hitg missg=>(miss_iff l nd _).mp missg.2 hitg.2)]
     apply mass_congr
     intro g
     rw [miss_iff]
     by_cases eq : hit l nd (val g) <;> simp [eq]
   rw [cells_total flat,cells_hit flat] at split
   rw [weight144,Nat.mul_sub,Nat.sub_mul,show (2:Nat)^112*2^144=2^256 by decide,
     ← Nat.mul_assoc (2^112) 110376]
   omega
theorem condition (flat : EqualCells xs E val k) (l : Layer) (nd : Node) (d : Decision) :
  2^144 * Frequency.mass xs (fun g=>E g∧judge l nd (val g)=d) =
   weight144 l d * Frequency.mass xs E:=by
 rw [cells_decision flat,cells_total flat,show (2:Nat)^256=2^144*2^112 by decide]
 ac_rfl
end A156.Usable
end
end
section
namespace A156.Flow
open A156.Trace A156.Sampling A156.Paid A156.Window
open A156.Codec (CodecValue Slot)
structure Verifier where
 fts : Draw→ CodecValue→ Job Pair
 recover : Position→ CodecValue→ Layer→ List Nat→ Node→ Nat→ Job Pair
def f1 (p : Position) : Route156.Flag:=if p.f1.val < 960 then 0 else 1
def f3 (p : Position) : Route156.Flag:=if p.f3.val < 312 then 0 else 1
def padded (v : CodecValue) (p : Position) :=
 v.stream.toNat < 2^(R1R2.Wire.offset (Route156.sent (f1 p) (f3 p)) 36)
instance (v : CodecValue) (p : Position) : Decidable (padded v p) :=
 by unfold padded; infer_instance
theorem pad_exact (v : CodecValue) (p : Position) : padded v p :=
 Route156.pad (f1 p) (f3 p) v.stream
def joinAt (v : CodecValue) (s : Slot) (c : Nat) :=
 (v.quot s).value * Codec.carryRad s + c
def validLayer (v : CodecValue) (l : Layer) (z : Answer) :=
 below l z∧foldOK l (unrank l (rank l z))=true ∧
  joinAt v (layerSlot l) (grant l z) < Codec.cap (layerSlot l)
instance (v : CodecValue) (l : Layer) (z : Answer) : Decidable (validLayer v l z) :=
 by unfold validLayer; infer_instance
def validTop (v : CodecValue) (z : Answer) :=
 cutOK z∧joinAt v .top (carry z).val < Codec.cap .top∧padded v (readDraw z).pos
instance (v : CodecValue) (z : Answer) : Decidable (validTop v z) :=
 by unfold validTop; infer_instance
variable (u : Verifier)
def layer (v : CodecValue) (p : Position) (top : Nat) (l : Layer) (pair : Pair)
  (next : Pair→ Job Bool) : Job Bool :=
 .ask (wotsKey p l pair) fun z =>
  if validLayer v l z then
   let a:=joinAt v (layerSlot l) (grant l z)
   link (u.recover p v l (unrank l (rank l z)) (BitVec.ofNat 129 a) top) next
  else .done false
def paths (pk : Key) (v : CodecValue) (d : Draw) (top : Nat) : Job Bool :=
 link (u.fts d v) fun x =>
 layer u v d.pos top 0 x fun y =>
 layer u v d.pos top 1 y fun z =>
 layer u v d.pos top 2 z fun w =>
 layer u v d.pos top 3 w fun pair =>
  .ask (rootKey pair) fun a => .done (pkOf a == pk)
def check (pk : Key) (m : Message) : Option CodecValue→ Job Bool
 | none => .done false
 | some v => .ask (hashMsg (BitVec.ofFin v.salt) m) fun z =>
  if validTop v z then paths u pk v (readDraw z) (joinAt v .top (carry z).val)
  else .done false
def verify (pk : Key) (m : Message) (sig : Signature):=check u pk m (Codec.decode sig)
def inspectBytes (pk : Key) (m : Message) (b : List UInt8):=check u pk m (Codec.decodeBytes b)
theorem reject_parse (h : World) (pk : Key) (m : Message) (sig : Signature)
  (bad : Codec.decode sig=none) : play h (verify u pk m sig)=([],false):=by
 rw [verify,bad]
 rfl
theorem accepted (h : World) (pk : Key) (m : Message) (sig : Signature)
   (ok : (play h (verify u pk m sig)).2=true) :
   ∃ v : CodecValue,Codec.decode sig=some v ∧
     let q:=hashMsg (BitVec.ofFin v.salt) m
     let z:=h q
     validTop v z∧play h (verify u pk m sig) =
       ((q,z)::(play h (paths u pk v (readDraw z) (joinAt v .top (carry z).val))).1,true):=by
 cases e : Codec.decode sig with
 | none=>rw [reject_parse u h pk m sig e] at ok; contradiction
 | some v =>
   refine ⟨v,rfl,?_⟩
   simp only [verify,e,check,play] at ok ⊢
   split at ok
   · rename_i test
     exact ⟨test,by rw [if_pos test,ok]⟩
   · exact False.elim (Bool.false_ne_true ok)
end A156.Flow
end
section
namespace A156.Bills
open A156.Trace A156.Paid A156.Window A156.Sampling A156.Flow
open A156.Codec (CodecValue)
inductive Mode where
 | exact | upper
def test (mode : Mode) (actual allowance : Nat) : Prop :=
 match mode with
 | .exact=>actual=allowance
 | .upper=>actual ≤ allowance
theorem reflexive (mode : Mode) (a : Nat) : test mode a a:=by
 cases mode <;> simp [test]
theorem weaken {mode : Mode} {a b : Nat} (h : test mode a b) : a ≤ b:=by
  cases mode <;> simp only [test] at h <;> omega
theorem extend {mode : Mode} {c a b d n : Nat}
    (x : test mode a b) (y : test mode (c+b+d) n) : test mode (c+(a+d)) n:=by
  cases mode <;> simp only [test] at * <;> omega
def priced {A : Type} (mode : Mode) (j : Job A) (c b : Nat) : Prop :=
  ∀ h : World,test mode (play h j).1.length c∧test mode (blocks (play h j).1) b
def full : Nat × Nat:=(2251,2252)
def tracked (mode : Mode) (h : World) (j : Job Bool) (c b : Nat)
  (rows : List (Nat × Nat)) : Prop :=
 ∃ x ∈ rows,test mode (c+(play h j).1.length) x.1 ∧
  test mode (b+blocks (play h j).1) x.2∧((play h j).2=true→ x=full)
variable {mode : Mode} {h : World} {c b : Nat} {rows : List (Nat × Nat)}
theorem add_row {j : Job Bool} (x : Nat × Nat) (p : tracked mode h j c b rows) :
    tracked mode h j c b (x::rows):=by
  obtain ⟨v,hv,t⟩:=p
  exact ⟨v,List.mem_cons_of_mem _ hv,t⟩
theorem done_false (m : Mode) (w : World) (a d : Nat) (tail : List (Nat × Nat)) :
  tracked m w (.done false) a d ((a,d)::tail) :=
 ⟨(a,d),List.mem_cons_self,reflexive _ a,reflexive _ d,fun e=>by contradiction⟩
theorem attach {A : Type} {j : Job A} {next : A→ Job Bool} {cc bb : Nat}
    (base : priced mode j cc bb)
    (step : ∀ x,tracked mode h (next x) (c+cc) (b+bb) rows) :
    tracked mode h (link j next) c b rows:=by
  obtain ⟨x,hx,hc,hb,ok⟩:=step (play h j).2
  refine ⟨x,hx,?_,?_,?_⟩
  · rw [link_calls]
    exact extend (base h).1 hc
  · rw [link_blocks]
    exact extend (base h).2 hb
  · rw [play_link]
    exact ok
theorem ask {q : Query} {k : Answer→ Job Bool} (one : q.1=0)
    (rest : tracked mode h (k (h q)) (c+1) (b+1) rows) :
    tracked mode h (.ask q k) c b rows:=by
  obtain ⟨x,hx,hc,hb,ok⟩:=rest
  refine ⟨x,hx,?_,?_,ok⟩
  · rw [play,List.length_cons,Nat.add_comm _ 1,← Nat.add_assoc]
    exact hc
  · simp only [play,blocks,List.map_cons,List.sum_cons,one,Nat.zero_add,← Nat.add_assoc]
    exact hb
def ftsPrice (p : Position) :=
 (16 + 12*9 + 9) + 61 + 5 + 38*(8+1) + 1 + 1 + (4+(f1 p).val+(f3 p).val-1)
def height (p : Position) : Layer→ Nat
 | 0=>9
 | 1=>10-(f1 p).val
 | 2=>9
 | _=>9-(f3 p).val
def recoverCalls (p : Position) (l : Layer):=sumAt l + 1 + (height p l - 1)
def leafKind (l : Layer) : Nat := if l = 3 then 2 else 12
def leafBlocks : Layer→ Nat | 0=>1 | 1=>1 | 2=>1 | _=>2
def recoverBlocks (p : Position) (l : Layer):=sumAt l + leafBlocks l + (height p l - 1)
def callback (u : Verifier) (p : Position) (v : CodecValue) (top : Nat) (l : Layer)
  (z : Answer) : Job Pair :=
 u.recover p v l (unrank l (rank l z))
  (BitVec.ofNat 129 (joinAt v (layerSlot l) (grant l z))) top
structure Contract (mode : Mode) (u : Verifier) : Prop where
 fts : ∀ d v,priced mode (u.fts d v) (ftsPrice d.pos) (ftsPrice d.pos)
 recover : ∀ p v top l z,top < Codec.cap .top→ validLayer v l z→
  priced mode (callback u p v top l z) (recoverCalls p l) (recoverBlocks p l)
theorem layer_row {u : Verifier} (hu : Contract mode u)
    (p : Position) (v : CodecValue) (top : Nat) (l : Layer) (pair : Pair)
    (next : Pair→ Job Bool) (ht : top < Codec.cap .top)
    (go : ∀ x,tracked mode h (next x) (c+1+recoverCalls p l) (b+1+recoverBlocks p l) rows) :
    tracked mode h (layer u v p top l pair next) c b ((c+1,b+1)::rows):=by
  rw [layer]
  apply ask (q:=wotsKey p l pair) rfl
  split
  · apply add_row
    exact attach (hu.recover p v top l _ ht (by assumption)) go
  · exact done_false _ _ _ _ _
end A156.Bills
end
section
namespace A156.Bills
open A156.Trace A156.Paid A156.Window A156.Sampling A156.Flow
open A156.Codec (CodecValue)
def first (p : Position):=(1+ftsPrice p,1+ftsPrice p)
def next (p : Position) (l : Layer) (x : Nat × Nat) :=
 (x.1+1+recoverCalls p l,x.2+1+recoverBlocks p l)
def tick (x : Nat × Nat):=(x.1+1,x.2+1)
def suffix (p : Position) :=
 let a:=first p
 let b:=next p 0 a
 let c:=next p 1 b
 let d:=next p 2 c
 [tick a,tick b,tick c,tick d,full]
def rows (p : Position):=(0,0) :: (1,1) :: suffix p
theorem root_count (p : Position) :
  tick (next p 3 (next p 2 (next p 1 (next p 0 (first p)))))=full:=by
 apply Prod.ext <;>
  simp only [tick,next,first,ftsPrice,recoverCalls,recoverBlocks,leafBlocks,height,sumAt,full] <;>
  omega
theorem table (p : Position) :
  let s:=(f1 p).val
  let t:=(f3 p).val
  rows p=[(0,0),(1,1),(548+s+t,548+s+t),(996+s+t,996+s+t),
   (1396+t,1396+t),(1844+t,1844+t),(2251,2252)]:=by
 simp only [rows,suffix,tick,next,first,ftsPrice,recoverCalls,recoverBlocks,leafBlocks,height,sumAt,
  full,List.cons.injEq,Prod.mk.injEq]
 constructor <;> repeat' first | constructor | omega
theorem dominated (p : Position) {x : Nat × Nat} (hx : x ∈ rows p) :
    x.1 ≤ 2251∧x.2 ≤ 2252:=by
  rw [table] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only <;> omega
variable {mode : Mode} {u : Verifier} (hu : Contract mode u)
include hu
theorem path_rows (h : World) (pk : Key) (v : CodecValue) (d : Draw) (top : Nat) (ht : top < Codec.cap .top) :
   tracked mode h (paths u pk v d top) 1 1 (suffix d.pos):=by
 rw [paths]
 apply attach (hu.fts d v)
 intro x
 apply layer_row hu _ _ _ _ _ _ ht
 intro y
 apply layer_row hu _ _ _ _ _ _ ht
 intro z
 apply layer_row hu _ _ _ _ _ _ ht
 intro w
 apply layer_row hu _ _ _ _ _ _ ht
 intro r
 apply ask (q:=rootKey r) rfl
 have e:=root_count d.pos
 refine ⟨full,List.mem_cons_self,?_,?_,fun _=>rfl⟩
 · exact (congrArg Prod.fst e) ▸ reflexive mode _
 · exact (congrArg Prod.snd e) ▸ reflexive mode _
theorem check_rows (h : World) (pk : Key) (m : Message) (q : Option CodecValue) :
   ∃ p,tracked mode h (check u pk m q) 0 0 (rows p):=by
 cases q with
 | none =>
   exact ⟨⟨0,0,0,0⟩,done_false _ _ _ _ _⟩
 | some v =>
   let askMsg:=hashMsg (BitVec.ofFin v.salt) m
   let p:=(readDraw (h askMsg)).pos
   refine ⟨p,?_⟩
   rw [check]
   apply add_row
   apply ask (q:=askMsg) rfl
   split
   · apply add_row
     rename_i good
     exact path_rows hu h pk v (readDraw (h askMsg)) _ good.2.1
   · exact done_false _ _ _ _ _
theorem all_cuts (h : World) (pk : Key) (m : Message) (sig : Signature) :
  let run:=play h (verify u pk m sig)
  ∃ p x,x ∈ rows p∧test mode run.1.length x.1∧test mode (blocks run.1) x.2 ∧
   (run.2=true→ x=full):=by
 obtain ⟨p,x,hx,c,b,t⟩:=check_rows hu h pk m (Codec.decode sig)
 rw [Nat.zero_add] at c b
 exact ⟨p,x,hx,c,b,t⟩
theorem all_inputs (h : World) (pk : Key) (m : Message) (sig : Signature) :
  let log:=(play h (verify u pk m sig)).1
  log.length ≤ 2251∧blocks log ≤ 2252:=by
 obtain ⟨p,x,hx,c,b,_⟩:=all_cuts hu h pk m sig
 exact ⟨Nat.le_trans (weaken c) (dominated p hx).1,Nat.le_trans (weaken b) (dominated p hx).2⟩
omit hu in
theorem accepted_exact (he : Contract .exact u) (h : World) (pk : Key) (m : Message)
  (sig : Signature) (yes : (play h (verify u pk m sig)).2=true) :
  let log:=(play h (verify u pk m sig)).1
  log.length=2251∧blocks log=2252:=by
 obtain ⟨p,x,_,c,b,ok⟩:=all_cuts he h pk m sig
 rw [ok yes] at c b
 exact ⟨c,b⟩
end A156.Bills
end
section
noncomputable section
namespace A156.P2.Wire
open A156.Trace A156.Frequency A156.Window A156.Paid A156.Sampling A156.Finite
open A156.Flow A156.Detach A156.P2
open A156.Codec (CodecValue)
open scoped Classical
attribute [local irreducible] topRows scan attempt search
theorem subBal_filterP_answer {L : QueryLayout} {xs0 xs : List World} {p : Position}
    {c t : Nat} {q : Query} (hm : Mine L p c t q) (hs : SubBal L xs0 p c t xs) (a : Answer) :
    SubBal L xs0 p c t (filterP xs fun g=>g q=a):=by
  intro q' hb hnot
  have hne : q ≠ q' := fun e => hnot (e ▸ hm)
  exact balanced_filterP_answer hne (hs q' hb hnot) a
theorem mgfLe_link_done {z : Rat} {A B : Type} (p : Job A) (f : A→ B) (xs : List World)
    {M : Rat} (hM : mgfLe z p xs M) :
    mgfLe z (link p fun a => .done (f a)) xs M:=by
  unfold mgfLe mgfSum at *
  have hcongr : ∀ h ∈ xs,
      z ^ blocks (play h (link p fun a => .done (f a))).1=z ^ blocks (play h p).1:=fun h _=>by
    rw [link_blocks]
    simp [play,blocks]
  rwa [ratSum_congr xs _ _ hcongr]
def stageCont {A B : Type} (qOf : A→ Query) (k_none : Job B) (k_some : A→ Answer→ Job B) :
    Option A→ Job B
  | none=>k_none
  | some a => .ask (qOf a) fun ans=>k_some a ans
theorem mgfLe_stage_branch_fresh {z : Rat} (hz : 1 ≤ z) {A B : Type}
    (p : Job (Option A)) (qOf : A→ Query) (hq1 : ∀ a,(qOf a).1=0)
    (k_none : Job B) (k_some : A→ Answer→ Job B)
    (xs : List World) {M Bs Bf f : Rat} {C : Nat}
    (hBs : 0 ≤ Bs) (hBf : 0 ≤ Bf)
    (hM : mgfLe z p xs M)
    (hC : ∀ h ∈ xs,blocks (play h p).1 ≤ C)
    (hf : failLe p xs f)
    (hs : ∀ h ∈ xs,∀ a,(play h p).2=some a→ ∀ ans,
      mgfLe z (k_some a ans) (filterP (fiber p (play h p) xs) fun g=>g (qOf a)=ans) Bs)
    (hn : ∀ h ∈ xs,(play h p).2=none→ mgfLe z k_none (fiber p (play h p) xs) Bf) :
    mgfLe z (link p (stageCont qOf k_none k_some)) xs
      (M * (z * Bs) + z ^ C * f * Bf):=by
  have hz0 : 0 ≤ z:=Rat.le_trans (by decide) hz
  have hzBs : 0 ≤ z * Bs:=Rat.mul_nonneg hz0 hBs
  refine mgfLe_two hz p (stageCont qOf k_none k_some) xs hzBs hBf hM hC hf ?_ hn
  intro h hm a hout
  have h1:=mgfLe_ask_const hz0 (qOf a) (k_some a) (fiber p (play h p) xs) (hs h hm a hout)
  rw [hq1 a,Nat.zero_add,Rat.pow_one] at h1
  exact h1
theorem mgfLe_stage_branch_old {z : Rat} (hz : 1 ≤ z) {A B : Type}
    (p : Job (Option A)) (qOf : A→ Query) (hq1 : ∀ a,(qOf a).1=0)
    (k_none : Job B) (k_some : A→ Answer→ Job B)
    (xs : List World) {Bs Bf : Rat} {C : Nat}
    (hBs : 0 ≤ Bs) (hBf : 0 ≤ Bf)
    (hC : ∀ h ∈ xs,blocks (play h p).1 ≤ C)
    (hs : ∀ h ∈ xs,∀ a,(play h p).2=some a→ ∀ ans,
      mgfLe z (k_some a ans) (filterP (fiber p (play h p) xs) fun g=>g (qOf a)=ans) Bs)
    (hn : ∀ h ∈ xs,(play h p).2=none→ mgfLe z k_none (fiber p (play h p) xs) Bf) :
    mgfLe z (link p (stageCont qOf k_none k_some)) xs
      (z ^ (C + 1) * (Bs + Bf)):=by
  have hz0 : 0 ≤ z:=Rat.le_trans (by decide) hz
  have hzBs : 0 ≤ z * Bs:=Rat.mul_nonneg hz0 hBs
  have h1:=mgfLe_two_old hz p (stageCont qOf k_none k_some) xs hzBs hBf hC
    (fun h hm a hout=>by
      have ha:=mgfLe_ask_const hz0 (qOf a) (k_some a) (fiber p (play h p) xs) (hs h hm a hout)
      rw [hq1 a,Nat.zero_add,Rat.pow_one] at ha
      exact ha) hn
  refine mgfLe_mono h1 ?_
  have hpow : z ^ (C + 1)=z ^ C * z:=Rat.pow_succ z C
  have hzb : Bf ≤ z * Bf:=by
    have:=Rat.mul_le_mul_of_nonneg_right hz hBf
    grind
  have h2 := Rat.mul_le_mul_of_nonneg_left (show z * Bs + Bf ≤ z * Bs + z * Bf by grind)
    (rat_pow_nonneg hz0 C)
  rw [hpow]
  generalize z ^ C=w at h2 ⊢
  grind
structure SearchSplit {M : Type} (L : QueryLayout) (S : SignerSheet)
    (searchPlan : Job (Option (M × Pair))) (p : Position) (l : Layer)
    (prepCap : Nat) (coreDom : Query→ Prop)
    (coreExp coreHard : Nat) : Type 1 where
  PrepOut : Type
  prep : Job PrepOut
  core : PrepOut→ Job (Option (M × Pair))
  eq_plan : searchPlan=link prep core
  prep_reads : Reads L.isPlain prep
  prep_blocks : ∀ h,blocks (play h prep).1 ≤ prepCap
  core_reads : ∀ r,Reads coreDom (core r)
  core_hard : ∀ r h,blocks (play h (core r)).1 ≤ coreHard
  core_fresh_mgf : ∀ r xs,(∀ q,coreDom q→ Balanced xs q)→
    mgfLe S.z (core r) xs (S.Sr l * S.z ^ coreExp)
  core_fresh_fail : ∀ r xs,(∀ q,coreDom q→ Balanced xs q)→
    failLe (core r) xs (S.pL l)
theorem matchesTarget_iff_pass (t : Target) (z : Answer) :
  matchesTarget t z ↔ Pass (fun _=>True) t z:=by
 rw [matches_pass]
 exact ⟨fun h=>⟨trivial,h⟩,fun h=>h.2⟩
end A156.P2.Wire
end
end
section
noncomputable section
namespace A156.P2.Hard
open A156.Trace A156.Frequency A156.Window A156.Paid A156.Sampling A156.Finite
open A156.Flow A156.Detach A156.P2 A156.P2.Wire
open A156.Codec (CodecValue)
open scoped Classical
attribute [local irreducible] topRows scan attempt search
private theorem rat_pow_pos {z : Rat} (hz : 1 ≤ z) (n : Nat) : 0 < z ^ n:=by
  have h1 : (1 : Rat) ≤ z ^ n:=rat_one_le_pow hz n
  grind
private theorem rat_pow_ne_zero {z : Rat} (hz : 1 ≤ z) (n : Nat) : z ^ n ≠ 0:=by
  have h:=rat_pow_pos hz n
  grind
private theorem rat_mul_div_cancel_left {a b : Rat} (ha : a ≠ 0) : a * (b / a)=b:=by
  rw [Rat.div_def]
  have hi : a * a⁻¹ = 1:=Rat.mul_inv_cancel a ha
  grind
private theorem mgfLe_div_of_mul_le {z : Rat} (hz : 1 ≤ z) {A : Type} {p : Job A}
    {xs : List World} {s : Nat} {B : Rat}
    (h : z ^ s * mgfSum z p xs ≤ B * (xs.length : Rat)) :
    mgfLe z p xs (B / z ^ s):=by
  unfold mgfLe
  have hp : 0 < z ^ s:=rat_pow_pos hz s
  have hne : z ^ s ≠ 0:=by grind
  have hinv : 0 ≤ (z ^ s)⁻¹ := by
    have : (0 : Rat) < (z ^ s)⁻¹ := Rat.inv_pos.mpr hp
    grind
  have hm:=Rat.mul_le_mul_of_nonneg_left h hinv
  have hi : (z ^ s)⁻¹ * z ^ s=1:=Rat.inv_mul_cancel _ hne
  rw [← Rat.mul_assoc,hi,Rat.one_mul] at hm
  rw [Rat.div_def]
  have heq : (z ^ s)⁻¹ * (B * (xs.length : Rat))=B * (z ^ s)⁻¹ * (xs.length : Rat):=by
    rw [← Rat.mul_assoc,Rat.mul_comm (z ^ s)⁻¹ B]
  rwa [heq] at hm
structure FlowSignerAssumptions1 {M : Type} (sk : Secret) (msg : Message)
    (S : SignerSheet) (s : Signer M) : Type 1 where
  StateOK : Top→ Draw→ Layer→ M→ Prop
  PreOK : Top→ Draw→ Layer→ M→ Prop
  h_top_split : 382027 ≤ S.rowBlocks 0
  h_rejCap : S.rejCap=25
  init_ok : ∀ rows top d,StateOK top d 0 (s.init (seedOf sk) rows top d)
  prepare_ok : ∀ top d (l : Fin 3) x h,
    StateOK top d ⟨l.val,by omega⟩ x→
    PreOK top d ⟨l.val,by omega⟩ (play h (s.prepare (seedOf sk) top d ⟨l.val,by omega⟩ x)).2.1
  layer3_ok : ∀ top d x,StateOK top d 3 x→ PreOK top d 3 x
  save_ok : ∀ top d (l : Fin 3) nd x h u pair r,
    PreOK top d ⟨l.val,by omega⟩ x→
    (play h (search (fun v => s.next (seedOf sk) top d ⟨l.val, by omega⟩ v nd)
      d.pos ⟨l.val,by omega⟩ nd (limit ⟨l.val,by omega⟩) 13 x)).2=some (u,pair)→
    StateOK top d ⟨l.val + 1,by omega⟩ (s.save u ⟨l.val,by omega⟩ pair r)
  chooseTop_reads : ∀ rows,
    Reads (fun q=>(flowQueryLayout1 sk msg).isPlain q∨(flowQueryLayout1 sk msg).isTopQ q)
      (s.chooseTop rows)
  chooseTop_mgf : ∀ rows xs,
    (∀ q,(flowQueryLayout1 sk msg).isTopQ q→ Balanced xs q)→
    mgfLe S.z (s.chooseTop rows) xs (S.z ^ (S.rowBlocks 0 - 382027))
  prepare_reads : ∀ top d (l : Fin 3) x,
    Reads (flowQueryLayout1 sk msg).isPlain (s.prepare (seedOf sk) top d ⟨l.val,by omega⟩ x)
  prepare_blocks : ∀ top d (l : Fin 3) x h,
    blocks (play h (s.prepare (seedOf sk) top d ⟨l.val,by omega⟩ x)).1 ≤ S.sibC l
  finish_reads : ∀ top r d x,
    Reads (flowQueryLayout1 sk msg).isPlain (s.finish (seedOf sk) top r d x)
  finish_blocks : ∀ top r d x h,
    blocks (play h (s.finish (seedOf sk) top r d x)).1 ≤ S.opC
  fts_split : ∀ top d nd x,PreOK top d 0 x→
    SearchSplit (flowQueryLayout1 sk msg) S
      (search (fun u=>s.next (seedOf sk) top d 0 u nd) d.pos 0 nd (limit 0) 13 x)
      d.pos 0 (S.rdC (shClass d.pos))
      (fun q=>(flowQueryLayout1 sk msg).isCov 0 d.pos q∨(flowQueryLayout1 sk msg).isFQ d.pos q)
      (S.ftsSearchExp (shClass d.pos)) S.ftsHardPre
  tree_split : ∀ top d (v : Fin 3) nd x, PreOK top d ⟨v.val + 1, by omega⟩ x →
    SearchSplit (flowQueryLayout1 sk msg) S
      (search (fun u => s.next (seedOf sk) top d ⟨v.val + 1, by omega⟩ u nd)
        d.pos ⟨v.val + 1,by omega⟩ nd (limit ⟨v.val + 1,by omega⟩) 13 x)
      d.pos ⟨v.val + 1,by omega⟩ (S.lvsC v)
      (fun q => (flowQueryLayout1 sk msg).isCov ⟨v.val + 1, by omega⟩ d.pos q ∨
        (flowQueryLayout1 sk msg).isTQ v d.pos q)
      (S.treeSearchExp v) (S.treeHardPre v)
theorem flow_stage0_mgfLe1 {M R : Type} {sk : Secret} {msg : Message}
    {S : SignerSheet} {s : Signer M}
    (A : FlowSignerAssumptions1 sk msg S s)
    (top : Top) (d : Draw) (x : M) (hx : A.StateOK top d 0 x)
    (next : M→ Job (Nat ⊕ CodecValue))
    (k : Nat ⊕ CodecValue→ Job R)
    (xs0 xs : List World) (hsub : SubBal (flowQueryLayout1 sk msg) xs0 d.pos 0 0 xs)
    (fresh : Bool)
    (hcov : fresh=true→ ∀ q,(flowQueryLayout1 sk msg).isCov 0 d.pos q→ Balanced xs0 q)
    (hFQ : fresh=true→ ∀ q,(flowQueryLayout1 sk msg).isFQ d.pos q→ Balanced xs q)
    {Bs Bf : Rat} (hBs : 0 ≤ Bs) (hBf : 0 ≤ Bf)
    (hs : ∀ y ys,A.StateOK top d 1 y→
      SubBal (flowQueryLayout1 sk msg) xs0 d.pos 1 0 ys→
      S.z ^ S.sibC 0 * mgfSum S.z (link (next y) k) ys ≤ Bs * (ys.length : Rat))
    (hn : ∀ ys,SubBal (flowQueryLayout1 sk msg) xs0 d.pos 1 0 ys→
      mgfLe S.z (k (.inl 0)) ys Bf) :
    mgfLe S.z (link (stage s (seedOf sk) top d 0 x next) k) xs
      (if fresh then S.rowBound ⟨1 + (shClass d.pos).val, by omega⟩ * (S.Sr 0 * Bs + S.fFail 0 * Bf)
       else S.rowBound 15 * (S.zC 0 * (Bs + S.sib 0 * Bf))):=by
  let L:=flowQueryLayout1 sk msg
  let p:=d.pos
  let cls:=shClass p
  let s0:=S.sibC 0
  have hz0:=S.hz0
  have hz1:=S.hz1
  have hpos0 : 0 < S.z ^ s0:=rat_pow_pos hz1 s0
  have hne0 : S.z ^ s0 ≠ 0:=rat_pow_ne_zero hz1 s0
  have hBsDiv : 0 ≤ Bs / S.z ^ s0:=rat_div_nonneg hBs (Rat.le_of_lt hpos0)
  let Bsearch : Rat :=
    if fresh then
      S.Sr 0 * S.z ^ (S.ftsSearchExp cls + 1) * (Bs / S.z ^ s0) +
        S.z ^ S.ftsHardPre * S.pL 0 * Bf
    else
      S.z ^ (S.ftsHardPre + 1) * (Bs / S.z ^ s0 + Bf)
  have hBsearch_nn : 0 ≤ Bsearch:=by
    dsimp only [Bsearch]
    cases fresh with
    | true =>
      have h1:=Rat.mul_nonneg (Rat.mul_nonneg (S.hSr_nn 0) (rat_pow_nonneg hz0 (S.ftsSearchExp cls + 1))) hBsDiv
      have h2:=Rat.mul_nonneg (Rat.mul_nonneg (rat_pow_nonneg hz0 S.ftsHardPre) (S.hpL_nn 0)) hBf
      grind
    | false =>
      have h1:=rat_pow_nonneg hz0 (S.ftsHardPre + 1)
      have h2 : 0 ≤ Bs / S.z ^ s0 + Bf:=by grind
      exact Rat.mul_nonneg h1 h2
  have hprep_nn : 0 ≤ S.z ^ S.rdC cls * Bsearch :=
    Rat.mul_nonneg (rat_pow_nonneg hz0 _) hBsearch_nn
  have hstage_eq : link (stage s (seedOf sk) top d 0 x next) k =
      link (s.prepare (seedOf sk) top d 0 x) fun pre =>
        link (search (fun u=>s.next (seedOf sk) top d 0 u pre.2) p 0 pre.2 (limit 0) 13 pre.1)
          (stageCont (fun up : M × Pair=>wotsKey p 0 up.2) (k (.inl 0))
            (fun up ans=>link (next (s.save up.1 0 up.2 (Flow.rank 0 ans))) k)):=by
    unfold stage
    rw [if_neg (by decide : (0 : Layer) ≠ 3),link_assoc]
    congr 1; funext pre
    rw [link_assoc]
    congr 1; funext sel
    cases sel with
    | none=>rfl
    | some up =>
      rcases up with ⟨u,pair⟩
      rfl
  rw [hstage_eq]
  have houter : mgfLe S.z (link (s.prepare (seedOf sk) top d 0 x) fun pre =>
      link (search (fun u=>s.next (seedOf sk) top d 0 u pre.2) p 0 pre.2 (limit 0) 13 pre.1)
        (stageCont (fun up : M × Pair=>wotsKey p 0 up.2) (k (.inl 0))
          (fun up ans=>link (next (s.save up.1 0 up.2 (Flow.rank 0 ans))) k))) xs
      (S.z ^ s0 * (S.z ^ S.rdC cls * Bsearch)):=by
    refine mgfLe_link hz0 (s.prepare (seedOf sk) top d 0 x) _ xs hprep_nn
      (mgfLe_of_blocks_le hz1 fun h _=>A.prepare_blocks top d 0 x h) ?_
    intro h _
    let pre:=(play h (s.prepare (seedOf sk) top d 0 x)).2
    let ys1:=fiber (s.prepare (seedOf sk) top d 0 x) (play h (s.prepare (seedOf sk) top d 0 x)) xs
    have hpre_ok : A.PreOK top d 0 pre.1:=A.prepare_ok top d 0 x h hx
    have hsub1 : SubBal L xs0 p 0 0 ys1 :=
      subBal_fiber_reads (weaker (A.prepare_reads top d 0 x) fun _ hp => .inl hp) hsub _
    let sp:=A.fts_split top d pre.2 pre.1 hpre_ok
    rw [sp.eq_plan,link_assoc]
    refine mgfLe_link hz0 sp.prep _ ys1 hBsearch_nn
      (mgfLe_of_blocks_le hz1 fun g _=>sp.prep_blocks g) ?_
    intro g _
    let rd:=(play g sp.prep).2
    let ys2:=fiber sp.prep (play g sp.prep) ys1
    have hsub2 : SubBal L xs0 p 0 0 ys2 :=
      subBal_fiber_reads (weaker sp.prep_reads fun _ hp => .inl hp) hsub1 _
    have hcore_mine : Reads (Mine L p 1 0) (sp.core rd) :=
      weaker (sp.core_reads rd) fun q hq=>by
        rcases hq with hq | hq
        · exact .inr (.inr (.inl ⟨0,by decide,hq⟩))
        · exact .inr (.inl hq)
    have hsub_core : ∀ w ∈ ys2,SubBal L xs0 p 1 0 (fiber (sp.core rd) (play w (sp.core rd)) ys2) :=
      fun w _=>subBal_fiber_reads hcore_mine (subBal_mono (by decide) (by decide) hsub2) _
    have hs_branch : ∀ w ∈ ys2,∀ up : M × Pair,(play w (sp.core rd)).2=some up→ ∀ ans,
        mgfLe S.z (link (next (s.save up.1 0 up.2 (Flow.rank 0 ans))) k)
          (filterP (fiber (sp.core rd) (play w (sp.core rd)) ys2) fun w' => w' (wotsKey p 0 up.2) = ans)
          (Bs / S.z ^ s0):=by
      intro w hw up hout ans
      have hgw : play w sp.prep=play g sp.prep:=(mem_filterP.mp hw).2
      have hsearch_eq : (play w (search (fun u=>s.next (seedOf sk) top d 0 u pre.2)
          p 0 pre.2 (limit 0) 13 pre.1)).2=some up:=by
        rw [sp.eq_plan,play_link,hgw]
        exact hout
      have hst1 : A.StateOK top d 1 (s.save up.1 0 up.2 (Flow.rank 0 ans)) :=
        A.save_ok top d 0 pre.2 pre.1 w up.1 up.2 (Flow.rank 0 ans) hpre_ok hsearch_eq
      have hsub_ans : SubBal L xs0 p 1 0
          (filterP (fiber (sp.core rd) (play w (sp.core rd)) ys2) fun w' => w' (wotsKey p 0 up.2) = ans) :=
        subBal_filterP_answer (.inr (.inr (.inl ⟨0, by decide, wotsKey_isCov1 sk msg p 0 up.2⟩)))
          (hsub_core w hw) ans
      exact mgfLe_div_of_mul_le hz1 (hs _ _ hst1 hsub_ans)
    have hn_branch : ∀ w ∈ ys2,(play w (sp.core rd)).2=none→
        mgfLe S.z (k (.inl 0)) (fiber (sp.core rd) (play w (sp.core rd)) ys2) Bf :=
      fun w hw _=>hn _ (hsub_core w hw)
    cases hf : fresh with
    | true =>
      have hbal : ∀ q,L.isCov 0 p q∨L.isFQ p q→ Balanced ys2 q:=fun q hq=>by
        rcases hq with hc | hfq
        · exact hsub2 q (hcov hf q hc) (not_mine_of_cov hc (by decide))
        · have hfq1 : Balanced ys1 q :=
            balanced_fiber_of_reads (A.prepare_reads top d 0 x)
              (fun hp=>L.plain_not_fq p q hp hfq) (hFQ hf q hfq) _
          exact balanced_fiber_of_reads sp.prep_reads
            (fun hp=>L.plain_not_fq p q hp hfq) hfq1 _
      have hM0:=sp.core_fresh_mgf rd ys2 hbal
      have hF0:=sp.core_fresh_fail rd ys2 hbal
      have hbr:=mgfLe_stage_branch_fresh hz1 (sp.core rd) (fun up=>wotsKey p 0 up.2)
        (fun _=>rfl) (k (.inl 0))
        (fun up ans=>link (next (s.save up.1 0 up.2 (Flow.rank 0 ans))) k)
        ys2 hBsDiv hBf hM0 (fun w _=>sp.core_hard rd w) hF0 hs_branch hn_branch
      dsimp only [Bsearch]; rw [hf]; simp only [↓reduceIte]
      have heq : S.Sr 0 * S.z ^ S.ftsSearchExp cls * (S.z * (Bs / S.z ^ s0)) +
          S.z ^ S.ftsHardPre * S.pL 0 * Bf =
          S.Sr 0 * S.z ^ (S.ftsSearchExp cls + 1) * (Bs / S.z ^ s0) +
          S.z ^ S.ftsHardPre * S.pL 0 * Bf:=by
        rw [Rat.pow_succ]
        generalize S.z ^ S.ftsSearchExp cls=w1
        grind
      rwa [heq] at hbr
    | false =>
      dsimp only [Bsearch]; rw [hf]; simp only [Bool.false_eq_true,↓reduceIte]
      exact mgfLe_stage_branch_old hz1 (sp.core rd) (fun up=>wotsKey p 0 up.2)
        (fun _=>rfl) (k (.inl 0))
        (fun up ans=>link (next (s.save up.1 0 up.2 (Flow.rank 0 ans))) k)
        ys2 hBsDiv hBf (fun w _=>sp.core_hard rd w) hs_branch hn_branch
  refine mgfLe_mono houter ?_
  have hhard1 : S.z ^ (S.ftsHardPre + 1) ≤ S.zC 0 :=
    Rat.le_trans (rat_pow_mono_exp hz1 S.h_fts_hard) (S.hrow 8)
  have hhard0 : S.z ^ S.ftsHardPre ≤ S.zC 0 :=
    Rat.le_trans (rat_pow_mono_exp hz1 (Nat.le_succ _)) hhard1
  have hsib0 : S.z ^ s0 ≤ S.sib 0:=S.z_sib0_le
  have hdiv_eq : S.z ^ s0 * (Bs / S.z ^ s0)=Bs:=rat_mul_div_cancel_left hne0
  cases fresh with
  | true =>
    dsimp only [Bsearch]; simp only [↓reduceIte]
    have hf1 : S.z ^ (S.rdC cls + (S.ftsSearchExp cls + 1)) ≤ S.rowBound ⟨1 + cls.val, by omega⟩ :=
      Rat.le_trans (rat_pow_mono_exp hz1 (S.h_fts_fresh cls)) (S.hrow _)
    have hf2 : S.z ^ S.rdC cls ≤ S.rowBound ⟨1 + cls.val, by omega⟩ :=
      Rat.le_trans (rat_pow_mono_exp hz1 (Nat.le_trans (Nat.le_add_right _ _) (S.h_fts_fresh cls))) (S.hrow _)
    have ht1 : S.Sr 0 * S.z ^ (S.rdC cls + (S.ftsSearchExp cls + 1)) * Bs ≤
        S.rowBound ⟨1 + cls.val,by omega⟩ * (S.Sr 0 * Bs):=by
      have h1:=Rat.mul_le_mul_of_nonneg_left hf1 (S.hSr_nn 0)
      have h2:=Rat.mul_le_mul_of_nonneg_right h1 hBs
      grind
    have ht2 : S.z ^ S.rdC cls * (S.z ^ S.ftsHardPre * S.z ^ s0 * S.pL 0 * Bf) ≤
        S.rowBound ⟨1 + cls.val,by omega⟩ * (S.fFail 0 * Bf):=by
      unfold SignerSheet.fFail
      have h1 : S.z ^ S.ftsHardPre * S.z ^ s0 ≤ S.zC 0 * S.sib 0 :=
        rat_mul_le_mul hhard0 hsib0 (rat_pow_nonneg hz0 s0) (S.hzC_nn 0)
      have h2 : S.z ^ S.ftsHardPre * S.z ^ s0 * (S.pL 0 * Bf) ≤
          S.zC 0 * S.sib 0 * (S.pL 0 * Bf) :=
        Rat.mul_le_mul_of_nonneg_right h1 (Rat.mul_nonneg (S.hpL_nn 0) hBf)
      have h3 : S.z ^ S.rdC cls * (S.z ^ S.ftsHardPre * S.z ^ s0 * (S.pL 0 * Bf)) ≤
          S.rowBound ⟨1 + cls.val,by omega⟩ * (S.zC 0 * S.sib 0 * (S.pL 0 * Bf)) :=
        rat_mul_le_mul hf2 h2
          (Rat.mul_nonneg (Rat.mul_nonneg (rat_pow_nonneg hz0 _) (rat_pow_nonneg hz0 _))
            (Rat.mul_nonneg (S.hpL_nn 0) hBf))
          (S.hrow_nn _)
      grind
    have hpow : S.z ^ (S.rdC cls + (S.ftsSearchExp cls + 1)) =
        S.z ^ S.rdC cls * S.z ^ (S.ftsSearchExp cls + 1):=rat_pow_add S.z _ _
    have heq_lhs : S.z ^ s0 * (S.z ^ S.rdC cls *
        (S.Sr 0 * S.z ^ (S.ftsSearchExp cls + 1) * (Bs / S.z ^ s0) +
          S.z ^ S.ftsHardPre * S.pL 0 * Bf)) =
        S.Sr 0 * S.z ^ (S.rdC cls + (S.ftsSearchExp cls + 1)) * Bs +
        S.z ^ S.rdC cls * (S.z ^ S.ftsHardPre * S.z ^ s0 * S.pL 0 * Bf):=by
      rw [hpow]
      generalize Bs / S.z ^ s0=d0 at hdiv_eq ⊢
      generalize S.z ^ s0=w0 at hdiv_eq ⊢
      generalize S.z ^ S.rdC cls=w1
      generalize S.z ^ (S.ftsSearchExp cls + 1)=w2
      generalize S.z ^ S.ftsHardPre=w3
      grind
    rw [heq_lhs]
    grind
  | false =>
    dsimp only [Bsearch]; simp only [Bool.false_eq_true,↓reduceIte]
    have hrd : S.z ^ S.rdC cls ≤ S.rowBound 15 :=
      Rat.le_trans (rat_pow_mono_exp hz1 (S.h_fts_rd_old cls)) (S.hrow 15)
    have h1 : S.z ^ (S.ftsHardPre + 1) * (Bs + S.z ^ s0 * Bf) ≤
        S.zC 0 * (Bs + S.sib 0 * Bf):=by
      have hb : Bs + S.z ^ s0 * Bf ≤ Bs + S.sib 0 * Bf:=by
        have:=Rat.mul_le_mul_of_nonneg_right hsib0 hBf
        grind
      exact rat_mul_le_mul hhard1 hb
        (by have:=Rat.mul_nonneg (rat_pow_nonneg hz0 s0) hBf; grind) (S.hzC_nn 0)
    have h2 : S.z ^ S.rdC cls * (S.z ^ (S.ftsHardPre + 1) * (Bs + S.z ^ s0 * Bf)) ≤
        S.rowBound 15 * (S.zC 0 * (Bs + S.sib 0 * Bf)) :=
      rat_mul_le_mul hrd h1
        (Rat.mul_nonneg (rat_pow_nonneg hz0 _)
          (by have:=Rat.mul_nonneg (rat_pow_nonneg hz0 s0) hBf; grind))
        (S.hrow_nn 15)
    have heq_lhs : S.z ^ s0 * (S.z ^ S.rdC cls * (S.z ^ (S.ftsHardPre + 1) * (Bs / S.z ^ s0 + Bf))) =
        S.z ^ S.rdC cls * (S.z ^ (S.ftsHardPre + 1) * (Bs + S.z ^ s0 * Bf)):=by
      generalize Bs / S.z ^ s0=d0 at hdiv_eq ⊢
      generalize S.z ^ s0=w0 at hdiv_eq ⊢
      generalize S.z ^ S.rdC cls=w1
      generalize S.z ^ (S.ftsHardPre + 1)=w2
      grind
    rw [heq_lhs]
    exact h2
theorem flow_stageTree_mgfLe1 {M R : Type} {sk : Secret} {msg : Message}
    {S : SignerSheet} {s : Signer M}
    (A : FlowSignerAssumptions1 sk msg S s)
    (top : Top) (d : Draw) (v : Fin 3) (x : M)
    (hx : A.StateOK top d ⟨v.val + 1,by omega⟩ x)
    (next : M→ Job (Nat ⊕ CodecValue))
    (k : Nat ⊕ CodecValue→ Job R)
    (xs0 xs : List World)
    (hsub : SubBal (flowQueryLayout1 sk msg) xs0 d.pos (v.val + 1) v.val xs)
    (fresh : Bool)
    (hcov : fresh=true→ ∀ q,(flowQueryLayout1 sk msg).isCov ⟨v.val + 1,by omega⟩ d.pos q→ Balanced xs0 q)
    (hTQ : fresh=true→ ∀ q,(flowQueryLayout1 sk msg).isTQ v d.pos q→ Balanced xs0 q)
    {Bs Bf : Rat} (hBs : 0 ≤ Bs) (hBf : 0 ≤ Bf)
    (hs : ∀ y ys,
      (∀ hv : v.val < 2,A.StateOK top d ⟨v.val + 2,by omega⟩ y)→
      SubBal (flowQueryLayout1 sk msg) xs0 d.pos (v.val + 2) (v.val + 1) ys→
      S.z ^ S.nextSibC v * mgfSum S.z (link (next y) k) ys ≤ Bs * (ys.length : Rat))
    (hn : ∀ ys,SubBal (flowQueryLayout1 sk msg) xs0 d.pos (v.val + 2) (v.val + 1) ys→
      mgfLe S.z (k (.inl (v.val + 1))) ys Bf) :
    S.z ^ S.sibC v * mgfSum S.z (link (stage s (seedOf sk) top d ⟨v.val + 1, by omega⟩ x next) k) xs ≤
      (if fresh then S.Sr ⟨v.val + 1, by omega⟩ * S.zT ⟨v.val, by omega⟩ * Bs + S.fFail ⟨v.val + 1, by omega⟩ * Bf
       else S.zC ⟨v.val + 1,by omega⟩ * (Bs + S.sib ⟨v.val + 1,by omega⟩ * Bf)) *
      (xs.length : Rat):=by
  let L:=flowQueryLayout1 sk msg
  let p:=d.pos
  let lv : Layer:=⟨v.val + 1,by omega⟩
  let sCur:=S.sibC v
  let sNxt:=S.nextSibC v
  have hz0:=S.hz0
  have hz1:=S.hz1
  have hposN : 0 < S.z ^ sNxt:=rat_pow_pos hz1 sNxt
  have hneN : S.z ^ sNxt ≠ 0:=rat_pow_ne_zero hz1 sNxt
  have hBsDiv : 0 ≤ Bs / S.z ^ sNxt:=rat_div_nonneg hBs (Rat.le_of_lt hposN)
  let Bsearch : Rat :=
    if fresh then
      S.Sr lv * S.z ^ (S.treeSearchExp v + 1) * (Bs / S.z ^ sNxt) +
        S.z ^ S.treeHardPre v * S.pL lv * Bf
    else
      S.z ^ (S.treeHardPre v + 1) * (Bs / S.z ^ sNxt + Bf)
  have hBsearch_nn : 0 ≤ Bsearch:=by
    dsimp only [Bsearch]
    cases fresh with
    | true =>
      have h1:=Rat.mul_nonneg (Rat.mul_nonneg (S.hSr_nn lv) (rat_pow_nonneg hz0 (S.treeSearchExp v + 1))) hBsDiv
      have h2:=Rat.mul_nonneg (Rat.mul_nonneg (rat_pow_nonneg hz0 (S.treeHardPre v)) (S.hpL_nn lv)) hBf
      grind
    | false =>
      have h1:=rat_pow_nonneg hz0 (S.treeHardPre v + 1)
      have h2 : 0 ≤ Bs / S.z ^ sNxt + Bf:=by grind
      exact Rat.mul_nonneg h1 h2
  have hlvs_nn : 0 ≤ S.z ^ S.lvsC v * Bsearch :=
    Rat.mul_nonneg (rat_pow_nonneg hz0 _) hBsearch_nn
  let prePlan : Job (M × Node) :=
    if lv=3 then .done (x,top.first p.f3) else s.prepare (seedOf sk) top d lv x
  have hpre_reads : Reads L.isPlain prePlan:=by
    dsimp only [prePlan]
    by_cases h3 : lv=3
    · rw [if_pos h3]; exact read_done _
    · rw [if_neg h3]
      have hlt : v.val + 1 < 3:=by
        have hne : v.val + 1 ≠ 3:=fun e=>h3 (Fin.ext (by dsimp only [lv]; omega))
        have:=v.isLt; omega
      have hfin : lv=⟨(⟨v.val + 1,hlt⟩ : Fin 3).val,by omega⟩:=rfl
      rw [hfin]
      exact A.prepare_reads top d ⟨v.val + 1,hlt⟩ x
  have hpre_blocks : ∀ h,blocks (play h prePlan).1 ≤ sNxt:=by
    intro h
    dsimp only [prePlan,sNxt,SignerSheet.nextSibC]
    by_cases hv : v.val < 2
    · have hne3 : lv ≠ 3:=fun e=>by
        have:=congrArg Fin.val e; dsimp only [lv] at this; omega
      rw [if_neg hne3,dif_pos hv]
      exact A.prepare_blocks top d ⟨v.val + 1,by omega⟩ x h
    · have heq3 : lv = 3 := Fin.ext (by dsimp only [lv]; omega)
      rw [if_pos heq3,dif_neg hv]
      simp [play,blocks]
  have hpre_ok : ∀ h,A.PreOK top d lv (play h prePlan).2.1:=by
    intro h
    dsimp only [prePlan]
    by_cases hv : v.val < 2
    · have hne3 : lv ≠ 3:=fun e=>by
        have:=congrArg Fin.val e; dsimp only [lv] at this; omega
      rw [if_neg hne3]
      exact A.prepare_ok top d ⟨v.val + 1,by omega⟩ x h hx
    · have heq3 : lv = 3 := Fin.ext (by dsimp only [lv]; omega)
      rw [if_pos heq3,heq3]
      exact A.layer3_ok top d x (heq3 ▸ hx)
  have hstage_eq : link (stage s (seedOf sk) top d lv x next) k =
      link prePlan fun pre =>
        link (search (fun u=>s.next (seedOf sk) top d lv u pre.2) p lv pre.2 (limit lv) 13 pre.1)
          (stageCont (fun up : M × Pair=>wotsKey p lv up.2) (k (.inl lv.val))
            (fun up ans=>link (next (s.save up.1 lv up.2 (Flow.rank lv ans))) k)):=by
    unfold stage
    dsimp only [prePlan]
    rw [link_assoc]
    congr 1; funext pre
    rw [link_assoc]
    congr 1; funext sel
    cases sel with
    | none=>rfl
    | some up =>
      rcases up with ⟨u,pair⟩
      rfl
  rw [hstage_eq]
  have houter : mgfLe S.z (link prePlan fun pre =>
      link (search (fun u=>s.next (seedOf sk) top d lv u pre.2) p lv pre.2 (limit lv) 13 pre.1)
        (stageCont (fun up : M × Pair=>wotsKey p lv up.2) (k (.inl lv.val))
          (fun up ans=>link (next (s.save up.1 lv up.2 (Flow.rank lv ans))) k))) xs
      (S.z ^ sNxt * (S.z ^ S.lvsC v * Bsearch)):=by
    refine mgfLe_link hz0 prePlan _ xs hlvs_nn
      (mgfLe_of_blocks_le hz1 fun h _=>hpre_blocks h) ?_
    intro h _
    let pre:=(play h prePlan).2
    let ys1:=fiber prePlan (play h prePlan) xs
    have hpok : A.PreOK top d lv pre.1:=hpre_ok h
    have hsub1 : SubBal L xs0 p (v.val + 1) v.val ys1 :=
      subBal_fiber_reads (weaker hpre_reads fun _ hp => .inl hp) hsub _
    let sp:=A.tree_split top d v pre.2 pre.1 hpok
    rw [sp.eq_plan,link_assoc]
    refine mgfLe_link hz0 sp.prep _ ys1 hBsearch_nn
      (mgfLe_of_blocks_le hz1 fun g _=>sp.prep_blocks g) ?_
    intro g _
    let lvs:=(play g sp.prep).2
    let ys2:=fiber sp.prep (play g sp.prep) ys1
    have hsub2 : SubBal L xs0 p (v.val + 1) v.val ys2 :=
      subBal_fiber_reads (weaker sp.prep_reads fun _ hp => .inl hp) hsub1 _
    have hcore_mine : Reads (Mine L p (v.val + 2) (v.val + 1)) (sp.core lvs) :=
      weaker (sp.core_reads lvs) fun q hq=>by
        rcases hq with hq | hq
        · exact .inr (.inr (.inl ⟨lv,by dsimp only [lv]; omega,hq⟩))
        · exact .inr (.inr (.inr ⟨v,by omega,hq⟩))
    have hsub_core : ∀ w ∈ ys2,
        SubBal L xs0 p (v.val + 2) (v.val + 1) (fiber (sp.core lvs) (play w (sp.core lvs)) ys2) :=
      fun w _=>subBal_fiber_reads hcore_mine (subBal_mono (by omega) (by omega) hsub2) _
    have hs_branch : ∀ w ∈ ys2,∀ up : M × Pair,(play w (sp.core lvs)).2=some up→ ∀ ans,
        mgfLe S.z (link (next (s.save up.1 lv up.2 (Flow.rank lv ans))) k)
          (filterP (fiber (sp.core lvs) (play w (sp.core lvs)) ys2) fun w' => w' (wotsKey p lv up.2) = ans)
          (Bs / S.z ^ sNxt):=by
      intro w hw up hout ans
      have hgw : play w sp.prep=play g sp.prep:=(mem_filterP.mp hw).2
      have hsearch_eq : (play w (search (fun u=>s.next (seedOf sk) top d lv u pre.2)
          p lv pre.2 (limit lv) 13 pre.1)).2=some up:=by
        rw [sp.eq_plan,play_link,hgw]
        exact hout
      have hst_next : ∀ hv : v.val < 2, A.StateOK top d ⟨v.val + 2, by omega⟩
          (s.save up.1 lv up.2 (Flow.rank lv ans)):=fun hv =>
        A.save_ok top d ⟨v.val + 1,by omega⟩ pre.2 pre.1 w up.1 up.2 (Flow.rank lv ans) hpok hsearch_eq
      have hsub_ans : SubBal L xs0 p (v.val + 2) (v.val + 1)
          (filterP (fiber (sp.core lvs) (play w (sp.core lvs)) ys2) fun w' => w' (wotsKey p lv up.2) = ans) :=
        subBal_filterP_answer (.inr (.inr (.inl ⟨lv, by dsimp only [lv]; omega, wotsKey_isCov1 sk msg p lv up.2⟩)))
          (hsub_core w hw) ans
      exact mgfLe_div_of_mul_le hz1 (hs _ _ hst_next hsub_ans)
    have hn_branch : ∀ w ∈ ys2,(play w (sp.core lvs)).2=none→
        mgfLe S.z (k (.inl lv.val)) (fiber (sp.core lvs) (play w (sp.core lvs)) ys2) Bf :=
      fun w hw _=>hn _ (hsub_core w hw)
    cases hf : fresh with
    | true =>
      have hbal : ∀ q,L.isCov lv p q∨L.isTQ v p q→ Balanced ys2 q:=fun q hq=>by
        rcases hq with hc | htq
        · exact hsub2 q (hcov hf q hc) (not_mine_of_cov hc (by dsimp only [lv]; omega))
        · exact hsub2 q (hTQ hf q htq) (not_mine_of_tq htq (Nat.le_refl _))
      have hM0:=sp.core_fresh_mgf lvs ys2 hbal
      have hF0:=sp.core_fresh_fail lvs ys2 hbal
      have hbr:=mgfLe_stage_branch_fresh hz1 (sp.core lvs) (fun up=>wotsKey p lv up.2)
        (fun _=>rfl) (k (.inl lv.val))
        (fun up ans=>link (next (s.save up.1 lv up.2 (Flow.rank lv ans))) k)
        ys2 hBsDiv hBf hM0 (fun w _=>sp.core_hard lvs w) hF0 hs_branch hn_branch
      dsimp only [Bsearch]; rw [hf]; simp only [↓reduceIte]
      have heq : S.Sr lv * S.z ^ S.treeSearchExp v * (S.z * (Bs / S.z ^ sNxt)) +
          S.z ^ S.treeHardPre v * S.pL lv * Bf =
          S.Sr lv * S.z ^ (S.treeSearchExp v + 1) * (Bs / S.z ^ sNxt) +
          S.z ^ S.treeHardPre v * S.pL lv * Bf:=by
        rw [Rat.pow_succ]
        generalize S.z ^ S.treeSearchExp v=w1
        grind
      rwa [heq] at hbr
    | false =>
      dsimp only [Bsearch]; rw [hf]; simp only [Bool.false_eq_true,↓reduceIte]
      exact mgfLe_stage_branch_old hz1 (sp.core lvs) (fun up=>wotsKey p lv up.2)
        (fun _=>rfl) (k (.inl lv.val))
        (fun up ans=>link (next (s.save up.1 lv up.2 (Flow.rank lv ans))) k)
        ys2 hBsDiv hBf (fun w _=>sp.core_hard lvs w) hs_branch hn_branch
  have hmul:=Rat.mul_le_mul_of_nonneg_left houter (rat_pow_nonneg hz0 sCur)
  have hcoef : S.z ^ sCur * (S.z ^ sNxt * (S.z ^ S.lvsC v * Bsearch)) ≤
      if fresh then S.Sr lv * S.zT ⟨v.val,by omega⟩ * Bs + S.fFail lv * Bf
      else S.zC lv * (Bs + S.sib lv * Bf):=by
    have hfresh_pow : S.z ^ (sCur + S.lvsC v + (S.treeSearchExp v + 1)) ≤ S.zT ⟨v.val, by omega⟩ :=
      Rat.le_trans (rat_pow_mono_exp hz1 (S.h_tree_fresh v)) (S.hrow _)
    have hhard1 : S.z ^ (sCur + S.lvsC v + (S.treeHardPre v + 1)) ≤ S.zC lv:=by
      have hidx : (⟨8 + lv.val, by omega⟩ : Fin 16) = ⟨9 + v.val, by omega⟩ :=
        Fin.ext (by dsimp only [lv]; omega)
      unfold SignerSheet.zC; rw [hidx]
      exact Rat.le_trans (rat_pow_mono_exp hz1 (S.h_tree_hard v)) (S.hrow _)
    have hhard0 : S.z ^ (sCur + S.lvsC v + S.treeHardPre v) ≤ S.zC lv :=
      Rat.le_trans (rat_pow_mono_exp hz1 (by omega)) hhard1
    have hsibN : S.z ^ sNxt ≤ S.sib lv:=S.z_nextSib_le v
    have hdiv_eq : S.z ^ sNxt * (Bs / S.z ^ sNxt)=Bs:=rat_mul_div_cancel_left hneN
    cases fresh with
    | true =>
      dsimp only [Bsearch]; simp only [↓reduceIte]
      have ht1 : S.Sr lv * S.z ^ (sCur + S.lvsC v + (S.treeSearchExp v + 1)) * Bs ≤
          S.Sr lv * S.zT ⟨v.val,by omega⟩ * Bs:=by
        have h1:=Rat.mul_le_mul_of_nonneg_left hfresh_pow (S.hSr_nn lv)
        exact Rat.mul_le_mul_of_nonneg_right h1 hBs
      have ht2 : S.z ^ (sCur + S.lvsC v + S.treeHardPre v) * S.z ^ sNxt * S.pL lv * Bf ≤
          S.fFail lv * Bf:=by
        unfold SignerSheet.fFail
        have h1:=rat_mul_le_mul hhard0 hsibN (rat_pow_nonneg hz0 sNxt) (S.hzC_nn lv)
        have h2:=Rat.mul_le_mul_of_nonneg_right h1 (S.hpL_nn lv)
        exact Rat.mul_le_mul_of_nonneg_right h2 hBf
      have hp1 : S.z ^ (sCur + S.lvsC v + (S.treeSearchExp v + 1)) =
          S.z ^ sCur * S.z ^ S.lvsC v * S.z ^ (S.treeSearchExp v + 1):=by
        rw [rat_pow_add,rat_pow_add]
      have hp2 : S.z ^ (sCur + S.lvsC v + S.treeHardPre v) =
          S.z ^ sCur * S.z ^ S.lvsC v * S.z ^ S.treeHardPre v:=by
        rw [rat_pow_add,rat_pow_add]
      have heq_lhs : S.z ^ sCur * (S.z ^ sNxt * (S.z ^ S.lvsC v *
          (S.Sr lv * S.z ^ (S.treeSearchExp v + 1) * (Bs / S.z ^ sNxt) +
            S.z ^ S.treeHardPre v * S.pL lv * Bf))) =
          S.Sr lv * S.z ^ (sCur + S.lvsC v + (S.treeSearchExp v + 1)) * Bs +
          S.z ^ (sCur + S.lvsC v + S.treeHardPre v) * S.z ^ sNxt * S.pL lv * Bf:=by
        rw [hp1,hp2]
        generalize Bs / S.z ^ sNxt=d0 at hdiv_eq ⊢
        generalize S.z ^ sNxt=wn at hdiv_eq ⊢
        generalize S.z ^ sCur=wc
        generalize S.z ^ S.lvsC v=wl
        generalize S.z ^ (S.treeSearchExp v + 1)=we
        generalize S.z ^ S.treeHardPre v=wh
        grind
      rw [heq_lhs]
      grind
    | false =>
      dsimp only [Bsearch]; simp only [Bool.false_eq_true,↓reduceIte]
      have hb : Bs + S.z ^ sNxt * Bf ≤ Bs + S.sib lv * Bf:=by
        have:=Rat.mul_le_mul_of_nonneg_right hsibN hBf
        grind
      have h1:=rat_mul_le_mul hhard1 hb
        (by have:=Rat.mul_nonneg (rat_pow_nonneg hz0 sNxt) hBf; grind) (S.hzC_nn lv)
      have hp2 : S.z ^ (sCur + S.lvsC v + (S.treeHardPre v + 1)) =
          S.z ^ sCur * S.z ^ S.lvsC v * S.z ^ (S.treeHardPre v + 1):=by
        rw [rat_pow_add,rat_pow_add]
      have heq_lhs : S.z ^ sCur * (S.z ^ sNxt * (S.z ^ S.lvsC v *
          (S.z ^ (S.treeHardPre v + 1) * (Bs / S.z ^ sNxt + Bf)))) =
          S.z ^ (sCur + S.lvsC v + (S.treeHardPre v + 1)) * (Bs + S.z ^ sNxt * Bf):=by
        rw [hp2]
        generalize Bs / S.z ^ sNxt=d0 at hdiv_eq ⊢
        generalize S.z ^ sNxt=wn at hdiv_eq ⊢
        generalize S.z ^ sCur=wc
        generalize S.z ^ S.lvsC v=wl
        generalize S.z ^ (S.treeHardPre v + 1)=wh
        grind
      rw [heq_lhs]
      exact h1
  have hstep:=Rat.mul_le_mul_of_nonneg_right hcoef (rat_natCast_nonneg xs.length)
  rw [← Rat.mul_assoc] at hmul
  exact Rat.le_trans hmul hstep
theorem flow_attempt_mgfLe1 {M R : Type} {sk : Secret} {msg : Message}
    {S : SignerSheet} {s : Signer M}
    (A : FlowSignerAssumptions1 sk msg S s)
    (rows : List Node) (top : Top) (r : Salt) (d : Draw)
    (k : Nat ⊕ CodecValue→ Job R) (xs : List World) (fresh : Bool)
    (hcovUp : ∀ l : Layer,2 ≤ l.val→ ∀ q,(flowQueryLayout1 sk msg).isCov l d.pos q→ Balanced xs q)
    (hcovLo : fresh=true→ ∀ l : Layer,l.val < 2→ ∀ q,(flowQueryLayout1 sk msg).isCov l d.pos q→ Balanced xs q)
    (hTQUp : ∀ l : Fin 3,1 ≤ l.val→ ∀ q,(flowQueryLayout1 sk msg).isTQ l d.pos q→ Balanced xs q)
    (hTQLo : fresh=true→ ∀ q,(flowQueryLayout1 sk msg).isTQ 0 d.pos q ∨
      (flowQueryLayout1 sk msg).isFQ d.pos q→ Balanced xs q)
    {Bs Bf : Rat} (hBs : 0 ≤ Bs) (hBf : 0 ≤ Bf)
    (hsucc : ∀ v ys,mgfLe S.z (k (.inr v)) ys Bs)
    (hfail : ∀ l : Layer,∀ ys,
      SubBal (flowQueryLayout1 sk msg) xs d.pos (l.val + 1) l.val ys→
      mgfLe S.z (k (.inl l.val)) ys Bf) :
    mgfLe S.z (link (attempt s (seedOf sk) rows top r d) k) xs
      (if fresh then S.rowBound ⟨1 + (shClass d.pos).val, by omega⟩ * (S.k 0 * Bs + S.k 1 * Bf)
       else S.rowBound 15 * (S.k 2 * Bs + S.k 3 * Bf)):=by
  let L:=flowQueryLayout1 sk msg
  let p:=d.pos
  have hz1:=S.hz1
  have hz0:=S.hz0
  have hfin : ∀ w ys,
      S.z ^ S.nextSibC 2 * mgfSum S.z (link (link (s.finish (seedOf sk) top r d w)
        fun v => .done (.inr v.val)) k) ys ≤ (S.zT 3 * Bs) * (ys.length : Rat):=by
    intro w ys
    have hns2 : S.nextSibC 2=0:=by unfold SignerSheet.nextSibC; rw [dif_neg (by decide)]
    rw [hns2,Rat.pow_zero,Rat.one_mul,link_assoc]
    have h1 : mgfLe S.z (link (s.finish (seedOf sk) top r d w) fun v=>k (.inr v.val)) ys
        (S.z ^ S.opC * Bs) :=
      mgfLe_link hz0 (s.finish (seedOf sk) top r d w) (fun v=>k (.inr v.val)) ys hBs
        (mgfLe_of_blocks_le hz1 fun h _=>A.finish_blocks top r d w h)
        (fun h _=>hsucc _ _)
    have hop : S.z ^ S.opC ≤ S.zT 3:=Rat.le_trans (rat_pow_mono_exp hz1 S.h_opC) (S.hrow 7)
    exact mgfLe_mono h1 (Rat.mul_le_mul_of_nonneg_right hop hBs)
  let B3 : Rat:=S.Sr 3 * S.zT 2 * (S.zT 3 * Bs) + S.fFail 3 * Bf
  have hB3_nn : 0 ≤ B3:=by
    have h1:=Rat.mul_nonneg (Rat.mul_nonneg (S.hSr_nn 3) (S.hzT_nn 2))
      (Rat.mul_nonneg (S.hzT_nn 3) hBs)
    have h2:=Rat.mul_nonneg (S.hfFail_nn 3) hBf
    grind
  have hst3 : ∀ z ys,A.StateOK top d 3 z→ SubBal L xs p 3 2 ys→
      S.z ^ S.sibC 2 * mgfSum S.z (link (stage s (seedOf sk) top d 3 z fun w =>
        link (s.finish (seedOf sk) top r d w) fun v => .done (.inr v.val)) k) ys ≤
      B3 * (ys.length : Rat):=by
    intro z ys hz3 hsub3
    have h:=flow_stageTree_mgfLe1 A top d 2 z hz3
      (fun w=>link (s.finish (seedOf sk) top r d w) fun v => .done (.inr v.val))
      k xs ys hsub3 true
      (fun _ q hq=>hcovUp 3 (by decide) q hq)
      (fun _ q hq=>hTQUp 2 (by decide) q hq)
      (Rat.mul_nonneg (S.hzT_nn 3) hBs) hBf
      (fun w ys' _ _ => hfin w ys')
      (fun ys' hsub' => hfail 3 ys' (subBal_mono (by decide) (by decide) hsub'))
    simpa only [↓reduceIte, show (⟨(2 : Fin 3).val + 1, by omega⟩ : Fin 4) = 3 from rfl,
      show (⟨(2 : Fin 3).val,by omega⟩ : Fin 4)=2 from rfl] using h
  let B2 : Rat:=S.Sr 2 * S.zT 1 * B3 + S.fFail 2 * Bf
  have hB2_nn : 0 ≤ B2:=by
    have h1:=Rat.mul_nonneg (Rat.mul_nonneg (S.hSr_nn 2) (S.hzT_nn 1)) hB3_nn
    have h2:=Rat.mul_nonneg (S.hfFail_nn 2) hBf
    grind
  have hst2 : ∀ y ys,A.StateOK top d 2 y→ SubBal L xs p 2 1 ys→
      S.z ^ S.sibC 1 * mgfSum S.z (link (stage s (seedOf sk) top d 2 y fun z =>
        stage s (seedOf sk) top d 3 z fun w =>
          link (s.finish (seedOf sk) top r d w) fun v => .done (.inr v.val)) k) ys ≤
      B2 * (ys.length : Rat):=by
    intro y ys hy2 hsub2
    have h:=flow_stageTree_mgfLe1 A top d 1 y hy2
      (fun z=>stage s (seedOf sk) top d 3 z fun w =>
        link (s.finish (seedOf sk) top r d w) fun v => .done (.inr v.val))
      k xs ys hsub2 true
      (fun _ q hq=>hcovUp 2 (by decide) q hq)
      (fun _ q hq=>hTQUp 1 (by decide) q hq)
      hB3_nn hBf
      (fun z ys' hz3 hsub3 => hst3 z ys' (hz3 (by decide)) hsub3)
      (fun ys' hsub' => hfail 2 ys' (subBal_mono (by decide) (by decide) hsub'))
    simpa only [↓reduceIte, show (⟨(1 : Fin 3).val + 1, by omega⟩ : Fin 4) = 2 from rfl,
      show (⟨(1 : Fin 3).val,by omega⟩ : Fin 4)=1 from rfl] using h
  let B1 : Rat :=
    if fresh then S.Sr 1 * S.zT 0 * B2 + S.fFail 1 * Bf
    else S.zC 1 * (B2 + S.sib 1 * Bf)
  have hB1_nn : 0 ≤ B1:=by
    dsimp only [B1]
    cases fresh with
    | true =>
      have h1:=Rat.mul_nonneg (Rat.mul_nonneg (S.hSr_nn 1) (S.hzT_nn 0)) hB2_nn
      have h2:=Rat.mul_nonneg (S.hfFail_nn 1) hBf
      grind
    | false =>
      have h1:=Rat.mul_nonneg (S.hsib_nn 1) hBf
      exact Rat.mul_nonneg (S.hzC_nn 1) (by grind)
  have hst1 : ∀ y ys,A.StateOK top d 1 y→ SubBal L xs p 1 0 ys→
      S.z ^ S.sibC 0 * mgfSum S.z (link (stage s (seedOf sk) top d 1 y fun z =>
        stage s (seedOf sk) top d 2 z fun w =>
          stage s (seedOf sk) top d 3 w fun u =>
            link (s.finish (seedOf sk) top r d u) fun v => .done (.inr v.val)) k) ys ≤
      B1 * (ys.length : Rat):=by
    intro y ys hy1 hsub1
    exact flow_stageTree_mgfLe1 A top d 0 y hy1
      (fun z=>stage s (seedOf sk) top d 2 z fun w =>
        stage s (seedOf sk) top d 3 w fun u =>
          link (s.finish (seedOf sk) top r d u) fun v => .done (.inr v.val))
      k xs ys hsub1 fresh
      (fun hf q hq=>hcovLo hf 1 (by decide) q hq)
      (fun hf q hq=>hTQLo hf q (.inl hq))
      hB2_nn hBf
      (fun z ys' hz2 hsub2 => hst2 z ys' (hz2 (by decide)) hsub2)
      (fun ys' hsub' => hfail 1 ys' (subBal_mono (by decide) (by decide) hsub'))
  unfold attempt
  have hst0:=flow_stage0_mgfLe1 A top d (s.init (seedOf sk) rows top d) (A.init_ok rows top d)
    (fun x=>stage s (seedOf sk) top d 1 x fun y =>
      stage s (seedOf sk) top d 2 y fun z =>
        stage s (seedOf sk) top d 3 z fun w =>
          link (s.finish (seedOf sk) top r d w) fun v => .done (.inr v.val))
    k xs xs (subBal_refl L xs p 0 0) fresh
    (fun hf q hq=>hcovLo hf 0 (by decide) q hq)
    (fun hf q hq=>hTQLo hf q (.inr hq))
    hB1_nn hBf hst1
    (fun ys' hsub' => hfail 0 ys' (subBal_mono (by decide) (by decide) hsub'))
  refine mgfLe_mono hst0 ?_
  have hS : S.Sr 0 * (S.Sr 1 * S.zT 0 * (S.Sr 2 * S.zT 1 * (S.Sr 3 * S.zT 2 * S.zT 3))) ≤ S.k 0:=by
    have hk0:=S.hk0
    unfold SignerSheet.zT at *
    simp only [Fin.val_zero,Fin.val_one,Fin.val_two,show (3 : Fin 4).val=3 from rfl] at *
    grind
  have hF : S.fFail 0 + S.Sr 0 * (S.fFail 1 + S.Sr 1 * S.zT 0 *
      (S.fFail 2 + S.Sr 2 * S.zT 1 * S.fFail 3)) ≤ S.k 1:=by
    have hk1:=S.hk1
    unfold SignerSheet.fFail SignerSheet.zT SignerSheet.zC SignerSheet.sib at *
    simp only [Fin.val_zero,Fin.val_one,Fin.val_two,show (3 : Fin 4).val=3 from rfl,
      show (0 : Nat) < 3 by decide,show (1 : Nat) < 3 by decide,show (2 : Nat) < 3 by decide,
      show ¬ (3 : Nat) < 3 by decide,↓reduceDIte] at *
    grind
  have hOS : S.zC 0 * (S.zC 1 * (S.Sr 2 * S.zT 1 * (S.Sr 3 * S.zT 2 * S.zT 3))) ≤ S.k 2:=by
    have hk2:=S.hk2
    unfold SignerSheet.zT SignerSheet.zC at *
    simp only [Fin.val_zero,Fin.val_one,Fin.val_two,show (3 : Fin 4).val=3 from rfl] at *
    grind
  have hOF : S.zC 0 * (S.sib 0 + S.zC 1 * (S.sib 1 + S.fFail 2 + S.Sr 2 * S.zT 1 * S.fFail 3)) ≤ S.k 3:=by
    have hk3:=S.hk3
    unfold SignerSheet.fFail SignerSheet.zT SignerSheet.zC SignerSheet.sib at *
    simp only [Fin.val_zero,Fin.val_one,Fin.val_two,show (3 : Fin 4).val=3 from rfl,
      show (0 : Nat) < 3 by decide,show (1 : Nat) < 3 by decide,show (2 : Nat) < 3 by decide,
      show ¬ (3 : Nat) < 3 by decide,↓reduceDIte] at *
    grind
  cases fresh with
  | true =>
    dsimp only [B1,B2,B3]; simp only [↓reduceIte]
    have hinner :
        S.Sr 0 * (S.Sr 1 * S.zT 0 * (S.Sr 2 * S.zT 1 * (S.Sr 3 * S.zT 2 * (S.zT 3 * Bs) +
          S.fFail 3 * Bf) + S.fFail 2 * Bf) + S.fFail 1 * Bf) + S.fFail 0 * Bf ≤
        S.k 0 * Bs + S.k 1 * Bf:=by
      have hm1:=Rat.mul_le_mul_of_nonneg_right hS hBs
      have hm2:=Rat.mul_le_mul_of_nonneg_right hF hBf
      clear hfin hst3 hst2 hst1 hst0
      grind
    exact Rat.mul_le_mul_of_nonneg_left hinner (S.hrow_nn _)
  | false =>
    dsimp only [B1,B2,B3]; simp only [Bool.false_eq_true,↓reduceIte]
    have hinner :
        S.zC 0 * (S.zC 1 * (S.Sr 2 * S.zT 1 * (S.Sr 3 * S.zT 2 * (S.zT 3 * Bs) +
          S.fFail 3 * Bf) + S.fFail 2 * Bf + S.sib 1 * Bf) + S.sib 0 * Bf) ≤
        S.k 2 * Bs + S.k 3 * Bf:=by
      have hm1:=Rat.mul_le_mul_of_nonneg_right hOS hBs
      have hm2:=Rat.mul_le_mul_of_nonneg_right hOF hBf
      clear hfin hst3 hst2 hst1 hst0
      grind
    exact Rat.mul_le_mul_of_nonneg_left hinner (S.hrow_nn 15)
theorem matchesTarget_iff_pass (t : Target) (z : Answer) :
  matchesTarget t z ↔ Pass (fun _=>True) t z:=by
 rw [matches_pass]
 exact ⟨fun h=>⟨trivial,h⟩,fun h=>h.2⟩
theorem flow_scan_mgfLe1 {A : Type} {sk : Secret} {msg : Message}
    {S : SignerSheet} (hcap : S.rejCap=25)
    (t : Target) (salt : Answer) (a : Attempt A)
    (hAttempt : ∀ {R : Type} (r : Salt) (dw : Draw) (k : Nat ⊕ A→ Job R) (xs : List World)
      (fresh : Bool),
      (∀ l : Layer,2 ≤ l.val→ ∀ q,(flowQueryLayout1 sk msg).isCov l dw.pos q→ Balanced xs q)→
      (fresh=true→ ∀ l : Layer,l.val < 2→ ∀ q,(flowQueryLayout1 sk msg).isCov l dw.pos q→ Balanced xs q)→
      (∀ l : Fin 3,1 ≤ l.val→ ∀ q,(flowQueryLayout1 sk msg).isTQ l dw.pos q→ Balanced xs q)→
      (fresh=true→ ∀ q,(flowQueryLayout1 sk msg).isTQ 0 dw.pos q ∨
        (flowQueryLayout1 sk msg).isFQ dw.pos q→ Balanced xs q)→
      ∀ {Bs Bf : Rat},0 ≤ Bs→ 0 ≤ Bf→
      (∀ v ys,mgfLe S.z (k (.inr v)) ys Bs)→
      (∀ l : Layer,∀ ys,
        SubBal (flowQueryLayout1 sk msg) xs dw.pos (l.val + 1) l.val ys→
        mgfLe S.z (k (.inl l.val)) ys Bf)→
      (∀ l : Nat,3 < l→ ∀ ys,mgfLe S.z (k (.inl l)) ys Bf)→
      mgfLe S.z (link (a r dw) k) xs
        (if fresh then S.rowBound ⟨1 + (shClass dw.pos).val, by omega⟩ * (S.k 0 * Bs + S.k 1 * Bf)
         else S.rowBound 15 * (S.k 2 * Bs + S.k 3 * Bf))) :
    ∀ n i j (d : Dead) (dl : List (Fin 412 × Fin 512 × Fin 992)) (xs : List World),
      j ≤ 25→
      i + n ≤ FUEL_LIMIT→
      Inv (flowQueryLayout1 sk msg) salt i j d.upper d.middle dl xs→
      mgfLe S.z (scan t msg (saltOf salt) a n i j d) xs (S.U j):=by
  let L:=flowQueryLayout1 sk msg
  have hz0:=S.hz0
  have hz1:=S.hz1
  have hZR0:=S.hZR0
  intro n
  induction n with
  | zero =>
    intro i j d dl xs hj _ _
    rw [scan]
    exact mgfLe_done none xs (S.hU_one j (by omega))
  | succ n ih =>
    intro i j d dl xs hj hlim hinv
    have hUj1 : 1 ≤ S.U j:=S.hU_one j (by omega)
    have hUj0 : 0 ≤ S.U j:=S.hU_nn (by omega)
    have hUj1_one : 1 ≤ S.U (j + 1):=S.hU_one (j + 1) (by omega)
    have hUj1_nn : 0 ≤ S.U (j + 1):=S.hU_nn (by omega)
    have hi_lt : i < L.M_FTS:=by
      change i < FUEL_LIMIT; omega
    have hbal_q : Balanced xs (hashMsg (Flow.salt (saltOf salt) i) msg) :=
      hinv.msg i (Nat.le_refl i) hi_lt
    let Bpos : Position → Rat := fun p =>
      if skip d p then S.U j
      else if Old dl p then S.rowBound 15 * (S.k 2 + S.k 3 * S.U (j + 1))
      else S.rowBound ⟨1 + (shClass p).val,by omega⟩ * (S.k 0 + S.k 1 * S.U (j + 1))
    rw [scan]
    have hdig:=mgfLe_digest_step hz0 (hashMsg (Flow.salt (saltOf salt) i) msg) rfl
      (fun z =>
        if matchesTarget t z ∧ ¬ skip d (readDraw z).pos then
          link (a (Flow.salt (saltOf salt) i) (readDraw z)) fun
            | .inr v => .done (some (Flow.salt (saltOf salt) i,z,v))
            | .inl l =>
              if 3 < l∨j + 1 > 25 then .done none
              else scan t msg (saltOf salt) a n (i + 1) (j + 1) (retire d (readDraw z).pos l)
        else scan t msg (saltOf salt) a n (i + 1) j d)
      xs hbal_q t (S.U j) Bpos
      (fun z hmiss=>by
        have hmt : ¬ matchesTarget t z:=fun hm=>hmiss ((matchesTarget_iff_pass t z).mp hm)
        rw [if_neg (fun h=>hmt h.1)]
        exact ih (i + 1) j d dl _ hj (by omega) (hinv.after_digest hi_lt z))
      (fun z hpass=>by
        have hmt : matchesTarget t z:=(matchesTarget_iff_pass t z).mpr hpass
        let p:=(readDraw z).pos
        let xs' := filterP xs fun g => g (hashMsg (Flow.salt (saltOf salt) i) msg) = z
        have hinv' : Inv L salt (i + 1) j d.upper d.middle dl xs' :=
          hinv.after_digest hi_lt z
        dsimp only [Bpos]
        by_cases hsk : skip d p
        · rw [if_neg (fun h=>h.2 hsk),if_pos hsk]
          exact ih (i + 1) j d dl xs' hj (by omega) hinv'
        · rw [if_pos ⟨hmt,hsk⟩,if_neg hsk]
          have hfail_cont : ∀ l : Layer,∀ ys,
              SubBal L xs' p (l.val + 1) l.val ys →
              mgfLe S.z (if 3 < l.val∨j + 1 > 25 then .done none
                else scan t msg (saltOf salt) a n (i + 1) (j + 1) (retire d p l.val)) ys (S.U (j + 1)):=by
            intro l ys hsub
            by_cases hstop : 3 < l.val∨j + 1 > 25
            · rw [if_pos hstop]
              exact mgfLe_done none ys hUj1_one
            · rw [if_neg hstop]
              obtain ⟨dl',hinv_next⟩:=hinv'.after_reject p l.isLt hsub
              exact ih (i + 1) (j + 1) (retire d p l.val) dl' ys (by omega) (by omega) hinv_next
          have hfatal_cont : ∀ l : Nat,3 < l→ ∀ ys,
              mgfLe S.z (if 3 < l∨j + 1 > 25 then .done none
                else scan t msg (saltOf salt) a n (i + 1) (j + 1) (retire d p l)) ys (S.U (j + 1)):=by
            intro l hl ys
            rw [if_pos (.inl hl)]
            exact mgfLe_done none ys hUj1_one
          by_cases hold : Old dl p
          · rw [if_pos hold]
            have ha:=hAttempt (Flow.salt (saltOf salt) i) (readDraw z)
              (fun
                | .inr v => .done (some (Flow.salt (saltOf salt) i,z,v))
                | .inl l =>
                  if 3 < l∨j + 1 > 25 then .done none
                  else scan t msg (saltOf salt) a n (i + 1) (j + 1) (retire d p l))
              xs' false
              (fun l hl q hq=>hinv'.up p hsk l hl q hq)
              (fun hc=>by contradiction)
              (fun l hl q hq=>hinv'.up2 p hsk l hl q hq)
              (fun hc=>by contradiction)
              (Bs:=1) (Bf:=S.U (j + 1)) (by decide) hUj1_nn
              (fun v ys=>mgfLe_done _ ys Rat.le_refl)
              hfail_cont hfatal_cont
            simpa only [Bool.false_eq_true,↓reduceIte,Rat.mul_one] using ha
          · rw [if_neg hold]
            have ha:=hAttempt (Flow.salt (saltOf salt) i) (readDraw z)
              (fun
                | .inr v => .done (some (Flow.salt (saltOf salt) i,z,v))
                | .inl l =>
                  if 3 < l∨j + 1 > 25 then .done none
                  else scan t msg (saltOf salt) a n (i + 1) (j + 1) (retire d p l))
              xs' true
              (fun l hl q hq=>hinv'.up p hsk l hl q hq)
              (fun _ l hl q hq=>hinv'.low p hsk hold l hl q hq)
              (fun l hl q hq=>hinv'.up2 p hsk l hl q hq)
              (fun _ q hq=>hinv'.low2 p hsk hold q hq)
              (Bs:=1) (Bf:=S.U (j + 1)) (by decide) hUj1_nn
              (fun v ys=>mgfLe_done _ ys Rat.le_refl)
              hfail_cont hfatal_cont
            simpa only [↓reduceIte,Rat.mul_one] using ha)
    refine mgfLe_mono hdig ?_
    have hfresh_nn : 0 ≤ S.k 0 + S.k 1 * S.U (j + 1):=by
      have h1:=S.hk_nn 0
      have h2:=Rat.mul_nonneg (S.hk_nn 1) hUj1_nn
      grind
    have hold_nn : 0 ≤ S.rowBound 15 * (S.k 2 + S.k 3 * S.U (j + 1)):=by
      have h1:=S.hk_nn 2
      have h2:=Rat.mul_nonneg (S.hk_nn 3) hUj1_nn
      exact Rat.mul_nonneg (S.hrow_nn 15) (by grind)
    have hpt : ∀ p : Position,((slots p : Nat) : Rat) * Bpos p ≤
        (if Skip d.upper d.middle p then ((slots p : Nat) : Rat) * S.U j else 0) +
        (if Old dl p then ((slots p : Nat) : Rat) * (S.rowBound 15 * (S.k 2 + S.k 3 * S.U (j + 1))) else 0) +
        ((slots p : Nat) : Rat) * (S.rowBound ⟨1 + (shClass p).val,by omega⟩ * (S.k 0 + S.k 1 * S.U (j + 1))):=by
      intro p
      have hsl : (0 : Rat) ≤ (slots p : Rat):=rat_natCast_nonneg _
      have ht_skip : 0 ≤ if Skip d.upper d.middle p then ((slots p : Nat) : Rat) * S.U j else 0:=by
        split
        · exact Rat.mul_nonneg hsl hUj0
        · exact Rat.le_refl
      have ht_old : 0 ≤ if Old dl p then ((slots p : Nat) : Rat) * (S.rowBound 15 * (S.k 2 + S.k 3 * S.U (j + 1))) else 0:=by
        split
        · exact Rat.mul_nonneg hsl hold_nn
        · exact Rat.le_refl
      have ht_fresh : 0 ≤ ((slots p : Nat) : Rat) * (S.rowBound ⟨1 + (shClass p).val, by omega⟩ * (S.k 0 + S.k 1 * S.U (j + 1))) :=
        Rat.mul_nonneg hsl (Rat.mul_nonneg (S.hrow_nn _) hfresh_nn)
      dsimp only [Bpos]
      by_cases hsk : Skip d.upper d.middle p
      · have hsk' : skip d p := hsk
        rw [if_pos hsk',if_pos hsk]; grind
      · have hsk' : ¬ skip d p := hsk
        rw [if_neg hsk',if_neg hsk]
        by_cases hold : Old dl p
        · rw [if_pos hold,if_pos hold]; grind
        · rw [if_neg hold,if_neg hold]; grind
    have hsum1:=sumPos_mono _ _ hpt
    rw [sumPos_add,sumPos_add] at hsum1
    have hskip_sum : sumPos (fun p=>if Skip d.upper d.middle p then ((slots p : Nat) : Rat) * S.U j else 0) ≤
        ((j : Rat) * ((6 : Rat) / (Z3 : Rat)) * S.U j) * (Z : Rat):=by
      have hfactor : sumPos (fun p=>if Skip d.upper d.middle p then ((slots p : Nat) : Rat) * S.U j else 0) =
          S.U j * sumPos (fun p=>if Skip d.upper d.middle p then (slots p : Rat) else 0):=by
        rw [← sumPos_mul_left]
        apply sumPos_congr; intro p
        by_cases h : Skip d.upper d.middle p
        · rw [if_pos h,if_pos h]; grind
        · rw [if_neg h,if_neg h]; grind
      rw [hfactor]
      have hle:=sumPos_skip_le d.upper d.middle hinv.len
      have hmul:=Rat.mul_le_mul_of_nonneg_left hle hUj0
      grind
    have hold_sum : sumPos (fun p=>if Old dl p then ((slots p : Nat) : Rat) * (S.rowBound 15 * (S.k 2 + S.k 3 * S.U (j + 1))) else 0) ≤
        ((j : Rat) * ((6 : Rat) / (Z3 : Rat)) * ((6 : Rat) / ((512 * Z1 : Nat) : Rat)) *
          S.rowBound 15 * (S.k 2 + S.k 3 * S.U (j + 1))) * (Z : Rat):=by
      have hfactor : sumPos (fun p=>if Old dl p then ((slots p : Nat) : Rat) * (S.rowBound 15 * (S.k 2 + S.k 3 * S.U (j + 1))) else 0) =
          (S.rowBound 15 * (S.k 2 + S.k 3 * S.U (j + 1))) * sumPos (fun p=>if Old dl p then (slots p : Rat) else 0):=by
        rw [← sumPos_mul_left]
        apply sumPos_congr; intro p
        by_cases h : Old dl p
        · rw [if_pos h,if_pos h]; grind
        · rw [if_neg h,if_neg h]; grind
      rw [hfactor]
      have hle:=sumPos_old_le dl hinv.old
      have hmul:=Rat.mul_le_mul_of_nonneg_left hle hold_nn
      grind
    have hfresh_sum : sumPos (fun p => ((slots p : Nat) : Rat) * (S.rowBound ⟨1 + (shClass p).val, by omega⟩ * (S.k 0 + S.k 1 * S.U (j + 1)))) ≤
        (S.k 4 * (S.k 0 + S.k 1 * S.U (j + 1))) * (Z : Rat):=by
      have hfactor : sumPos (fun p => ((slots p : Nat) : Rat) * (S.rowBound ⟨1 + (shClass p).val, by omega⟩ * (S.k 0 + S.k 1 * S.U (j + 1)))) =
          (S.k 0 + S.k 1 * S.U (j + 1)) * sumPos (fun p=>((slots p : Nat) : Rat) * S.rowBound ⟨1 + (shClass p).val,by omega⟩):=by
        rw [← sumPos_mul_left]
        apply sumPos_congr; intro p; grind
      rw [hfactor]
      have hpart:=sumPos_by_class (fun c=>S.rowBound ⟨1 + c.val,by omega⟩)
      have hZ_ne : (Z : Rat) ≠ 0:=by decide +kernel
      have hZ_pos : (0 : Rat) < (Z : Rat):=by decide +kernel
      have hk4_mul :
          ((npos0 * 25 : Nat) : Rat) * S.rowBound 1 +
          ((npos1 * 30 : Nat) : Rat) * S.rowBound 2 +
          ((npos2 * 36 : Nat) : Rat) * S.rowBound 3 ≤ S.k 4 * (Z : Rat):=by
        have hm:=Rat.mul_le_mul_of_nonneg_right S.hk4 (Rat.le_of_lt hZ_pos)
        have hdiv : ∀ a b : Rat,a / (Z : Rat) * b * (Z : Rat)=a * b:=fun a b=>by
          rw [Rat.div_def]
          have hi : (Z : Rat)⁻¹ * (Z : Rat)=1:=Rat.inv_mul_cancel (Z : Rat) hZ_ne
          grind
        have hrewrite :
            (((npos0 * 25 : Nat) : Rat) / (Z : Rat) * S.rowBound 1 +
             ((npos1 * 30 : Nat) : Rat) / (Z : Rat) * S.rowBound 2 +
             ((npos2 * 36 : Nat) : Rat) / (Z : Rat) * S.rowBound 3) * (Z : Rat) =
            ((npos0 * 25 : Nat) : Rat) * S.rowBound 1 +
            ((npos1 * 30 : Nat) : Rat) * S.rowBound 2 +
            ((npos2 * 36 : Nat) : Rat) * S.rowBound 3:=by
          have d0:=hdiv ((npos0 * 25 : Nat) : Rat) (S.rowBound 1)
          have d1:=hdiv ((npos1 * 30 : Nat) : Rat) (S.rowBound 2)
          have d2:=hdiv ((npos2 * 36 : Nat) : Rat) (S.rowBound 3)
          grind
        rwa [hrewrite] at hm
      have hle : sumPos (fun p => ((slots p : Nat) : Rat) * S.rowBound ⟨1 + (shClass p).val, by omega⟩) ≤
          S.k 4 * (Z : Rat):=by
        rw [hpart]; exact hk4_mul
      have hmul:=Rat.mul_le_mul_of_nonneg_left hle hfresh_nn
      grind
    have hZ_pos : (0 : Rat) < (Z : Rat):=by decide +kernel
    have hZ_ne : (Z : Rat) ≠ 0:=by decide +kernel
    have hdiv_sum : sumPos (fun p=>((slots p : Nat) : Rat) * Bpos p) / (Z : Rat) ≤
        (j : Rat) * ((6 : Rat) / (Z3 : Rat)) * S.U j +
        S.k 4 * (S.k 0 + S.k 1 * S.U (j + 1)) +
        (j : Rat) * ((6 : Rat) / (Z3 : Rat)) * ((6 : Rat) / ((512 * Z1 : Nat) : Rat)) *
          S.rowBound 15 * (S.k 2 + S.k 3 * S.U (j + 1)):=by
      have htot : sumPos (fun p=>((slots p : Nat) : Rat) * Bpos p) ≤
          ((j : Rat) * ((6 : Rat) / (Z3 : Rat)) * S.U j +
           S.k 4 * (S.k 0 + S.k 1 * S.U (j + 1)) +
           (j : Rat) * ((6 : Rat) / (Z3 : Rat)) * ((6 : Rat) / ((512 * Z1 : Nat) : Rat)) *
             S.rowBound 15 * (S.k 2 + S.k 3 * S.U (j + 1))) * (Z : Rat):=by grind
      have hinv : (0 : Rat) ≤ (Z : Rat)⁻¹ := by
        have:=Rat.inv_pos.mpr hZ_pos; grind
      have hm:=Rat.mul_le_mul_of_nonneg_right htot hinv
      rw [Rat.div_def]
      have hi : (Z : Rat) * (Z : Rat)⁻¹ = 1:=Rat.mul_inv_cancel (Z : Rat) hZ_ne
      grind
    have hsum_div_eq : sumPos (fun p=>(slots p : Rat) / (Z : Rat) * Bpos p) =
        sumPos (fun p=>((slots p : Nat) : Rat) * Bpos p) / (Z : Rat):=by
      rw [Rat.div_def,Rat.mul_comm,← sumPos_mul_left]
      apply sumPos_congr; intro p
      rw [Rat.div_def]; grind
    have halpha_nn : 0 ≤ alpha:=by unfold alpha; decide +kernel
    have h1malpha_nn : 0 ≤ 1 - alpha:=by unfold alpha; decide +kernel
    rw [hsum_div_eq]
    have hinner : (1 - alpha) * S.U j + alpha * (sumPos (fun p=>((slots p : Nat) : Rat) * Bpos p) / (Z : Rat)) ≤
        (1 - alpha) * S.U j + alpha *
          ((j : Rat) * ((6 : Rat) / (Z3 : Rat)) * S.U j +
           S.k 4 * (S.k 0 + S.k 1 * S.U (j + 1)) +
           (j : Rat) * ((6 : Rat) / (Z3 : Rat)) * ((6 : Rat) / ((512 * Z1 : Nat) : Rat)) *
             S.rowBound 15 * (S.k 2 + S.k 3 * S.U (j + 1))):=by
      have:=Rat.mul_le_mul_of_nonneg_left hdiv_sum halpha_nn
      grind
    have hinner_nn : 0 ≤ (1 - alpha) * S.U j +
        alpha * (sumPos (fun p=>((slots p : Nat) : Rat) * Bpos p) / (Z : Rat)):=by
      have h1:=Rat.mul_nonneg h1malpha_nn hUj0
      have h2 : 0 ≤ sumPos (fun p=>((slots p : Nat) : Rat) * Bpos p) :=
        sumPos_nonneg (fun p=>((slots p : Nat) : Rat) * Bpos p) fun p=>by
          have hsl : (0 : Rat) ≤ (slots p : Rat):=rat_natCast_nonneg _
          dsimp only [Bpos]
          by_cases hsk : skip d p
          · rw [if_pos hsk]; exact Rat.mul_nonneg hsl hUj0
          · rw [if_neg hsk]
            by_cases hold : Old dl p
            · rw [if_pos hold]; exact Rat.mul_nonneg hsl hold_nn
            · rw [if_neg hold]; exact Rat.mul_nonneg hsl (Rat.mul_nonneg (S.hrow_nn _) hfresh_nn)
      have h3:=Rat.mul_nonneg halpha_nn (rat_div_nonneg h2 (Rat.le_of_lt hZ_pos))
      grind
    have houter_le:=rat_mul_le_mul S.hzZR hinner hinner_nn hZR0
    exact Rat.le_trans houter_le (S.hU_step j (by omega))
theorem flow_table_mgfLe1 {M : Type} {sk : Secret} {msg : Message}
    {S : SignerSheet} {s : Signer M}
    (A : FlowSignerAssumptions1 sk msg S s)
    (xs : List World) (hbal : OneBlockBalanced xs) :
    mgfLe S.z (table s (seedOf sk)) xs (S.rowBound 0):=by
  let L:=flowQueryLayout1 sk msg
  have hz0:=S.hz0
  have hz1:=S.hz1
  unfold table choose
  have h1 : mgfLe S.z (link (topRows (seedOf sk)) fun rows =>
      link (s.chooseTop rows) fun top => .done (rows,top)) xs
      (S.z ^ 382027 * S.z ^ (S.rowBlocks 0 - 382027)):=by
    refine mgfLe_link hz0 (topRows (seedOf sk))
      (fun rows=>link (s.chooseTop rows) fun top => .done (rows,top)) xs
      (rat_pow_nonneg hz0 _)
      (mgfLe_of_blocks_le hz1 fun h _=>Nat.le_of_eq (table_size (seedOf sk) h).2) ?_
    intro h _
    let rows:=(play h (topRows (seedOf sk))).2
    let ys:=fiber (topRows (seedOf sk)) (play h (topRows (seedOf sk))) xs
    have hbal_top : ∀ q,L.isTopQ q→ Balanced ys q:=fun q hq =>
      balanced_fiber_of_reads (topRows_reads_plain1 sk msg (seedOf sk))
        (fun hp=>L.plain_not_top q hp hq) (hbal q hq.1) _
    exact mgfLe_link_done (s.chooseTop rows) (fun top=>(rows,top)) ys
      (A.chooseTop_mgf rows ys hbal_top)
  refine mgfLe_mono h1 ?_
  rw [← rat_pow_add, Nat.add_sub_cancel' A.h_top_split]
  exact S.hrow 0
theorem flow_table_reads1 {M : Type} {sk : Secret} {msg : Message}
    {S : SignerSheet} {s : Signer M}
    (A : FlowSignerAssumptions1 sk msg S s) :
    Reads (fun q=>(flowQueryLayout1 sk msg).isPlain q∨(flowQueryLayout1 sk msg).isTopQ q)
      (table s (seedOf sk)):=by
  unfold table choose
  exact read_link (weaker (topRows_reads_plain1 sk msg (seedOf sk)) fun _ hp => .inl hp)
    fun rows=>read_link (A.chooseTop_reads rows) fun _=>read_done _
theorem flow_runSign_mgfLe1 {M : Type} {sk : Secret} {msg : Message}
    {S : SignerSheet} {s : Signer M}
    (A : FlowSignerAssumptions1 sk msg S s)
    (n : Nat) (hn : n ≤ FUEL_LIMIT)
    (xs : List World) (hbal : OneBlockBalanced xs) :
    mgfLe S.z (runSign s sk msg n) xs (S.rowBound 0 * S.ZR * S.U 0):=by
  let L:=flowQueryLayout1 sk msg
  have hz0:=S.hz0
  have hz1:=S.hz1
  have hZR0:=S.hZR0
  have hU0_one : 1 ≤ S.U 0:=S.hU_one 0 (Nat.zero_le _)
  have hU0_nn : 0 ≤ S.U 0:=S.hU_nn (Nat.zero_le _)
  have hZRU0_nn : 0 ≤ S.ZR * S.U 0:=Rat.mul_nonneg hZR0 hU0_nn
  have hZRU0_one : 1 ≤ S.ZR * S.U 0:=by
    have:=rat_mul_le_mul S.hZR1 hU0_one (by decide) hZR0
    grind
  unfold runSign
  have hmain : mgfLe S.z (link (table s (seedOf sk)) (after s sk msg n)) xs
      (S.rowBound 0 * (S.ZR * S.U 0)):=by
    refine mgfLe_link hz0 (table s (seedOf sk)) (after s sk msg n) xs hZRU0_nn
      (flow_table_mgfLe1 A xs hbal) ?_
    intro h _
    let ys:=fiber (table s (seedOf sk)) (play h (table s (seedOf sk))) xs
    have htab_reads:=flow_table_reads1 A
    change mgfLe S.z (after s sk msg n (play h (table s (seedOf sk))).2) ys (S.ZR * S.U 0)
    generalize (play h (table s (seedOf sk))).2=tab
    rcases tab with ⟨rows,opt⟩
    cases opt with
    | none =>
      unfold after
      exact mgfLe_done none ys hZRU0_one
    | some t =>
      unfold after
      have h1:=mgfLe_ask_const hz0 (secretMsg (prfOf sk) msg)
        (fun z=>link (scan t.target msg (saltOf z) (attempt s (seedOf sk) rows t) n 0 0 ⟨[],[]⟩)
          fun v => .done (encoded v)) ys (B:=S.U 0) fun z=>by
        let ys' := filterP ys fun g => g (secretMsg (prfOf sk) msg) = z
        have hinv0 : Inv L z 0 0 [] [] [] ys' := by
          refine ⟨?_,?_,?_,?_,?_,by simp,by simp⟩
          · intro i _ hi
            have hb1 : Balanced ys (L.msgQ z i) :=
              balanced_fiber_of_reads htab_reads
                (fun hq=>by
                  rcases hq with hq | hq
                  · exact L.plain_ne_msg z i _ hq rfl
                  · exact L.top_ne_msg z i _ hq rfl)
                (hbal _ (L.msgQ_block z i)) _
            exact balanced_filterP_answer (fun eq=>L.msg_ne_salt z i eq.symm) hb1 z
          · intro p _ l _ q hq
            have hb1 : Balanced ys q :=
              balanced_fiber_of_reads htab_reads
                (fun h' => by
                  rcases h' with h' | h'
                  · exact L.plain_not_cov l p q h' hq
                  · exact L.top_not_cov l p q h' hq)
                (hbal q hq.1) _
            exact balanced_filterP_answer (fun eq=>L.cov_ne_salt l p q hq eq.symm) hb1 z
          · intro p _ _ l _ q hq
            have hb1 : Balanced ys q :=
              balanced_fiber_of_reads htab_reads
                (fun h' => by
                  rcases h' with h' | h'
                  · exact L.plain_not_cov l p q h' hq
                  · exact L.top_not_cov l p q h' hq)
                (hbal q hq.1) _
            exact balanced_filterP_answer (fun eq=>L.cov_ne_salt l p q hq eq.symm) hb1 z
          · intro p _ l _ q hq
            have hb1 : Balanced ys q :=
              balanced_fiber_of_reads htab_reads
                (fun h' => by
                  rcases h' with h' | h'
                  · exact L.plain_not_tq l p q h' hq
                  · exact L.top_not_tq l p q h' hq)
                (hbal q hq.1) _
            exact balanced_filterP_answer (fun eq=>L.tq_ne_salt l p q hq eq.symm) hb1 z
          · intro p _ _ q hq
            have hb1 : Balanced ys q :=
              balanced_fiber_of_reads htab_reads
                (fun h' => by
                  rcases hq with hq | hq <;> rcases h' with h' | h'
                  · exact L.plain_not_tq 0 p q h' hq
                  · exact L.top_not_tq 0 p q h' hq
                  · exact L.plain_not_fq p q h' hq
                  · exact L.top_not_fq p q h' hq)
                (hbal q (by rcases hq with hq | hq; exact hq.1; exact hq.1)) _
            have hne : L.saltQ ≠ q:=fun eq=>by
              rcases hq with hq | hq
              · exact L.tq_ne_salt 0 p q hq eq.symm
              · exact L.fq_ne_salt p q hq eq.symm
            exact balanced_filterP_answer hne hb1 z
        have hscan:=flow_scan_mgfLe1 A.h_rejCap t.target z (attempt s (seedOf sk) rows t)
          (fun {_} r dw k xs_a fresh hcu hcl htu htl {_ _} hBs hBf hs hf _ =>
            flow_attempt_mgfLe1 A rows t r dw k xs_a fresh hcu hcl htu htl hBs hBf hs hf)
          n 0 0 ⟨[], []⟩ [] ys' (by decide) (by omega) hinv0
        exact mgfLe_link_done _ encoded ys' hscan
      rw [secretMsg_block,Nat.zero_add,Rat.pow_one] at h1
      exact mgfLe_mono h1 (Rat.mul_le_mul_of_nonneg_right S.hzZR hU0_nn)
  exact mgfLe_mono hmain (by rw [Rat.mul_assoc]; exact Rat.le_refl)
theorem flow_sign_budget1 {M : Type} {sk : Secret} {msg : Message} {s : Signer M}
    (A : FlowSignerAssumptions1 sk msg a156Sheet s)
    (xs : List World) (hbal : OneBlockBalanced xs) :
    mgfLe zSignHi (Flow.sign s sk msg) xs (TARGET_MGF : Rat) :=
  mgfLe_mono (flow_runSign_mgfLe1 A FUEL_LIMIT (Nat.le_refl FUEL_LIMIT) xs hbal) a156_moment_le
end A156.P2.Hard
end
end
section
namespace A156.Flow
open A156.Trace A156.Sampling A156.Paid A156.Window
open A156.Codec (CodecValue Slot)
def layerCarry (l : Layer) (z : Answer) : Codec.Cr (layerSlot l) :=
 ⟨grant l z,Nat.mod_lt _ (by cases layerSlot l <;> decide)⟩
def carries (msg a b c d : Answer) : Codec.Carries
 | .top=>carry msg
 | .layer0=>layerCarry 0 a
 | .layer1=>layerCarry 1 b
 | .layer2=>layerCarry 2 c
 | .layer3=>layerCarry 3 d
theorem all_joins (v : CodecValue) (z a b c d : Answer)
   (top : validTop v z) (h0 : validLayer v 0 a) (h1 : validLayer v 1 b)
   (h2 : validLayer v 2 c) (h3 : validLayer v 3 d) :
   Codec.checked (carries z a b c d) (Codec.encodeBytes v)=some v:=by
 refine Codec.checked_iff.mpr ⟨rfl,?_⟩
 intro s
 cases s
 · exact top.2.1
 · exact h0.2.2
 · exact h1.2.2
 · exact h2.2.2
 · exact h3.2.2
variable {u : Verifier} {h : World} {v : CodecValue} {p : Position} {top : Nat}
theorem pass_step {l : Layer} {q : Pair} {next : Pair→ Job Bool}
    (ok : (play h (layer u v p top l q next)).2=true) :
    validLayer v l (h (wotsKey p l q)) ∧ ∃ r,(play h (next r)).2=true:=by
  rw [layer,ask_result] at ok
  split at ok
  · rename_i accept
    rw [link_result] at ok
    exact ⟨accept,_,ok⟩
  exact False.elim (Bool.false_ne_true ok)
def joined (h : World) (m : Message) (v : CodecValue) (a b c d : Pair) :=
 let z:=h (hashMsg (BitVec.ofFin v.salt) m)
 let pos:=(readDraw z).pos
 let x:=fun l q=>h (wotsKey pos l q)
 Codec.checked (carries z (x 0 a) (x 1 b) (x 2 c) (x 3 d)) (Codec.encodeBytes v)=some v
theorem verify_joins (u : Verifier) (h : World) (pk : Key) (m : Message) (sig : Signature)
  (ok : (play h (verify u pk m sig)).2=true) :
  ∃ v a b c d last,Codec.decode sig=some v∧joined h m v a b c d ∧
   pkOf (h (rootKey last))=pk:=by
 obtain ⟨v,hv,vt,_⟩:=accepted u h pk m sig ok
 rw [verify,hv,check,ask_result,if_pos vt,paths,link_result] at ok
 obtain ⟨v0,b,t0⟩:=pass_step ok
 obtain ⟨v1,c,t1⟩:=pass_step t0
 obtain ⟨v2,d,t2⟩:=pass_step t1
 obtain ⟨v3,last,t3⟩:=pass_step t2
 rw [ask_result,done_result] at t3
 exact ⟨v,_,b,c,d,last,hv,all_joins v _ _ _ _ _ vt v0 v1 v2 v3,eq_of_beq t3⟩
end A156.Flow
end
section
namespace A156.Frozen
open A156.Flow A156.Trace A156.Window A156.Detach A156.Paid A156.Sampling
structure CoreJob (A : Type) where
 run : Job A
 safe : Reads Core run
variable {A B : Type}
instance : Monad CoreJob where
 pure x:=⟨.done x,read_done x⟩
 bind p k:=⟨link p.run (fun v=>(k v).run),read_link p.safe (fun v=>(k v).safe)⟩
def eval (h : World) (p : CoreJob A):=(play h p.run).2
theorem eval_pure (h : World) (x : A) : eval h (pure x : CoreJob A)=x:=rfl
theorem eval_bind (h : World) (p : CoreJob A) (k : A→ CoreJob B) :
  eval h (p >>= k)=eval h (k (eval h p)) :=
 link_result h p.run (fun v=>(k v).run)
theorem CoreJob.away (p : CoreJob A) : Reads Away p.run :=
 weaker p.safe (fun _=>core_away)
theorem CoreJob.noPrf (p : CoreJob A) : Reads NoPrf p.run :=
 weaker p.safe (fun _=>core_noPrf)
theorem CoreJob.stable (p : CoreJob A) {h g : World} (off : Same g h) :
    play g p.run=play h p.run:=exact_trace p.away off
def call (q : Query) (safe : Core q) : CoreJob Answer :=
 ⟨query q,read_ask q _ safe (fun _=>read_done _)⟩
def hash (bits kind l t i j step : Nat) (ns : List Node) : CoreJob Node:=do
 let a ← call (circuit kind l t i j step ns) (circuit_core ..)
 pure (project bits a)
def many (f : Nat→ CoreJob A) (n i : Nat) : CoreJob (List A) :=
 ⟨series (fun j=>(f j).run) n i,read_series _ n i (fun j=>(f j).safe)⟩
theorem eval_many (h : World) (f : Nat→ CoreJob A) (n i : Nat) :
  eval h (many f n i) = (List.range' i n).map (fun j => eval h (f j)) := by
 change (play h (series _ n i)).2=_
 induction n generalizing i with
 | zero=>rfl
 | succ n ih =>
  rw [series,link_result,link_result,done_result,ih,List.range'_succ,List.map_cons]
  rfl
def bg (pos layer owner : Nat) :=
 pos % 2^40 + layer % 256 * 2^40 + owner % 2^16 * 2^48
def terminalPRF (key : Key) (pos idx component : Nat) :=
 one (hdr 1 1 0 idx component 0 0 + bg pos 0 0 * 2^64 + key.toNat * 2^128)
theorem terminal_core (key : Key) (pos idx component : Nat) :
  Core (terminalPRF key pos idx component):=by
 rw [Core,terminalPRF,one_tag]
 unfold hdr
 omega
structure History where
 finish : Node
 values : List Node
 deriving Inhabited
def walk (step : Nat→ Node→ CoreJob Node) : Nat→ Nat→ Node→ CoreJob History
 | 0,_,v=>pure ⟨v,[v]⟩
 | n+1,i,v=>do
  let w ← step i v
  let z ← walk step n (i+1) w
  pure ⟨z.finish,v::z.values⟩
def opened (row : History) (cap d : Nat):=row.values.getD (cap-d) 0
end A156.Frozen
end
section
namespace A156.Frozen
open A156.Flow
def N : Nat→ Nat | 0=>512 | 1=>992 | 2=>512 | _=>412
def deep : Nat→ Nat | 0=>512 | 1=>960 | 2=>512 | _=>312
def ht : Nat→ Nat | 0=>9 | 1=>10 | 2=>9 | _=>9
def mb : List (List Nat):=[[6,9,8,8,6,4,4],[6,9,8,7,6,5,3,4],[5,9,8,7,6,5,4],[19,8,7,6,4,4,4],[6,9,9,4,4]]
def ls : List (List Nat):=[[7695,2083,801,524,223,86,63],[7894,2115,812,379,199,114,56,59],[6953,1996,795,379,202,117,74],[7183,1492,543,274,134,115,112],[6504,1919,1085,157,75]]
def R : Nat→ Nat | 0=>8 | 1=>8 | 2=>9 | 3=>12 | _=>33
def mNonce (t : Nat):=R t
def mCap (t d : Nat):=(ls.getD t []).getD (d-1) 1
def mBit (t d : Nat):=(mb.getD t []).getD (d-1) 0
def mTop : Nat→ Nat
 | 0=>limit 1 | 1=>limit 2 | 2=>limit 3 | 3=>1 | _=>limit 0
def newp {V : Type} (r : V→ V→ Bool) (xs ys : List V) (s : Nat) : List (V × V) :=
  if s % 2=0 then xs[s / 2]?.toList.flatMap fun x=>((ys.take (s / 2)).filter fun y=>r x y).map fun y=>(x,y)
  else ys[s / 2]?.toList.flatMap fun y=>((xs.take (s / 2 + 1)).filter fun x=>r x y).map fun x=>(x,y)
def disc {V : Type} (r : V→ V→ Bool) (xs ys : List V) : Nat→ List (V × V)
  | 0=>[]
  | s + 1=>disc r xs ys s ++ newp r xs ys s
inductive Tr
 | tip (r : Nat)
 | join (b n : Nat) (l r : Tr)
 deriving Repr,DecidableEq
namespace Tr
def cap : Tr→ Nat
 | tip r=>r
 | join _ n _ _=>n
def hardAt : Tr→ Nat
 | tip r=>r
 | join _ n l r=>2 * n + hardAt l + hardAt r
def hard : Tr→ Nat
 | tip _=>0
 | join _ _ l r=>hardAt l + hardAt r
end Tr
def shape (t nd : Nat) : Nat→ Nat→ Nat→ Tr
 | 0,_,_ => .tip (mNonce t)
 | m + 1,d,i =>
  if m=0∧nd ≤ 2 * i then .tip (mNonce t)
  else .join (if m=0∨m=1∧nd ≤ 4 * i then 0 else mBit t (d + 1)) (if d=0 then mTop t else mCap t d)
   (shape t nd m (d + 1) (2 * i)) (shape t nd m (d + 1) (2 * i + 1))
inductive VT
 | low (v : Node) (nonce : Nat)
 | up (v : Node) (l r : VT)
 deriving DecidableEq
instance : Inhabited VT:=⟨.low 0 0⟩
namespace VT
def val : VT→ Node
 | low v _=>v
 | up v _ _=>v
def path : VT→ List Bool→ List Node × Nat
 | low _ n,_=>([],n)
 | up _ _ _,[]=>([],0)
 | up _ l r,b :: bs=>let p:=(if b then r else l).path bs; (p.1 ++ [(if b then l else r).val],p.2)
end VT
structure Ctx where
 ask : Nat→ Nat→ Nat→ Node→ Node→ CoreJob Node
 lv : Nat→ Nat→ Node × Node
def agree (b : Nat) (x y : Node) : Bool:=x.toNat % 2 ^ b == y.toNat % 2 ^ b
inductive St
 | tip (seen : List Node)
 | join (seen : List ((Node × Node) × Node)) (l r : St) (xs ys : List VT) (q : List (VT × VT))
def St.init : Tr→ St
 | .tip _ => .tip []
 | .join _ _ l r => .join [] (init l) (init r) [] [] []
structure Half where
 l : St
 r : St
 xs : List VT
 ys : List VT
 q : List (VT × VT)
def fillM (b : Nat) (nl nr : St→ CoreJob (Option VT × St)) : Nat→ Half→ CoreJob (Bool × Half)
 | 0,h=>pure (!h.q.isEmpty,h)
 | fuel + 1,h =>
  if !h.q.isEmpty then pure (true,h)
  else if h.xs.length=h.ys.length then do
   let (x,l') ← nl h.l
   match x with
   | none => pure (false, { h with l := l' })
   | some x=>fillM b nl nr fuel { h with l:=l',xs:=h.xs ++ [x],q:=(h.ys.filter fun y=>agree b x.val y.val).map fun y=>(x,y) }
  else do
   let (y,r') ← nr h.r
   match y with
   | none => pure (false, { h with r := r' })
   | some y=>fillM b nl nr fuel { h with r:=r',ys:=h.ys ++ [y],q:=(h.xs.filter fun x=>agree b x.val y.val).map fun x=>(x,y) }
def nextM (c : Ctx) : Tr→ Nat→ Nat→ St→ CoreJob (Option VT × St)
 | .tip r,k,i,.tip seen =>
  if seen.length < r then do
   let v ← (c.ask k i seen.length (c.lv k i).1 (c.lv k i).2)
   pure (if seen.contains v then none else some (.low v seen.length),.tip (seen ++ [v]))
  else pure (none,.tip seen)
 | .join b n tl tr,k,i,.join seen l r xs ys q =>
  if seen.length < n then do
   let (ok,h) ← fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1)) (tl.cap + tr.cap) ⟨l,r,xs,ys,q⟩
   match ok,h.q with
   | true, p :: q' => do
     let v ← (c.ask k i 0 p.1.val p.2.val)
     pure (if (seen.map Prod.snd).contains v then none else some (.up v p.1 p.2),.join (seen ++ [((p.1.val,p.2.val),v)]) h.l h.r h.xs h.ys q')
   | _,_=>pure (none,.join seen h.l h.r h.xs h.ys h.q)
  else pure (none,.join seen l r xs ys q)
 | _,_,_,s=>pure (none,s)
def forL {α β : Type} (f : α → CoreJob β) : List α → CoreJob (List β)
  | []=>pure []
  | a :: as=>do
      let b ← f a
      let bs ← forL f as
      pure (b :: bs)
def pairs (b : Nat) (L R : List VT) : List (VT × VT):=L.flatMap fun x=>(R.filter fun y=>agree b x.val y.val).map fun y=>(x,y)
def lone (ex : List Node) (l : List VT) : List VT:=l.filter fun x=>ex.count x.val == 1
def dl (b n : Nat) (X Y : List Node) : List (Node × Node):=(disc (agree b) X Y (X.length + Y.length)).take n
def addM (c : Ctx) (k i : Nat) : List (Node × Node)→ List ((Node × Node) × Node)→ CoreJob (List ((Node × Node) × Node))
 | [],m=>pure m
 | p :: ps,m =>
  if (m.lookup p).isSome then addM c k i ps m
  else do
   let v ← (c.ask k i 0 p.1 p.2)
   addM c k i ps (m ++ [(p,v)])
def batchM (c : Ctx) : Tr→ Nat→ Nat→ St→ CoreJob (List Node × List VT)
 | .tip r,k,i,.tip seen=>do
     let new ← forL (fun n => do
       let v ← (c.ask k i n (c.lv k i).1 (c.lv k i).2)
       pure (v)) ((List.range r).drop seen.length)
     let vs:=seen ++ new
     pure (vs,lone vs ((List.range r).map fun n => .low (vs.getD n 0) n))
 | .join b n tl tr,k,i,.join seen l r _ _ _=>do
     let L ← batchM c tl (k - 1) (2 * i) l
     let R ← batchM c tr (k - 1) (2 * i + 1) r
     let F:=dl b n L.1 R.1
     let C:=(pairs b L.2 R.2).take n
     let m ← addM c k i (F ++ C.map fun p=>(p.1.val,p.2.val)) seen
     let g:=fun p : Node × Node=>(m.lookup p).getD 0
     pure (F.map g,lone (m.map Prod.snd) (C.map fun p => .up (g (p.1.val,p.2.val)) p.1 p.2))
 | _,_,_,_=>pure ([],[])
def searchM (c : Ctx) : Tr→ Nat→ CoreJob (Option (VT × VT))
 | .tip _,_=>pure none
 | .join b _ tl tr,k=>do
   let (_,h) ← fillM b (nextM c tl (k - 1) 0) (nextM c tr (k - 1) 1) (tl.cap + tr.cap) ⟨St.init tl,St.init tr,[],[],[]⟩
   match h.q with
   | p :: _=>pure (some p)
   | []=>do
     let L ← batchM c tl (k - 1) 0 h.l
     let R ← batchM c tr (k - 1) 1 h.r
     pure (pairs b L.2 R.2).head?
def St.clean : St→ Bool
 | .tip seen=>decide seen.Nodup
 | .join seen l r _ _ _=>decide (seen.map Prod.snd).Nodup && clean l && clean r
def newPair (h : Half) (p : VT × VT) : Bool := !(decide (p.1.val ∈ h.xs.map VT.val) && decide (p.2.val ∈ h.ys.map VT.val))
end A156.Frozen
end
section
namespace A156.Frozen
open A156.Flow A156.Sampling A156.Window
abbrev Pick:=VT × VT
def nodes (p : Pick) : Pair:=(p.1.val,p.2.val)
def route (n i : Nat):=(List.range n).reverse.map i.testBit
def openPair (p : Pick) : List Bool→ List Node × Nat
 | []=>([],0)
 | b::bs =>
  let rest:=(if b then p.2 else p.1).path bs
  (rest.1 ++ [(if b then p.1 else p.2).val],rest.2)
def atLeaf (l k i : Nat) :=
 if k=0 then i else deep l + (i - deep l/2)
def shorten (l lf : Nat):=if deep l ≤ lf then 1 else 0
def leafIndex (l lf : Nat):=if deep l ≤ lf then deep l/2+(lf-deep l) else lf
def pathBits (l lf : Nat):=route (ht l - shorten l lf - 1) (leafIndex l lf / 2)
def neighbor (l lf : Nat) (rows : List Node) :=
 rows.getD (atLeaf l (shorten l lf) (leafIndex l lf ^^^ 1)) 0
def auth (l lf : Nat) (rows : List Node) (p : Pick) : List Node × Nat :=
 let x:=openPair p (pathBits l lf)
 (neighbor l lf rows :: x.1,x.2)
def htShape (l : Nat):=shape l (deep l/2) (ht l-1) 0 0
def ownerShape (u : Nat):=shape 4 (2^u) u 0 0
def ownerLog (p : Position):=4 + shorten 1 p.f1.val + shorten 3 p.f3.val
theorem ownerCount (p : Position) : 2^ownerLog p=owners p:=by
 simp only [ownerLog,owners,arity,shorten,deep]
 split <;> split <;> split <;> split <;> first | decide | omega
def treeCtx (l t : Nat) (rows : List Node) : Ctx where
 ask k i n x y:=hash 120 3 l t i (k-1) n [x,y]
 lv k i:=(rows.getD (atLeaf l (k-1) (2*i)) 0,rows.getD (atLeaf l (k-1) (2*i+1)) 0)
def ownerCtx (pos : Nat) (tops : List Pair) : Ctx where
 ask k i n x y:=if k=0 then hash 120 9 0 (bg pos 0 i) i 0 n [x,y]
  else hash 120 10 (k-1) (bg pos 0 0) i 0 0 [x,y]
 lv _ i:=tops.getD i (0,0)
def topMatch (rows : List Node) : CoreJob (Option Pick) :=
 searchM (treeCtx 3 0 rows) (htShape 3) (ht 3)
def projectTop (rows : List Node) (p : Pick) : Top where
 roots:=nodes p
 first lf:=neighbor 3 lf.val rows
 last lf:=(auth 3 lf.val rows p).1.getLastD 0
def choose (rows : List Node) : CoreJob (Option Top):=do
 let selected ← topMatch rows
 pure (selected.map (projectTop rows))
inductive Cursor
 | lazy (c : Ctx) (b n : Nat) (l r : Tr) (k : Nat) (h : Half)
 | batch (remaining : List Pick)
def startCursor (ctx : Ctx) (k : Nat) : Tr→ Cursor
 | .tip _ => .batch []
 | .join b n l r => .lazy ctx b n l r k ⟨St.init l,St.init r,[],[],[]⟩
def fromList : List Pick→ Option (Cursor × Pick)
 | []=>none
 | p::ps=>some (.batch ps,p)
def advance : Cursor→ CoreJob (Option (Cursor × Pick))
 | .batch ps=>pure (fromList ps)
 | .lazy c b n l r k h=>do
  let (_,a) ← fillM b (nextM c l (k-1) 0) (nextM c r (k-1) 1) (l.cap+r.cap) h
  match a.q with
  | p::ps=>pure (some (.lazy c b n l r k {a with q:=ps},p))
  | [] =>
   if a.l.clean && a.r.clean then do
    let ls ← batchM c l (k-1) 0 a.l
    let rs ← batchM c r (k-1) 1 a.r
    let fresh:=(pairs b ls.2 rs.2).filter (newPair a)
    pure (fromList (fresh.take (n - (pairs b a.xs a.ys).length)))
   else pure none
end A156.Frozen
end
section
namespace A156.Bills
open A156.Trace A156.Paid A156.Window A156.Sampling A156.Flow
open A156.Codec (CodecValue)
inductive Emits : Log→ List Nat→ Prop where
 | nil : Emits [] []
 | cons {xs : Log} {ks : List Nat} (k l t i j s : Nat) (ns : List Node) (z : Answer)
     (tail : Emits xs ks) : Emits ((circuit k l t i j s ns,z)::xs) (k::ks)
theorem emits_counts {log : Log} {ks : List Nat} (e : Emits log ks) :
    log.length=ks.length∧blocks log=ks.length + ks.count 2:=by
  induction e with
  | nil=>exact ⟨rfl,rfl⟩
  | cons k l t i j s ns z tail ih =>
    simp only [blocks,List.length_cons,List.map_cons,List.sum_cons,List.count_cons,
      circuit_length,beq_iff_eq] at *
    split <;> omega
def follows (m : Mode) (log : Log) (ks : List Nat) : Prop :=
 match m with
 | .exact=>Emits log ks
 | .upper => ∃ ts,Emits log ts∧ts.Sublist ks
def steps (kind cap : Nat) : List Nat→ List Nat
 | []=>[]
 | d::ds=>List.replicate (cap+d) kind ++ ((kind+1) :: steps kind cap ds)
def pathKinds (p : Position) (l : Layer) (ds : List Nat) :=
 let a:=lengthAt l - 7
 List.replicate (ds.take a).sum 0 ++ List.replicate (ds.drop a).sum 1 ++ [leafKind l] ++
  List.replicate (height p l-1) 3
theorem recovery_kinds (p : Position) (l : Layer) (z : Answer) :
  let ks:=pathKinds p l (unrank l (rank l z))
  ks.length=recoverCalls p l∧ks.length + ks.count 2=recoverBlocks p l:=by
 let ds:=unrank l (rank l z)
 let a:=lengthAt l - 7
 have e : (ds.take a).sum + (ds.drop a).sum=sumAt l:=by
  rw [← List.sum_append,List.take_append_drop]
  exact (Poly.judge_ok l z).sum
 have n : (pathKinds p l ds).length=recoverCalls p l:=by
  unfold pathKinds recoverCalls
  simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  rw [e]
 have q : (pathKinds p l ds).count 2=(if l=3 then 1 else 0):=by
  by_cases hl : l=3 <;> simp [pathKinds,leafKind,List.count_replicate,hl]
 refine ⟨n,?_⟩
 change (pathKinds p l ds).length + (pathKinds p l ds).count 2=_
 rw [n,q,recoverCalls,recoverBlocks]
 have he : leafBlocks l=1+(if l=3 then 1 else 0):=(by decide : ∀ i:Layer,leafBlocks i=1+(if i=3 then 1 else 0)) l
 omega
end A156.Bills
end
section
namespace A156.Fts
open A156.Flow A156.Sampling A156.Paid A156.Window A156.Detach A156.Geometry
def uLog (p : Position) : Nat:=4 + (f1 p).val + (f3 p).val
theorem uLog_bounds (p : Position) : 4 ≤ uLog p∧uLog p ≤ 6:=by
 unfold uLog
 have h1 : (f1 p).val < 2:=(f1 p).isLt
 have h3 : (f3 p).val < 2:=(f3 p).isLt
 omega
theorem two_pow_uLog (p : Position) : 2 ^ uLog p=owners p:=by
 unfold uLog f1 f3 owners arity
 split <;> split <;> decide
theorem positionWord_lt (p : Position) : positionWord p < 2 ^ 37:=by
 unfold positionWord
 have h0 : p.f0.val < 512:=p.f0.isLt
 have h1 : p.f1.val < 992:=p.f1.isLt
 have h2 : p.f2.val < 512:=p.f2.isLt
 have h3 : p.f3.val < 412:=p.f3.isLt
 omega
theorem positionWord_lt_40 (p : Position) : positionWord p < 2 ^ 40 :=
 Nat.lt_trans (positionWord_lt p) (by decide)
def bg (pos layer owner : Nat) : Nat :=
 pos % 2 ^ 40 + layer % 256 * 2 ^ 40 + owner % 2 ^ 16 * 2 ^ 48
theorem bg_lt (pos layer owner : Nat) : bg pos layer owner < 2 ^ 64:=by
 unfold bg
 omega
def subPrefix (d : Draw) : Nat→ Nat
 | 0=>0
 | k + 1=>2 * subPrefix d k + bit d k
def subAct (d : Draw) (k : Nat) : Nat:=2 * subPrefix d k + bit d k
def subSib (d : Draw) (k : Nat) : Nat:=2 * subPrefix d k + (1 - bit d k)
theorem bit_lt_two (d : Draw) (i : Nat) : bit d i < 2:=by
 unfold bit
 exact Nat.mod_lt _ (by decide)
theorem subPrefix_succ (d : Draw) (k : Nat) : subPrefix d (k + 1)=subAct d k:=rfl
theorem subPrefix_lt (d : Draw) (k : Nat) : subPrefix d k < 2 ^ k:=by
 induction k with
 | zero=>simp [subPrefix]
 | succ k ih =>
  have hb:=bit_lt_two d k
  rw [subPrefix,Nat.pow_succ]
  omega
theorem subAct_lt (d : Draw) (k : Nat) : subAct d k < 2 ^ (k + 1):=subPrefix_lt d (k + 1)
theorem subSib_lt (d : Draw) (k : Nat) : subSib d k < 2 ^ (k + 1):=by
 have hp:=subPrefix_lt d k
 have hb:=bit_lt_two d k
 unfold subSib
 rw [Nat.pow_succ]
 omega
theorem subPrefix_6_eq_leaf (d : Draw) : subPrefix d 6=leaf d:=by
 simp only [subPrefix,leaf]
 omega
def ringChild (i site b : Nat) : Nat :=
 A156.Geometry.physical i site ⟨b % 2,Nat.mod_lt _ (by decide)⟩
theorem ringChild_lt (i site b : Nat) : ringChild i site b < 2053:=by
 unfold ringChild A156.Geometry.physical
 exact Nat.mod_lt _ (by decide)
theorem ringChild_eq_mod (i site b : Nat) :
  ringChild i site b=(site + (b % 2) * (1027 ^ i % 2053)) % 2053:=by
 unfold ringChild A156.Geometry.physical
 change (site + b % 2 * 1027 ^ i) % 2053=(site + b % 2 * (1027 ^ i % 2053)) % 2053
 simp [Nat.add_mod,Nat.mul_mod]
theorem ringChild_bit_eq_mod (i site b : Nat) (hb : b < 2) :
  ringChild i site b=(site + b * (1027 ^ i % 2053)) % 2053:=by
 rw [ringChild_eq_mod,Nat.mod_eq_of_lt hb]
def ringSite (d : Draw) : Nat→ Nat
 | 0=>A156.Geometry.entry d.owner.val (leaf d)
 | i + 1=>ringChild i (ringSite d i) (bit d (6 + i))
def ringSibSite (d : Draw) (i : Nat) : Nat :=
 ringChild i (ringSite d i) (1 - bit d (6 + i))
theorem ringSite_lt (d : Draw) (i : Nat) : ringSite d i < 2053:=by
 cases i with
 | zero =>
  unfold ringSite A156.Geometry.entry
  exact Nat.mod_lt _ (by decide)
 | succ i=>exact ringChild_lt i (ringSite d i) (bit d (6 + i))
theorem ringSibSite_lt (d : Draw) (i : Nat) : ringSibSite d i < 2053 :=
 ringChild_lt i (ringSite d i) (1 - bit d (6 + i))
def orient (b : Nat) (act sib : Node) : Pair :=
 if b % 2=0 then (act,sib) else (sib,act)
theorem orient_zero (act sib : Node) : orient 0 act sib=(act,sib):=rfl
theorem orient_one (act sib : Node) : orient 1 act sib=(sib,act):=rfl
def termChainQ (pos site comp step : Nat) (x : Node) : Query :=
 circuit 8 0 (bg pos 0 0) site comp step [x]
def termMergeQ (pos site : Nat) (x y : Node) : Query :=
 circuit 11 0 (bg pos 0 0) site 0 0 [x,y]
def ringChainQ (pos rl site step : Nat) (x : Node) : Query :=
 circuit 6 0 (bg pos rl 0) site 0 step [x]
def ringNodeQ (pos rl parent : Nat) (lt rt : Node) : Query :=
 circuit 7 0 (bg pos rl 0) parent 0 0 [lt,rt]
def subChainQ (pos owner depth idx step : Nat) (x : Node) : Query :=
 circuit 4 depth (bg pos 0 owner) idx 0 step [x]
def subNodeQ (pos owner depth parent : Nat) (lt rt : Node) : Query :=
 circuit 5 depth (bg pos 0 owner) parent 0 0 [lt,rt]
def topOwnerQ (pos owner nonce : Nat) (lt rt : Node) : Query :=
 circuit 9 0 (bg pos 0 owner) owner 0 nonce [lt,rt]
def topMerkleQ (pos height idx : Nat) (lt rt : Node) : Query :=
 circuit 10 height (bg pos 0 0) idx 0 0 [lt,rt]
def queryKind (q : Query) : Nat:=value q / 2 ^ 8 % 16
def queryPos (q : Query) : Nat:=value q / 2 ^ 64 % 2 ^ 40
def InFtsScope (p : Position) (q : Query) : Prop :=
 q.1=0∧tag q=0∧4 ≤ queryKind q∧queryKind q ≤ 11∧queryPos q=positionWord p
private theorem hdr_lt (t k l i j s m : Nat) : hdr t k l i j s m < 2 ^ 64:=by
 unfold hdr
 omega
private theorem payload_le2 (ns : List Node) (hlen : ns.length ≤ 2) :
   payload ns < 2 ^ 256:=by
 rcases ns with _ | ⟨a,_ | ⟨b,_ | _⟩⟩
 · simp [payload]
 · simp only [payload,Nat.mul_zero,Nat.add_zero]
   exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
 · simp only [payload,Nat.mul_zero,Nat.add_zero]
   have ha : a.toNat % 2 ^ 128 < 2 ^ 128:=Nat.mod_lt _ (by decide)
   have hb : b.toNat % 2 ^ 128 < 2 ^ 128:=Nat.mod_lt _ (by decide)
   omega
 · simp at hlen
theorem circuit_one_value {k l t i j s : Nat} {ns : List Node}
    (hk : k ≠ 2) (hlen : ns.length ≤ 2) :
    value (circuit k l t i j s ns) =
      hdr 0 k l i j s (hi ns) + t % 2 ^ 64 * 2 ^ 64 + payload ns * 2 ^ 128:=by
  unfold circuit
  rw [if_neg hk]
  change (BitVec.ofNat 512 _).toNat=_
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  have hh:=hdr_lt 0 k l i j s (hi ns)
  have ht : t % 2 ^ 64 < 2 ^ 64:=Nat.mod_lt _ (by decide)
  have hp:=payload_le2 ns hlen
  omega
theorem circuit_one_len {k l t i j s : Nat} {ns : List Node} (hk : k ≠ 2) :
    (circuit k l t i j s ns).1=0:=by
  rw [circuit_length,if_neg hk]
theorem circuit_queryKind {k l t i j s : Nat} {ns : List Node}
    (hk : k ≠ 2) (hlen : ns.length ≤ 2) :
    queryKind (circuit k l t i j s ns)=k % 16:=by
  unfold queryKind
  rw [circuit_one_value hk hlen]
  unfold hdr
  omega
theorem circuit_queryPos {k l pos rl own i j s : Nat} {ns : List Node}
    (hk : k ≠ 2) (hlen : ns.length ≤ 2) :
    queryPos (circuit k l (bg pos rl own) i j s ns)=pos % 2 ^ 40:=by
  unfold queryPos
  rw [circuit_one_value hk hlen,Nat.mod_eq_of_lt (bg_lt pos rl own)]
  have hh:=hdr_lt 0 k l i j s (hi ns)
  unfold bg
  omega
theorem circuit_inFtsScope {k l rl own i j s : Nat} {ns : List Node} {p : Position}
    (hk4 : 4 ≤ k) (hk11 : k ≤ 11) (hlen : ns.length ≤ 2) :
    InFtsScope p (circuit k l (bg (positionWord p) rl own) i j s ns):=by
  have hk2 : k ≠ 2:=by omega
  refine ⟨circuit_one_len hk2,circuit_tag ..,?_,?_,?_⟩
  · rw [circuit_queryKind hk2 hlen,Nat.mod_eq_of_lt (by omega)]; exact hk4
  · rw [circuit_queryKind hk2 hlen,Nat.mod_eq_of_lt (by omega)]; exact hk11
  · rw [circuit_queryPos hk2 hlen,Nat.mod_eq_of_lt (positionWord_lt_40 p)]
theorem termChainQ_scope (p : Position) (site comp step : Nat) (x : Node) :
  InFtsScope p (termChainQ (positionWord p) site comp step x) :=
 circuit_inFtsScope (by decide) (by decide) (by simp)
theorem termMergeQ_scope (p : Position) (site : Nat) (x y : Node) :
  InFtsScope p (termMergeQ (positionWord p) site x y) :=
 circuit_inFtsScope (by decide) (by decide) (by simp)
theorem ringChainQ_scope (p : Position) (rl site step : Nat) (x : Node) :
  InFtsScope p (ringChainQ (positionWord p) rl site step x) :=
 circuit_inFtsScope (by decide) (by decide) (by simp)
theorem ringNodeQ_scope (p : Position) (rl parent : Nat) (lt rt : Node) :
  InFtsScope p (ringNodeQ (positionWord p) rl parent lt rt) :=
 circuit_inFtsScope (by decide) (by decide) (by simp)
theorem subChainQ_scope (p : Position) (owner depth idx step : Nat) (x : Node) :
  InFtsScope p (subChainQ (positionWord p) owner depth idx step x) :=
 circuit_inFtsScope (by decide) (by decide) (by simp)
theorem subNodeQ_scope (p : Position) (owner depth parent : Nat) (lt rt : Node) :
  InFtsScope p (subNodeQ (positionWord p) owner depth parent lt rt) :=
 circuit_inFtsScope (by decide) (by decide) (by simp)
theorem topOwnerQ_scope (p : Position) (owner nonce : Nat) (lt rt : Node) :
  InFtsScope p (topOwnerQ (positionWord p) owner nonce lt rt) :=
 circuit_inFtsScope (by decide) (by decide) (by simp)
theorem topMerkleQ_scope (p : Position) (height idx : Nat) (lt rt : Node) :
  InFtsScope p (topMerkleQ (positionWord p) height idx lt rt) :=
 circuit_inFtsScope (by decide) (by decide) (by simp)
theorem ftsScope_core {p : Position} {q : Query} (h : InFtsScope p q) : Core q:=by
  rw [Core,h.2.1]; decide
theorem ftsScope_noPrf {p : Position} {q : Query} (h : InFtsScope p q) : NoPrf q :=
  core_noPrf (ftsScope_core h)
end A156.Fts
end
section
namespace A156.Fts
open A156.Flow A156.Sampling A156.Paid A156.Window A156.Trace
open A156.Codec (CodecValue Split)
def chainNode (v : CodecValue) (i : Fin 132) : Node :=
 BitVec.ofNat 129 (v.chain i).value
theorem split_value_lt {bits radix : Nat} (x : Split bits radix) :
    x.value < radix * 2 ^ bits:=by
  unfold Split.value
  have hlo : x.lo.val < 2 ^ bits:=x.lo.isLt
  have hhi : x.hi.val < radix:=x.hi.isLt
  have hmul : 2 ^ bits * (x.hi.val + 1) ≤ 2 ^ bits * radix :=
    Nat.mul_le_mul_left (2 ^ bits) hhi
  rw [Nat.mul_succ] at hmul
  rw [Nat.mul_comm radix (2 ^ bits)]
  omega
theorem chainNode_toNat (v : CodecValue) (i : Fin 132) :
  (chainNode v i).toNat=(v.chain i).value∧(chainNode v i).toNat < 152 * 2 ^ 121:=by
 have hlt : (v.chain i).value < 152 * 2 ^ 121:=split_value_lt (v.chain i)
 have h2 : (v.chain i).value < 2 ^ 129 :=
  Nat.lt_trans hlt (by decide +kernel : 152 * 2 ^ 121 < 2 ^ 129)
 have heq : (chainNode v i).toNat=(v.chain i).value:=by
  unfold chainNode
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt h2]
 exact ⟨heq,heq ▸ hlt⟩
def chainAt (v : CodecValue) (i : Nat) : Node :=
 if h : i < 132 then chainNode v ⟨i,h⟩ else 0
def matchedHigh (v : CodecValue) (j : Nat) : Nat :=
 if h : j < 36 then (v.matched ⟨j,h⟩).val else 0
theorem matchedHigh_lt (v : CodecValue) (j : Nat) : matchedHigh v j < 152:=by
 unfold matchedHigh
 split
 · exact (v.matched ⟨j,_⟩).isLt
 · decide
def sibAt (p : Position) (v : CodecValue) (j : Nat) (cur : Node) : Node :=
 Route156.reconstruct (f1 p) (f3 p) (matchedHigh v) (fun _=>cur.toNat) v.stream j
theorem sibAt_lt (p : Position) (v : CodecValue) {j : Nat} (hj : j < 36) (cur : Node) :
    (sibAt p v j cur).toNat < 152 * 2 ^ 120 :=
  (Route156.physical_value (f1 p) (f3 p) (matchedHigh v) (fun _=>cur.toNat) v.stream
    hj (matchedHigh_lt v j)).2
def step121 (q : Query) : Job Node :=
 .ask q fun a => .done (project 121 a)
def step120 (q : Query) : Job Node :=
 .ask q fun a => .done (project 120 a)
def ftsTerminal (d : Draw) (v : CodecValue) : Job Node :=
 let pos:=positionWord d.pos
 let s38:=ringSite d 38
 let u:=termDigit1 d
 let w:=termDigit2 d
 link (chain (fun st x=>termChainQ pos s38 1 st x) u (5 - u) (chainNode v ⟨44,by decide⟩)) fun end1 =>
 link (chain (fun st x => termChainQ pos s38 2 st x) w (5 - w) (chainNode v ⟨45, by decide⟩)) fun end2 =>
   step121 (termMergeQ pos s38 end1 end2)
def ftsRingStep (d : Draw) (v : CodecValue) (i : Nat) (cur : Node) : Job Node :=
 let pos:=positionWord d.pos
 let parent:=ringSite d i
 let b:=bit d (6 + i)
 let act:=ringSite d (i + 1)
 let sib:=ringSibSite d i
 let dig:=ringDigit d i
 link (chain (fun st x=>ringChainQ pos i act st x) 8 0 cur) fun actEnd =>
 link (chain (fun st x=>ringChainQ pos i sib st x) dig (8 - dig) (chainAt v (6 + i))) fun sibEnd =>
  let pr:=orient b actEnd sibEnd
  step121 (ringNodeQ pos i parent pr.1 pr.2)
def ftsRing (d : Draw) (v : CodecValue) : Nat→ Node→ Job Node
 | 0,cur => .done cur
 | i + 1,cur=>link (ftsRingStep d v i cur) (ftsRing d v i)
/-- At the ring boundary we retain the full eleven-step walk.  At the
other five levels the ten-digit upper bound suffices. -/
def ownerLast (i : Nat) : Nat := if i=5 then 10 else 9
def ownerDepth (i : Nat) : Nat := ownerLast i + 1
theorem ownerDepth_bounds (i : Nat) : 10 ≤ ownerDepth i ∧ ownerDepth i ≤ 11 := by
  unfold ownerDepth ownerLast
  split <;> decide

def ftsSubLayer (d : Draw) (v : CodecValue) (i : Nat) (cur : Node) : Job Pair :=
 let pos:=positionWord d.pos
 let own:=d.owner.val
 let b:=bit d i
 let act:=subAct d i
 let sib:=subSib d i
 let dig:=rootDigit d i
 link (chain (fun st x=>subChainQ pos own i act st x) (ownerDepth i) 0 cur) fun actEnd =>
 link (chain (fun st x=>subChainQ pos own i sib st x) dig (ownerDepth i - dig) (chainAt v i)) fun sibEnd =>
  .done (orient b actEnd sibEnd)
def ftsSub (d : Draw) (v : CodecValue) : Nat→ Node→ Job Pair
 | 0,cur => .done (cur,0)
 | i + 1,cur =>
  link (ftsSubLayer d v i cur) fun pr =>
   if i=0 then .done pr
   else
    link (step121 (subNodeQ (positionWord d.pos) d.owner.val i (subPrefix d i) pr.1 pr.2))
     (ftsSub d v i)
def ftsClimb (d : Draw) (v : CodecValue) : Nat→ Nat→ Nat→ Node→ Job Node
 | 0,_,_,cur => .done cur
 | n + 1,k,idx,cur =>
  let sib:=sibAt d.pos v k cur
  let pr:=orient (idx % 2) cur sib
  link (step120 (topMerkleQ (positionWord d.pos) k (idx / 2) pr.1 pr.2)) fun nxt =>
   ftsClimb d v n (k + 1) (idx / 2) nxt
def fts (d : Draw) (v : CodecValue) : Job Pair :=
 let pos:=positionWord d.pos
 let own:=d.owner.val
 let k:=uLog d.pos - 1
 link (ftsTerminal d v) fun v38 =>
 link (ftsRing d v 38 v38) fun v0 =>
 link (ftsSub d v 6 v0) fun subTop =>
 link (step120 (topOwnerQ pos own v.nonces.n4.val subTop.1 subTop.2)) fun ownerRoot =>
 link (ftsClimb d v k 0 own ownerRoot) fun topNode =>
  .done (orient (own / 2 ^ k) topNode (sibAt d.pos v k topNode))
def verifier
  (recover : Position→ CodecValue→ Layer→ List Nat→ Node→ Nat→ Job Pair) :
  A156.Flow.Verifier where
 fts:=fts
 recover:=recover
end A156.Fts
end

