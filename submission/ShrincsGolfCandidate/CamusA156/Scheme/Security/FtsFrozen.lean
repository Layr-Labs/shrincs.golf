-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Security.UsableFlow
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
section
namespace A156.Fts
open A156.Flow A156.Sampling A156.Paid A156.Window A156.Trace A156.Detach
open A156.Codec (CodecValue)
theorem step121_exact {q : Query} (hq : q.1=0) : Exact (step121 q) 1 1:=by
  intro h
  simp [step121,play,blocks,hq]
theorem step120_exact {q : Query} (hq : q.1=0) : Exact (step120 q) 1 1:=by
  intro h
  simp [step120,play,blocks,hq]
theorem ftsTerminal_exact (d : Draw) (v : CodecValue) :
  Exact (ftsTerminal d v) (termDigit1 d + termDigit2 d + 1) (termDigit1 d + termDigit2 d + 1):=by
 unfold ftsTerminal
 have h1:=chain_size (fun st x=>termChainQ (positionWord d.pos) (ringSite d 38) 1 st x)
  (fun _ _=>circuit_one_len (by decide)) (termDigit1 d) (5 - termDigit1 d)
  (chainNode v ⟨44,by decide⟩)
 have h2 : ∀ end1,Exact
   (link (chain (fun st x=>termChainQ (positionWord d.pos) (ringSite d 38) 2 st x)
     (termDigit2 d) (5 - termDigit2 d) (chainNode v ⟨45,by decide⟩))
    fun end2=>step121 (termMergeQ (positionWord d.pos) (ringSite d 38) end1 end2))
   (termDigit2 d + 1) (termDigit2 d + 1):=by
  intro end1
  exact exact_link
   (chain_size _ (fun _ _=>circuit_one_len (by decide)) _ _ _)
   (fun _=>step121_exact (circuit_one_len (by decide)))
 have hcomb:=exact_link h1 h2
 simpa only [Nat.add_assoc] using hcomb
theorem ftsRingStep_exact (d : Draw) (v : CodecValue) (i : Nat) (cur : Node) :
  Exact (ftsRingStep d v i cur) (8 + ringDigit d i + 1) (8 + ringDigit d i + 1):=by
 unfold ftsRingStep
 have h1:=chain_size (fun st x=>ringChainQ (positionWord d.pos) i (ringSite d (i + 1)) st x)
  (fun _ _=>circuit_one_len (by decide)) 8 0 cur
 have h2 : ∀ actEnd,Exact
   (link (chain (fun st x=>ringChainQ (positionWord d.pos) i (ringSibSite d i) st x)
     (ringDigit d i) (8 - ringDigit d i) (chainAt v (6 + i)))
    fun sibEnd =>
     let pr:=orient (bit d (6 + i)) actEnd sibEnd
     step121 (ringNodeQ (positionWord d.pos) i (ringSite d i) pr.1 pr.2))
   (ringDigit d i + 1) (ringDigit d i + 1):=by
  intro actEnd
  exact exact_link
   (chain_size _ (fun _ _=>circuit_one_len (by decide)) _ _ _)
   (fun _=>step121_exact (circuit_one_len (by decide)))
 have hcomb:=exact_link h1 h2
 simpa only [Nat.add_assoc] using hcomb
theorem ftsRing_exact (d : Draw) (v : CodecValue) (n : Nat) (cur : Node) :
  Exact (ftsRing d v n cur)
   (n * 9 + ((List.range n).map (ringDigit d)).sum)
   (n * 9 + ((List.range n).map (ringDigit d)).sum):=by
 induction n generalizing cur with
 | zero =>
  simpa [ftsRing] using exact_done cur
 | succ n ih =>
  unfold ftsRing
  have hcomb:=exact_link (ftsRingStep_exact d v n cur) (fun next=>ih next)
  have heq : (8 + ringDigit d n + 1) + (n * 9 + ((List.range n).map (ringDigit d)).sum) =
    (n + 1) * 9 + ((List.range (n + 1)).map (ringDigit d)).sum:=by
   rw [List.range_succ,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton]
   omega
  simpa only [heq] using hcomb
theorem ftsSubLayer_exact (d : Draw) (v : CodecValue) (i : Nat) (cur : Node) :
  Exact (ftsSubLayer d v i cur) (ownerDepth i + rootDigit d i) (ownerDepth i + rootDigit d i):=by
 unfold ftsSubLayer
 have h1:=chain_size
  (fun st x=>subChainQ (positionWord d.pos) d.owner.val i (subAct d i) st x)
  (fun _ _=>circuit_one_len (by decide)) (ownerDepth i) 0 cur
 have h2 : ∀ actEnd,Exact
   (link (chain (fun st x=>subChainQ (positionWord d.pos) d.owner.val i (subSib d i) st x)
     (rootDigit d i) (ownerDepth i - rootDigit d i) (chainAt v i))
    fun sibEnd => .done (orient (bit d i) actEnd sibEnd))
   (rootDigit d i) (rootDigit d i):=by
  intro actEnd
  have hlink:=exact_link
   (chain_size (fun st x=>subChainQ (positionWord d.pos) d.owner.val i (subSib d i) st x)
    (fun _ _=>circuit_one_len (by decide))
    (rootDigit d i) (ownerDepth i - rootDigit d i) (chainAt v i))
   (fun sibEnd=>exact_done (orient (bit d i) actEnd sibEnd))
  simpa only [Nat.add_zero] using hlink
 exact exact_link h1 h2
theorem ftsSub_exact (d : Draw) (v : CodecValue) (n : Nat) (hn : 0 < n) (cur : Node) :
   Exact (ftsSub d v n cur)
     (((List.range n).map ownerDepth).sum + (n - 1) + ((List.range n).map (rootDigit d)).sum)
     (((List.range n).map ownerDepth).sum + (n - 1) + ((List.range n).map (rootDigit d)).sum):=by
 induction n generalizing cur with
 | zero=>omega
 | succ n ih =>
   unfold ftsSub
   cases n with
   | zero =>
     simp only [ite_true]
     have hcomb:=exact_link (ftsSubLayer_exact d v 0 cur) (fun pr=>exact_done pr)
     have heq : ownerDepth 0 + rootDigit d 0 + 0 =
         ((List.range 1).map ownerDepth).sum + (1 - 1) + ((List.range 1).map (rootDigit d)).sum:=by
       simp [List.range_succ]
     simpa only [heq] using hcomb
   | succ n' =>
     have hne : n' + 1 ≠ 0 := by omega
     simp only [if_neg hne]
     have htail : ∀ pr : Pair,Exact
         (link (step121 (subNodeQ (positionWord d.pos) d.owner.val (n' + 1)
             (subPrefix d (n' + 1)) pr.1 pr.2)) (ftsSub d v (n' + 1)))
         (1 + (((List.range (n' + 1)).map ownerDepth).sum + n' + ((List.range (n' + 1)).map (rootDigit d)).sum))
         (1 + (((List.range (n' + 1)).map ownerDepth).sum + n' + ((List.range (n' + 1)).map (rootDigit d)).sum)) := by
       intro pr
       exact exact_link (step121_exact (circuit_one_len (by decide)))
         (fun nxt=>by simpa only [Nat.add_sub_cancel] using ih (by omega) nxt)
     have hcomb := exact_link (ftsSubLayer_exact d v (n' + 1) cur) htail
     have heq : (ownerDepth (n' + 1) + rootDigit d (n' + 1)) +
         (1 + (((List.range (n' + 1)).map ownerDepth).sum + n' + ((List.range (n' + 1)).map (rootDigit d)).sum)) =
         ((List.range (n' + 1 + 1)).map ownerDepth).sum + (n' + 1 + 1 - 1) +
           ((List.range (n' + 1 + 1)).map (rootDigit d)).sum := by
       have hrg : ((List.range (n' + 1 + 1)).map (rootDigit d)).sum =
           ((List.range (n' + 1)).map (rootDigit d)).sum + rootDigit d (n' + 1) := by
         rw [List.range_succ,List.map_append,List.map_singleton,List.sum_append,
           List.sum_singleton]
       have ho : ((List.range (n' + 1 + 1)).map ownerDepth).sum =
           ((List.range (n' + 1)).map ownerDepth).sum + ownerDepth (n' + 1) := by
         rw [List.range_succ,List.map_append,List.map_singleton,List.sum_append,
           List.sum_singleton]
       omega
     simpa only [heq] using hcomb
theorem ftsClimb_exact (d : Draw) (v : CodecValue) (n k idx : Nat) (cur : Node) :
  Exact (ftsClimb d v n k idx cur) n n:=by
 induction n generalizing k idx cur with
 | zero=>exact exact_done cur
 | succ n ih =>
  unfold ftsClimb
  have hcomb:=exact_link
   (step120_exact (q:=topMerkleQ (positionWord d.pos) k (idx / 2)
    (orient (idx % 2) cur (sibAt d.pos v k cur)).1
    (orient (idx % 2) cur (sibAt d.pos v k cur)).2) (circuit_one_len (by decide)))
   (fun nxt=>ih (k + 1) (idx / 2) nxt)
  simpa only [Nat.add_comm 1 n] using hcomb
theorem fts_exact_cost (d : Draw) (v : CodecValue) :
  Exact (fts d v) (530 + uLog d.pos) (530 + uLog d.pos):=by
 unfold fts
 have hsum:=fts_sibling_steps_sum d
 have hu:=uLog_bounds d.pos
 have h1:=ftsTerminal_exact d v
 have h2:=fun v38=>ftsRing_exact d v 38 v38
 have h3:=fun v0=>ftsSub_exact d v 6 (by decide) v0
 have h4:=fun (subTop : Pair) =>
  step120_exact (q:=topOwnerQ (positionWord d.pos) d.owner.val v.nonces.n4.val subTop.1 subTop.2)
   (circuit_one_len (by decide))
 have h5:=fun ownerRoot =>
  exact_link (ftsClimb_exact d v (uLog d.pos - 1) 0 d.owner.val ownerRoot)
   (fun topNode=>exact_done (orient (d.owner.val / 2 ^ (uLog d.pos - 1)) topNode
    (sibAt d.pos v (uLog d.pos - 1) topNode)))
 have hstep45:=fun subTop=>exact_link (h4 subTop) h5
 have hstep345:=fun v0=>exact_link (h3 v0) hstep45
 have hstep2345:=fun v38=>exact_link (h2 v38) hstep345
 have hall:=exact_link h1 hstep2345
 have heq :
   (termDigit1 d + termDigit2 d + 1) +
    (38 * 9 + ((List.range 38).map (ringDigit d)).sum +
     (((List.range 6).map ownerDepth).sum + (6 - 1) + ((List.range 6).map (rootDigit d)).sum +
      (1 + (uLog d.pos - 1 + 0)))) =
   530 + uLog d.pos:=by
  rw [show ((List.range 6).map ownerDepth).sum = 48 from by decide]
  omega
 simpa only [heq] using hall
theorem reads_chain {ok : Query→ Prop} {mk : Nat→ Node→ Query}
    (hmk : ∀ i x,ok (mk i x)) (n i : Nat) (x : Node) :
    Reads ok (chain mk n i x):=by
  induction n generalizing i x with
  | zero=>exact read_done x
  | succ n ih=>exact read_ask (mk i x) _ (hmk i x) (fun y=>ih (i + 1) (project 121 y))
theorem reads_step121 {ok : Query→ Prop} {q : Query} (hq : ok q) : Reads ok (step121 q) :=
  read_ask q _ hq (fun _=>read_done _)
theorem reads_step120 {ok : Query→ Prop} {q : Query} (hq : ok q) : Reads ok (step120 q) :=
  read_ask q _ hq (fun _=>read_done _)
theorem ftsTerminal_reads_scope (d : Draw) (v : CodecValue) :
  Reads (InFtsScope d.pos) (ftsTerminal d v):=by
 unfold ftsTerminal
 refine read_link (reads_chain (fun st x=>termChainQ_scope d.pos _ 1 st x) _ _ _) fun _ => ?_
 refine read_link (reads_chain (fun st x=>termChainQ_scope d.pos _ 2 st x) _ _ _) fun _ => ?_
 exact reads_step121 (termMergeQ_scope d.pos _ _ _)
theorem ftsRingStep_reads_scope (d : Draw) (v : CodecValue) (i : Nat) (cur : Node) :
  Reads (InFtsScope d.pos) (ftsRingStep d v i cur):=by
 unfold ftsRingStep
 refine read_link (reads_chain (fun st x=>ringChainQ_scope d.pos i _ st x) _ _ _) fun _ => ?_
 refine read_link (reads_chain (fun st x=>ringChainQ_scope d.pos i _ st x) _ _ _) fun _ => ?_
 exact reads_step121 (ringNodeQ_scope d.pos i _ _ _)
theorem ftsRing_reads_scope (d : Draw) (v : CodecValue) (n : Nat) (cur : Node) :
  Reads (InFtsScope d.pos) (ftsRing d v n cur):=by
 induction n generalizing cur with
 | zero=>exact read_done cur
 | succ n ih=>exact read_link (ftsRingStep_reads_scope d v n cur) ih
theorem ftsSubLayer_reads_scope (d : Draw) (v : CodecValue) (i : Nat) (cur : Node) :
  Reads (InFtsScope d.pos) (ftsSubLayer d v i cur):=by
 unfold ftsSubLayer
 refine read_link (reads_chain (fun st x=>subChainQ_scope d.pos _ i _ st x) _ _ _) fun _ => ?_
 refine read_link (reads_chain (fun st x=>subChainQ_scope d.pos _ i _ st x) _ _ _) fun _ => ?_
 exact read_done _
theorem ftsSub_reads_scope (d : Draw) (v : CodecValue) (n : Nat) (cur : Node) :
   Reads (InFtsScope d.pos) (ftsSub d v n cur):=by
 induction n generalizing cur with
 | zero=>exact read_done _
 | succ n ih =>
   unfold ftsSub
   refine read_link (ftsSubLayer_reads_scope d v n cur) fun pr => ?_
   split
   · exact read_done pr
   · exact read_link (reads_step121 (subNodeQ_scope d.pos _ n _ _ _)) ih
theorem ftsClimb_reads_scope (d : Draw) (v : CodecValue) (n k idx : Nat) (cur : Node) :
  Reads (InFtsScope d.pos) (ftsClimb d v n k idx cur):=by
 induction n generalizing k idx cur with
 | zero=>exact read_done cur
 | succ n ih =>
  unfold ftsClimb
  exact read_link (reads_step120 (topMerkleQ_scope d.pos k _ _ _))
   (fun nxt=>ih (k + 1) (idx / 2) nxt)
theorem fts_reads_scope (d : Draw) (v : CodecValue) : Reads (InFtsScope d.pos) (fts d v):=by
 unfold fts
 refine read_link (ftsTerminal_reads_scope d v) fun v38 => ?_
 refine read_link (ftsRing_reads_scope d v 38 v38) fun v0 => ?_
 refine read_link (ftsSub_reads_scope d v 6 v0) fun subTop => ?_
 refine read_link (reads_step120 (topOwnerQ_scope d.pos _ _ _ _)) fun ownerRoot => ?_
 refine read_link (ftsClimb_reads_scope d v _ 0 _ ownerRoot) fun _ => ?_
 exact read_done _
theorem fts_reads_noPrf (d : Draw) (v : CodecValue) : Reads NoPrf (fts d v) :=
 weaker (fts_reads_scope d v) (fun _=>ftsScope_noPrf)
def evalChain (h : World) (mk : Nat→ Node→ Query) (n i : Nat) (x : Node) : Node :=
 (play h (chain mk n i x)).2
theorem play_chain_snd (h : World) (mk : Nat→ Node→ Query) (n i : Nat) (x : Node) :
  (play h (chain mk n i x)).2=evalChain h mk n i x:=rfl
theorem evalChain_zero (h : World) (mk : Nat→ Node→ Query) (i : Nat) (x : Node) :
  evalChain h mk 0 i x=x:=rfl
theorem evalChain_succ (h : World) (mk : Nat→ Node→ Query) (n i : Nat) (x : Node) :
  evalChain h mk (n + 1) i x=evalChain h mk n (i + 1) (project 121 (h (mk i x))):=by
 unfold evalChain
 conv=>lhs; rw [chain]
 exact ask_result h (mk i x) (fun y=>chain mk n (i + 1) (project 121 y))
theorem evalChain_add (h : World) (mk : Nat→ Node→ Query) (a b i : Nat) (x : Node) :
  evalChain h mk (a + b) i x=evalChain h mk b (i + a) (evalChain h mk a i x):=by
 induction a generalizing i x with
 | zero=>simp [evalChain_zero]
 | succ a ih =>
  rw [Nat.succ_add,evalChain_succ,evalChain_succ,ih (i + 1)]
  rw [show i + 1 + a=i + (a + 1) by omega]
theorem play_step121 (h : World) (q : Query) :
  play h (step121 q)=([(q,h q)],project 121 (h q)):=rfl
theorem play_step120 (h : World) (q : Query) :
  play h (step120 q)=([(q,h q)],project 120 (h q)):=rfl
def evalRingPair (h : World) (d : Draw) (v : CodecValue) (i : Nat) (cur : Node) : Pair :=
 let pos:=positionWord d.pos
 let actEnd:=evalChain h (fun st x=>ringChainQ pos i (ringSite d (i + 1)) st x) 8 0 cur
 let sibEnd := evalChain h (fun st x => ringChainQ pos i (ringSibSite d i) st x)
   (ringDigit d i) (8 - ringDigit d i) (chainAt v (6 + i))
 orient (bit d (6 + i)) actEnd sibEnd
def evalRingStep (h : World) (d : Draw) (v : CodecValue) (i : Nat) (cur : Node) : Node :=
 let pr:=evalRingPair h d v i cur
 project 121 (h (ringNodeQ (positionWord d.pos) i (ringSite d i) pr.1 pr.2))
end A156.Fts
end
section
namespace A156.Frozen
open A156.Flow A156.Sampling A156.Window
structure Pre where
 lf : Nat
 coeff : Nat
 node : Node
 deriving Inhabited
structure Row where
 node : Node
 chains : List History
 deriving Inhabited
def coeffs (seed : Key) (l : Layer) (t g : Nat) : CoreJob Nat:=do
 let zs ← many (fun j=>call (groupKey seed l.val t g j) (Detach.group_core ..)) 5 0
 pure (joinRaw zs)
theorem complete_groups : ∀ l : Layer,(N l.val/4)*4=N l.val:=by decide +kernel
/-- All layers expose four intermediate tips to three final chains. -/
def midCount (_ : Layer) : Nat := 4
def endCount (l : Layer) : Nat := 7 - midCount l
def endPair (l : Layer) (es ms : List Node) (i : Nat) : Pair :=
 let k:=alphabet l - 1 - 1 - i
 let a:=lengthAt l - 7
 if k < 2 then (ms.getD (2*k) 0,ms.getD (2*k+1) 0) else
   let j:=2*((k-2)%((a+1)/2))
   (es.getD j 0,es.getD (j+1) 0)
def fullLeaf (l : Layer) (t lf v : Nat) : CoreJob Row:=do
 let a:=lengthAt l - 7
 let w:=alphabet l - 1
 let ordinary ← many (fun j => walk (fun i x => hash 121 0 l.val t lf j i [x])
   w 0 (start v lf j)) a 0
 let es:=ordinary.map History.finish
 let folds ← many (fun j => walk (fun i x =>
   let m:=2*((w-1-i)%((a+1)/2))
   hash 121 1 l.val t lf j i [x,es.getD m 0,es.getD (m+1) 0]) w 0 (start v lf j)) (midCount l) a
 let ms:=folds.map History.finish
 let ends ← many (fun j => walk (fun i x =>
   let z:=endPair l es ms i
   hash 121 1 l.val t lf j i [x,z.1,z.2]) w 0 (start v lf j)) (endCount l) (a+midCount l)
 let nd ← hash 120 (A156.Bills.leafKind l) l.val t lf 0 0
   (ends.map History.finish)
 pure ⟨nd,ordinary++(folds++ends)⟩
def sibling (seed : Key) (l : Layer) (t lf : Nat) : CoreJob Pre:=do
 let coeff ← coeffs seed l t (lf/4)
 let row ← fullLeaf l t (lf^^^1) coeff
 pure ⟨lf^^^1,coeff,row.node⟩
def group (seed : Key) (l : Layer) (t g : Nat) (pre : Pre) : CoreJob (List Row):=do
 let coeff ← (if pre.lf/4=g then pure pre.coeff else coeffs seed l t g)
 many (fun j=>if pre.lf=4*g+j then pure ⟨pre.node,[]⟩ else
  fullLeaf l t (4*g+j) coeff) 4 0
def rows (seed : Key) (l : Layer) (t : Nat) (pre : Pre) : CoreJob (List Row):=do
 let gs ← many (fun g=>group seed l t g pre) (N l.val/4) 0
 pure gs.flatten
def upper (seed : Key) (lf : Nat) : CoreJob Row:=do
 let coeff ← coeffs seed 3 0 (lf/4)
 fullLeaf 3 0 lf coeff
def fullGroup (seed : Key) (l : Layer) (t g : Nat) : CoreJob (List Node):=do
 let coeff ← coeffs seed l t g
 many (fun j=>do
  let a ← fullLeaf l t (4*g+j) coeff
  pure a.node) 4 0
def canon (seed : Key) (l : Layer) (t : Nat) : CoreJob (List Node):=do
 let gs ← many (fullGroup seed l t) (N l.val/4) 0
 pure gs.flatten
variable (h : World) (seed : Key) (l : Layer) (t : Nat)
def valid (pre : Pre) : Prop :=
 pre.coeff=eval h (coeffs seed l t (pre.lf/4)) ∧
 pre.node=(eval h (fullLeaf l t pre.lf pre.coeff)).node
attribute [local irreducible] fullLeaf coeffs
theorem prepared (lf : Nat) : valid h seed l t (eval h (sibling seed l t lf)):=by
 have div : (lf ^^^ 1)/4=lf/4:=by
  rw [show 4=2^2 by decide,Nat.xor_div_two_pow]
  simp
 simp only [sibling,eval_bind,eval_pure,valid,div,and_self]
theorem group_eq (pre : Pre) (good : valid h seed l t pre) (g : Nat) :
   (eval h (group seed l t g pre)).map Row.node=eval h (fullGroup seed l t g):=by
 have eq : eval h (if pre.lf/4=g then pure pre.coeff else coeffs seed l t g) =
     eval h (coeffs seed l t g):=by
   split
   · rename_i found
     rw [eval_pure,←found]
     exact good.1
   rfl
 simp only [group,eval_bind,eq,eval_many,fullGroup,eval_pure,List.map_map]
 apply List.map_congr_left
 intro j hj
 have small : j < 4:=by simpa using (List.mem_range'_1.mp hj).2
 simp only [Function.comp_apply]
 by_cases here : pre.lf=4*g+j
 · have q : pre.lf/4=g:=by
     clear good eq hj
     omega
   rw [if_pos here,eval_pure,←here,←q,←good.1]
   exact good.2
 rw [if_neg here]
theorem rows_eq (pre : Pre) (good : valid h seed l t pre) :
  (eval h (rows seed l t pre)).map Row.node=eval h (canon seed l t):=by
 simp only [rows,canon,eval_bind,eval_pure,eval_many,List.map_flatten,List.map_map,
  Function.comp_def,group_eq h seed l t pre good]
end A156.Frozen
end
section
namespace A156.Frozen
open A156.Flow A156.Sampling A156.Window
def entry (o lf : Nat):=(2*(64*o+lf))%2053
def child (i site b : Nat):=(site + b*(1027^i % 2053))%2053
structure Terminal where
 node : Node
 one : History
 two : History
 deriving Inhabited
def privateChain (seed : Key) (p j a : Nat) : CoreJob History:=do
 let z ← call (terminalPRF seed p j a) (terminal_core ..)
 walk (fun i x=>hash 121 8 0 (bg p 0 0) j a i [x]) 5 0 (project 121 z)
def bottom (seed : Key) (p j : Nat) : CoreJob Terminal:=do
 let x ← privateChain seed p j 1
 let y ← privateChain seed p j 2
 let z ← hash 121 11 0 (bg p 0 0) j 0 0 [x.finish,y.finish]
 pure ⟨z,x,y⟩
abbrev Nodes:=List Node
abbrev Hist:=List History
structure Levels where
 ends : Nodes
 steps : List Hist
 deriving Inhabited
def ringLevel (p i : Nat) (xs : Nodes) : CoreJob (Nodes × Hist):=do
 let paths ← many (fun j => walk (fun s x => hash 121 6 0 (bg p i 0) j 0 s [x])
   8 0 (xs.getD j 0)) 2053 0
 let ys:=paths.map History.finish
 let zs ← many (fun j => hash 121 7 0 (bg p i 0) j 0 0
   [ys.getD (child i j 0) 0,ys.getD (child i j 1) 0]) 2053 0
 pure (zs,paths)
def subLevel (p o i : Nat) (xs : Nodes) : CoreJob (Nodes × Hist):=do
 let paths ← many (fun j => walk (fun s x => hash 121 4 i (bg p 0 o) j 0 s [x])
   (A156.Fts.ownerDepth i) 0 (xs.getD j 0)) (2^(i+1)) 0
 let ys:=paths.map History.finish
 let zs ← (if i=0 then pure ys else many (fun j => hash 121 5 i (bg p 0 o) j 0 0
   [ys.getD (2*j) 0,ys.getD (2*j+1) 0]) (2^i) 0)
 pure (zs,paths)
def collect (level : Nat→ Nodes→ CoreJob (Nodes × Hist)) : Nat→ Nodes→ CoreJob Levels
 | 0,xs=>pure ⟨xs,[]⟩
 | i+1,xs=>do
  let z ← level i xs
  let r ← collect level i z.1
  pure ⟨r.ends,r.steps++[z.2]⟩
structure Forest where
 terminal : List Terminal
 ring : Levels
 roots : List Levels
 deriving Inhabited
def forest (seed : Key) (p : Position) : CoreJob Forest:=do
 let pos:=positionWord p
 let ts ← many (bottom seed pos) 2053 0
 let rs ← collect (ringLevel pos) 38 (ts.map Terminal.node)
 let os ← many (fun o => collect (subLevel pos o) 6
   ((List.range 64).map fun j=>rs.ends.getD (entry o j) 0)) (owners p) 0
 pure ⟨ts,rs,os⟩
def ownerPairs (f : Forest) : List Pair :=
 f.roots.map (fun r=>(r.ends.getD 0 0,r.ends.getD 1 0))
def ownerCursor (p : Position) (f : Forest) :=
 startCursor (ownerCtx (positionWord p) (ownerPairs f)) (ownerLog p) (ownerShape (ownerLog p))
def treeCursor (l : Layer) (t : Nat) (xs : List Node) :=
 startCursor (treeCtx l.val t xs) (ht l.val) (htShape l.val)
end A156.Frozen
end
section
namespace A156.Frozen
open A156.Flow A156.Sampling A156.Window
def words : List Nat→ Nat→ List (List Nat)
 | [],s=>if s=0 then [[]] else []
 | c::cs,s=>(List.range (min c s + 1)).flatMap fun j =>
   (words cs (s-j)).map (j :: ·)
def guardWord (x : List Nat):=(x.getD 1 0 + x.getD 3 0 + x.getD 5 0)%2
def roots (b : Nat):=(words [5,7,8,8,9,10] 17).filter (fun w=>guardWord w == b)
def triples:=words [8,8,8] 9
def terminalBook:=words [8,8,5,5] 9
def rootWord (d : Draw) :=
 let full:=roots (guard d)
 full.getD (d.root.val*full.length/8112) []
def endWord (d : Draw):=terminalBook.getD d.terminal.val []
def ringDigit (d : Draw) (i : Nat) :=
 if i < 36 then (triples.getD (d.ordinary.val / 52^(i/3) % 52) []).getD (i%3) 0
 else (endWord d).getD (i-36) 0
def prefixAt (d : Draw) : Nat→ Nat
 | 0=>0
 | k+1=>2*prefixAt d k + bit d k
def site (d : Draw) : Nat→ Nat
 | 0=>entry d.owner.val (leaf d)
 | i+1=>child i (site d i) (bit d (6+i))
def rootSibling (d : Draw) (i : Nat):=2*prefixAt d i + (1-bit d i)
def ringSibling (d : Draw) (i : Nat):=child i (site d i) (1-bit d (6+i))
theorem prefix_leaf (d : Draw) : prefixAt d 6=leaf d:=by
 simp only [prefixAt,leaf]
 omega
def takeChain (x : Levels) (i j c d : Nat) :=
 opened ((x.steps.getD i []).getD j default) c d
def ftsChains (d : Draw) (f : Forest) :=
 let own:=f.roots.getD d.owner.val default
 let root:=rootWord d
 let first:=(List.range 6).map (fun i=>takeChain own i (rootSibling d i) (A156.Fts.ownerDepth i) (root.getD i 0))
 let next:=(List.range 38).map (fun i=>takeChain f.ring i (ringSibling d i) 8 (ringDigit d i))
 let t:=f.terminal.getD (site d 38) default
 let last:=endWord d
 first ++ next ++ [opened t.one 5 (last.getD 2 0),opened t.two 5 (last.getD 3 0)]
theorem fts_count (d : Draw) (f : Forest) : (ftsChains d f).length=46:=by
 simp [ftsChains]
def wotsChains (l : Layer) (r : Nat) (row : Row) :=
 let ds:=unrank l r
 (List.range (lengthAt l)).map fun j =>
  opened (row.chains.getD j default) (alphabet l - 1) (ds.getD j 0)
inductive Basis
 | fts (f : Forest)
 | lower (rs : List Row)
 deriving Inhabited
structure Selected where
 basis : Basis
 pick : Pick
 rank : Nat
 deriving Inhabited
structure Opening where
 chains : Nodes
 siblings : Nodes
 nonce : Nat
 deriving Inhabited
structure Body where
 fts : Opening
 lower : List Opening
 upperChains : Nodes
 upperFirst : Node
structure Openings where
 fts : Opening
 layers : List Opening
def ownerOpening (d : Draw) (x : Selected) : Opening :=
 let f:=match x.basis with | .fts f=>f | _=>default
 let a:=openPair x.pick (route (ownerLog d.pos) d.owner.val)
 ⟨ftsChains d f,a.1,a.2⟩
def lowerOpening (p : Position) (l : Layer) (r : Nat) (x : Selected) : Opening :=
 let rs:=match x.basis with | .lower rs=>rs | _=>[]
 let lf:=leafAt p l
 let a:=auth l.val lf (rs.map Row.node) x.pick
 ⟨wotsChains l r (rs.getD lf default),a.1,a.2⟩
def body (d : Draw) (t : Top) (xs : List Selected) (topRow : Row) : Body :=
 let x:=fun i=>xs.getD i default
 ⟨ownerOpening d (x 0),
  [lowerOpening d.pos 0 (x 0).rank (x 1),lowerOpening d.pos 1 (x 1).rank (x 2),
   lowerOpening d.pos 2 (x 2).rank (x 3)],
  wotsChains 3 (x 3).rank topRow,t.first d.pos.f3⟩
def complete (p : Pick) (d : Draw) (b : Body) : Openings :=
 let a:=openPair p (pathBits 3 d.pos.f3.val)
 ⟨b.fts,b.lower ++ [⟨b.upperChains,b.upperFirst::a.1,a.2⟩]⟩
def joinedChains (o : Openings):=o.fts.chains ++ o.layers.flatMap Opening.chains
abbrev Renderer:=(r : Salt)→ Draw→ Body→ {v : Codec.CodecValue // v.salt=r.toFin}
abbrev Packer:=(r : Salt)→ Draw→ Openings→ {v : Codec.CodecValue // v.salt=r.toFin}
def renderWith (pack : Packer) (p : Pick) : Renderer :=
 fun r d b=>pack r d (complete p d b)
end A156.Frozen
end
section
namespace A156.Frozen
open A156.Flow A156.Sampling A156.Window A156.Trace A156.Detach A156.Paid
structure Material where
 prior : Pre
 pending : Pre
 paused : Option (Basis × Cursor)
 pick : Pick
 saved : List Selected
 deriving Inhabited
def blank : Material:=⟨default,default,none,default,[]⟩
def prepare (k : Key) (p : Position) (l : Layer) (x : Material) : CoreJob (Material × Node):=do
 let prior ← sibling k l (treeAt p l) (leafAt p l)
 pure ({x with pending:=prior},prior.node)
def lower (l : Layer) : Layer:=⟨l.val-1,by omega⟩
def launch (k : Key) (p : Position) (l : Layer) (x : Material) : CoreJob (Basis × Cursor) :=
 match x.paused with
 | some live=>pure live
 | none =>
  if l=0 then do
   let f ← forest k p
   pure (.fts f,ownerCursor p f)
  else do
   let v:=lower l
   let t:=treeAt p v
   let rs ← rows k v t x.prior
   pure (.lower rs,treeCursor v t (rs.map Row.node))
def pause (x : Material) (b : Basis) (c : Cursor) (p : Pick) : Material :=
 {x with paused:=some (b,c),pick:=p}
def pull (k : Key) (p : Position) (l : Layer) (x : Material) : CoreJob (Option (Material × Pair)):=do
 let live ← launch k p l x
 let found ← advance live.2
 pure (found.map (fun y=>(pause x live.1 y.1 y.2,nodes y.2)))
def save (x : Material) (r : Nat) : Material :=
 let b:=(x.paused.map Prod.fst).getD default
 ⟨x.pending,default,none,default,x.saved ++ [⟨b,x.pick,r⟩]⟩
def finish (render : Renderer) (k : Key) (t : Top) (r : Salt) (d : Draw) (x : Material) :
  CoreJob {v : Codec.CodecValue // v.salt=r.toFin}:=do
 let topRow ← upper k d.pos.f3.val
 pure (render r d (body d t x.saved topRow))
def signer (render : Renderer) : Signer Material where
 chooseTop rs:=(choose rs).run
 init _ _ _ _:=blank
 prepare k _ d l x:=(prepare k d.pos l x).run
 next k _ d l x _:=(pull k d.pos l x).run
 save x _ _ r:=save x r
 finish k t r d x:=(finish render k t r d x).run
attribute [local irreducible] choose prepare pull finish blank topMatch searchM
variable (render : Renderer) (sk : Secret)
theorem policy : Policy (signer render) sk :=
 ⟨matcher_of (k:=seedOf sk) (signer render) (fun rs=>(choose rs).away),
  fun _ d l _ x=>(prepare (seedOf sk) d.pos l x).away,
  fun _ d l x _=>(pull (seedOf sk) d.pos l x).away⟩
theorem detached : Detached (signer render) sk:=Detach.detached (policy render sk)
theorem matcher_noPrf : Matcher (signer render) (seedOf sk) NoPrf :=
 matcher_of (k:=seedOf sk) (signer render) (fun rs=>(choose rs).noPrf)
theorem prepare_noPrf (t : Top) (d : Draw) (l : Layer) (x : Material) :
  Reads NoPrf ((signer render).prepare (seedOf sk) t d l x) :=
 (prepare (seedOf sk) d.pos l x).noPrf
theorem next_noPrf (t : Top) (d : Draw) (l : Layer) (x : Material) (nd : Node) :
  Reads NoPrf ((signer render).next (seedOf sk) t d l x nd) :=
 (pull (seedOf sk) d.pos l x).noPrf
theorem finish_noPrf (t : Top) (r : Salt) (d : Draw) (x : Material) :
  Reads NoPrf ((signer render).finish (seedOf sk) t r d x) :=
 (finish render (seedOf sk) t r d x).noPrf
theorem finish_away (t : Top) (r : Salt) (d : Draw) (x : Material) :
  Reads Away ((signer render).finish (seedOf sk) t r d x) :=
 (finish render (seedOf sk) t r d x).away
theorem background : Separate (Detach.background (signer render) sk) :=
 background_separate (detached render sk)
end A156.Frozen
end
section
namespace A156.Frozen
open A156.Flow A156.Sampling A156.Window A156.Trace A156.Paid
def testAt (l : Layer) (tree leaf : Nat) (q : Pair) : Query :=
 let ns:=[q.1,q.2]
 one (4 + l.val*2^8 + leaf*2^12 + hi ns*2^48 + tree*2^64 + payload ns*2^128)
theorem testAt_address (p : Position) (l : Layer) :
  wotsKey p l=testAt l (treeAt p l) (leafAt p l):=rfl
def accepts (h : World) (l : Layer) (tree leaf : Nat) (nd : Node) : Nat→ Nat→ Cursor→ Bool
 | 0,_,_=>false
 | n+1,j,c =>
  match eval h (advance c) with
  | none=>false
  | some (c',q) =>
   let verdict:=judge l nd (h (testAt l tree leaf (nodes q)))
   if verdict = .take then true else
    match transition j verdict with
    | none=>false
    | some j' => accepts h l tree leaf nd n j' c'
variable (h : World) (k : Key) (p : Position) (l : Layer)
attribute [local irreducible] advance rows forest treeCursor ownerCursor fullLeaf judge
theorem paused (x : Material) (b : Basis) (c : Cursor) (q : Pick) :
  eval h (launch k p l (pause x b c q))=(b,c):=by
 rw [launch]
 rfl
theorem step (x : Material) :
  (play h (pull k p l x).run).2 =
   (eval h (advance (eval h (launch k p l x)).2)).map (fun y =>
    (pause x (eval h (launch k p l x)).1 y.1 y.2,nodes y.2)):=by
 change eval h (pull k p l x)=_
 simp only [pull,eval_bind,eval_pure]
attribute [local irreducible] launch pull
theorem mirror (nd : Node) (n j : Nat) (x : Material) :
   let win:=(play h (search (fun y=>(pull k p l y).run) p l nd n j x)).2
   win.isSome=accepts h l (treeAt p l) (leafAt p l) nd n j (eval h (launch k p l x)).2 ∧
   ∀ y q,win=some (y,q)→ y.pending=x.pending:=by
 induction n generalizing x j with
 | zero=>simp [search,play,accepts]
 | succ n ih =>
   dsimp only
   rw [search,link_result,step,accepts]
   cases current : eval h (advance (eval h (launch k p l x)).2) with
   | none=>simp [play]
   | some v =>
     obtain ⟨c,q⟩:=v
     simp only [Option.map_some,ask_result,testAt_address]
     split
     · simp [play,pause]
     split
     · rename_i eq
       simp [play,eq]
     rename_i j' eq
     rw [eq]
     have next := ih j' (pause x (eval h (launch k p l x)).1 c q)
     rw [paused] at next
     exact next
def canonical (h : World) (k : Key) (p : Position) (l : Layer) :=
 if l=0 then ownerCursor p (eval h (forest k p))
 else treeCursor (lower l) (treeAt p (lower l))
  (eval h (canon k (lower l) (treeAt p (lower l))))
def Ready (x : Material) : Prop :=
 x.paused=none∧(l ≠ 0→ valid h k (lower l) (treeAt p (lower l)) x.prior)
theorem launch_eq (x : Material) (ok : Ready h k p l x) :
   (eval h (launch k p l x)).2=canonical h k p l:=by
 rw [launch,ok.1,canonical]
 by_cases e : l=0
 · simp only [e,if_true,eval_bind,eval_pure]
 simp only [e,if_false,eval_bind,eval_pure,rows_eq _ _ _ _ _ (ok.2 e)]
end A156.Frozen
end
section
namespace A156.Frozen
open A156.Flow A156.Sampling A156.Window A156.Trace
variable (h : World) (k : Key) (t : Top) (p : Position) (l : Layer)
def siblingAt (tree lf : Nat) :=
 if l=3 then t.first ⟨lf%412,Nat.mod_lt _ (by decide)⟩
 else (eval h (sibling k l tree lf)).node
def atPosition :=
 accepts h l (treeAt p l) (leafAt p l) (siblingAt h k t l (treeAt p l) (leafAt p l))
  (limit l) 13 (canonical h k p l)
def above (tree : Nat) :=
 let width:=2^ht l.val
 accepts h l (tree/width) (tree%width) (siblingAt h k t l (tree/width) (tree%width))
  (limit l) 13 (treeCursor (lower l) tree (eval h (canon k (lower l) tree)))
def gates : Gates :=
 ⟨fun u=>atPosition h k t u 0,above h k t 1,above h k t 2,above h k t 3⟩
theorem tree_indices (nonzero : l ≠ 0) :
  treeAt p (lower l) / 2^ht l.val=treeAt p l ∧
  treeAt p (lower l) % 2^ht l.val=leafAt p l:=by
 have all : ∀ i : Layer,i ≠ 0→ i=1∨i=2∨i=3:=by decide +kernel
 rcases all l nonzero with rfl|rfl|rfl <;>
  simp [show lower 1=0 by rfl,show lower 2=1 by rfl,show lower 3=2 by rfl,ht,treeAt,leafAt] <;> omega
attribute [local irreducible] sibling canon forest lower accepts treeCursor ownerCursor
theorem indexed (nonzero : l ≠ 0) :
  atPosition h k t p l=above h k t l (treeAt p (lower l)):=by
 obtain ⟨htree,hlf⟩:=tree_indices p l nonzero
 simp only [atPosition,canonical,nonzero,if_false,above,htree,hlf]
def readyAt (x : Material) : Material :=
 if l=3 then x else {x with pending:=eval h (sibling k l (treeAt p l) (leafAt p l))}
theorem staged (x : Material) (ok : Ready h k p l x) : Ready h k p l (readyAt h k p l x):=by
 unfold readyAt
 split <;> exact ok
theorem preserved (x : Material) (e : l ≠ 3) :
  valid h k l (treeAt p l) (readyAt h k p l x).pending:=by
 rw [readyAt,if_neg e]
 exact prepared h k l (treeAt p l) _
def beginStage (t : Top) (x : Material) :=
 if l=3 then (Plan.done (x,t.first p.f3) : Job (Material × Node))
 else (prepare k p l x).run
theorem initial (x : Material) : (play h (beginStage k p l t x)).2 =
   (readyAt h k p l x,siblingAt h k t l (treeAt p l) (leafAt p l)):=by
 rw [beginStage,readyAt,siblingAt]
 split
 · subst l
   have p3 : (⟨p.f3.val%412,Nat.mod_lt _ (by decide)⟩ : Fin 412) = p.f3 :=
     Fin.ext (Nat.mod_eq_of_lt p.f3.isLt)
   change (x,t.first p.f3)=(x,t.first ⟨p.f3.val%412,Nat.mod_lt _ (by decide)⟩)
   rw [p3]
 change eval h (prepare k p l x)=_
 simp only [prepare,eval_bind,eval_pure]
end A156.Frozen
end
section
namespace A156.Frozen
open A156.Flow A156.Sampling A156.Window A156.Trace A156.Detach A156.Paid
open A156.Codec (CodecValue)
variable (render : Renderer) (h : World) (k : Key) (t : Top) (d : Draw) (l : Layer)
attribute [local irreducible] prepare pull finish launch accepts choose upper search save readyAt
 sibling siblingAt canonical lower body rows
def Stored (p : Position) (l : Layer) (x : Material) :=
 x.paused=none∧(l ≠ 3→ valid h k l (treeAt p l) x.prior)
def live (x : Material) :=
 search (fun y=>(pull k d.pos l y).run) d.pos l
  (siblingAt h k t l (treeAt d.pos l) (leafAt d.pos l)) (limit l) 13 (readyAt h k d.pos l x)
theorem stage_gate (x : Material) (ok : Ready h k d.pos l x)
  (f : Material→ Job (Nat ⊕ CodecValue)) (afterCode : Option Nat)
  (rest : ∀ y,Stored h k d.pos l y→ outcome (play h (f y)).2=afterCode) :
  outcome (play h (stage (signer render) k t d l x f)).2 =
   if atPosition h k t d.pos l then afterCode else some l.val:=by
 let p:=d.pos
 let nd:=siblingAt h k t l (treeAt d.pos l) (leafAt d.pos l)
 have sh:=mirror h k d.pos l nd (limit l) 13 (readyAt h k d.pos l x)
 rw [launch_eq h k d.pos l _ (staged h k d.pos l x ok)] at sh
 change ((play h (live h k t d l x)).2.isSome=atPosition h k t d.pos l) ∧
  (∀ y q,(play h (live h k t d l x)).2=some (y,q)→
   y.pending=(readyAt h k d.pos l x).pending) at sh
 have pre : (if l=3 then (Plan.done (x,t.first d.pos.f3) : Job (Material × Node))
   else (signer render).prepare k t d l x)=beginStage k p l t x:=rfl
 have next (w : Node) : (fun y=>(signer render).next k t d l y w) =
   (fun y=>(pull k d.pos l y).run):=rfl
 unfold stage
 rw [pre,link_result,initial,link_result,next,←sh.1]
 unfold live at sh
 unfold p
 unfold live
 generalize (play h (search (fun y=>(pull k d.pos l y).run) d.pos l
  (siblingAt h k t l (treeAt d.pos l) (leafAt d.pos l)) (limit l) 13 (readyAt h k d.pos l x))).2=win at *
 cases win with
 | none=>simp only [done_result,outcome,Option.isSome_none,Bool.false_eq_true,if_false]
 | some z =>
  obtain ⟨u,b⟩:=z
  simp only [Option.isSome_some,if_true,ask_result]
  apply rest
  change Stored h k d.pos l (save u _)
  unfold Stored
  rw [save]
  exact ⟨rfl,fun e=>by
   change valid h k l (treeAt d.pos l) u.pending
   rw [sh.2 u b rfl]
   exact preserved h k d.pos l x e⟩
theorem code_eq (p : Position) :
  code (gates h k t) p =
   if atPosition h k t p 0 then
    if atPosition h k t p 1 then
     if atPosition h k t p 2 then
      if atPosition h k t p 3 then none else some 3
     else some 2
    else some 1
   else some 0:=by
 rw [indexed h k t p 1 (by decide),indexed h k t p 2 (by decide),indexed h k t p 3 (by decide)]
 unfold lower
 rfl
theorem agrees (rs : List Node) :
  Agrees h (gates h k t) (attempt (signer render) k rs t):=by
 intro r a
 rw [code_eq]
 unfold attempt
 refine stage_gate render h k t a 0 _ ⟨rfl,fun ne=>(ne rfl).elim⟩ _ _ ?_
 intro x hx
 have xReady : Ready h k a.pos 1 x:=by
  unfold Ready lower
  exact ⟨hx.1,fun _=>hx.2 (by decide)⟩
 refine stage_gate render h k t a 1 x xReady _ _ ?_
 intro y hy
 have yReady : Ready h k a.pos 2 y:=by
  unfold Ready lower
  exact ⟨hy.1,fun _=>hy.2 (by decide)⟩
 refine stage_gate render h k t a 2 y yReady _ _ ?_
 intro z hz
 have zReady : Ready h k a.pos 3 z:=by
  unfold Ready lower
  exact ⟨hz.1,fun _=>hz.2 (by decide)⟩
 refine stage_gate render h k t a 3 z zReady _ _ ?_
 intro w _
 rw [link_result,done_result]
 rfl
attribute [local irreducible] table attempt topRows
theorem available (sk : Secret) (rs : List Node)
  (found : (play h (table (signer render) (seedOf sk))).2=(rs,some t)) :
  Detach.Available (signer render) sk (⟨t.target,gates h (seedOf sk) t,starts sk h⟩) h :=
 ⟨rs,t,found,rfl,fun _=>rfl,agrees render h (seedOf sk) t rs⟩
theorem hasSheet (render : Renderer) (sk : Secret) (h : World)
  (someTop : (play h (table (signer render) (seedOf sk))).2.2 ≠ none) :
  HasSheet (Detach.background (signer render) sk h):=by
 apply (usable_iff h).mpr
 cases e : (play h (table (signer render) (seedOf sk))).2 with
 | mk rs q =>
  cases q with
  | none=>rw [e] at someTop; contradiction
  | some w=>exact ⟨_,available render h w sk rs e⟩
theorem sheet_iff (render : Renderer) (sk : Secret) (h : World) :
  HasSheet (Detach.background (signer render) sk h) ↔
   (play h (table (signer render) (seedOf sk))).2.2 ≠ none:=by
 refine ⟨?_,hasSheet render sk h⟩
 intro good
 obtain ⟨_,_,_,found,_⟩:=(usable_iff h).mp good
 rw [found]
 simp
end A156.Frozen
end
section
namespace A156.Fts
open A156.Flow A156.Sampling A156.Paid A156.Window A156.Trace A156.Detach
open A156.Codec (CodecValue)
open A156.Frozen (CoreJob History Terminal Levels Forest VT Pick Ctx)
theorem lexWords_eq_frozen_words : lexWords=A156.Frozen.words:=by
 funext cs s
 induction cs generalizing s with
 | nil=>rfl
 | cons c cs ih =>
  unfold lexWords A156.Frozen.words
  congr 1
  funext j
  rw [ih]
theorem c52_eq_frozen_triples : c52List=A156.Frozen.triples:=by
 unfold c52List A156.Frozen.triples
 rw [lexWords_eq_frozen_words]
theorem c178_eq_frozen_terminalBook : c178List=A156.Frozen.terminalBook:=by
 unfold c178List A156.Frozen.terminalBook
 rw [lexWords_eq_frozen_words]
theorem guardWord_eq_frozen : guardWord=A156.Frozen.guardWord:=rfl
theorem rootFullList_eq_frozen_roots (d : Draw) :
  rootFullList (guard d)=A156.Frozen.roots (guard d):=by
 have hg : guard d % 2=guard d:=by
  have h:=(guard_rule d).2
  omega
 unfold rootFullList A156.Frozen.roots
 rw [lexWords_eq_frozen_words,guardWord_eq_frozen,hg]
theorem rootWord_eq_frozen (d : Draw) :
  rootWord (guard d) d.root.val=A156.Frozen.rootWord d:=by
 rw [rootWord_eq_getD (guard d) d.root,rootFullList_eq_frozen_roots d]
 rfl
theorem ringDigit_eq_frozen (d : Draw) (i : Nat) :
  ringDigit d i=A156.Frozen.ringDigit d i:=by
 unfold ringDigit ordinaryTriple terminalWord A156.Frozen.ringDigit A156.Frozen.endWord
 rw [c52_eq_frozen_triples,c178_eq_frozen_terminalBook]
theorem termDigits_eq_frozen (d : Draw) :
  termDigit1 d=(A156.Frozen.endWord d).getD 2 0 ∧
  termDigit2 d=(A156.Frozen.endWord d).getD 3 0:=by
 unfold termDigit1 termDigit2 terminalWord A156.Frozen.endWord
 rw [c178_eq_frozen_terminalBook]
 exact ⟨rfl,rfl⟩
theorem bg_eq_frozen : bg=A156.Frozen.bg:=rfl
theorem uLog_eq_frozen_ownerLog (p : Position) : uLog p=A156.Frozen.ownerLog p:=by
 unfold uLog A156.Frozen.ownerLog f1 f3 A156.Frozen.shorten A156.Frozen.deep
 by_cases h1 : p.f1.val < 960 <;> by_cases h3 : p.f3.val < 312
 · simp [h1,h3,show ¬ 960 ≤ p.f1.val by omega,show ¬ 312 ≤ p.f3.val by omega]
 · simp [h1,h3,show ¬ 960 ≤ p.f1.val by omega,show 312 ≤ p.f3.val by omega]
 · simp [h1,h3,show 960 ≤ p.f1.val by omega,show ¬ 312 ≤ p.f3.val by omega]
 · simp [h1,h3,show 960 ≤ p.f1.val by omega,show 312 ≤ p.f3.val by omega]
theorem ringChild_eq_frozen (i site b : Nat) (hb : b < 2) :
  ringChild i site b=A156.Frozen.child i site b :=
 ringChild_bit_eq_mod i site b hb
theorem subPrefix_eq_frozen (d : Draw) (k : Nat) : subPrefix d k=A156.Frozen.prefixAt d k:=by
 induction k with
 | zero=>rfl
 | succ k ih=>simp [subPrefix,A156.Frozen.prefixAt,ih]
theorem ringSite_eq_frozen (d : Draw) (i : Nat) : ringSite d i=A156.Frozen.site d i:=by
 induction i with
 | zero=>rfl
 | succ i ih =>
  simp only [ringSite,A156.Frozen.site,ih]
  exact ringChild_eq_frozen i _ _ (bit_lt_two d (6 + i))
theorem subSib_eq_frozen (d : Draw) (k : Nat) : subSib d k=A156.Frozen.rootSibling d k:=by
 simp [subSib,A156.Frozen.rootSibling,subPrefix_eq_frozen]
theorem ringSibSite_eq_frozen (d : Draw) (i : Nat) :
  ringSibSite d i=A156.Frozen.ringSibling d i:=by
 simp only [ringSibSite,A156.Frozen.ringSibling,ringSite_eq_frozen]
 have hb:=bit_lt_two d (6 + i)
 exact ringChild_eq_frozen i _ _ (by omega)
theorem ownerShape_matched_eq (p : Position) (k d i : Nat)
   (hk : k + 1 + d=uLog p) (hi : i < 2 ^ d) :
   let u:=uLog p
   match A156.Frozen.shape 4 (2 ^ u) (k + 1) d i with
   | .join b _ _ _=>b=Route156.matched (f1 p) (f3 p) k
   | .tip _=>False:=by
 have hu:=uLog_bounds p
 have hnotTip : ¬ (k=0∧2 ^ uLog p ≤ 2 * i):=by
   intro ⟨hk0,hge⟩
   have huEq : uLog p=d + 1:=by omega
   rw [huEq,Nat.pow_succ'] at hge
   omega
 have hnotShallow : ¬ (k=1∧2 ^ uLog p ≤ 4 * i):=by
   intro ⟨hk1,hge⟩
   have huEq : uLog p=d + 2:=by omega
   rw [huEq,Nat.pow_succ',Nat.pow_succ'] at hge
   omega
 simp only [A156.Frozen.shape,if_neg hnotTip]
 have hcheck : ∀ s t : Route156.Flag, ∀ k' d' : Fin 6,
     k'.val + 1 + d'.val=4 + s.val + t.val→
     (if k'.val=0 then 0 else A156.Frozen.mBit 4 (d'.val + 1))=Route156.matched s t k'.val:=by
   decide +kernel
 have hcond : (k=0∨k=1∧2 ^ uLog p ≤ 4 * i) ↔ k=0:=by
   constructor
   · rintro (rfl | h)
     · rfl
     · exact False.elim (hnotShallow h)
   · exact Or.inl
 simp only [hcond]
 exact hcheck (f1 p) (f3 p) ⟨k,by omega⟩ ⟨d,by omega⟩ hk
theorem project_lt (bits : Nat) (hb : bits ≤ 121) (a : Answer) :
  (project bits a).toNat < 150 * 2 ^ bits:=by
 unfold project
 have h1 : a.toNat % 2 ^ bits < 2 ^ bits:=Nat.mod_lt _ (Nat.pow_pos (by decide))
 have h2 : a.toNat / 2 ^ 128 % 2 ^ 64 % 150 < 150:=Nat.mod_lt _ (by decide)
 have hmul : (a.toNat / 2 ^ 128 % 2 ^ 64 % 150 + 1) * 2 ^ bits ≤ 150 * 2 ^ bits :=
  Nat.mul_le_mul_right _ h2
 rw [Nat.add_mul,Nat.one_mul] at hmul
 have hpow : 2 ^ bits ≤ 2 ^ 121:=Nat.pow_le_pow_right (by decide) hb
 have hlt129 : 150 * 2 ^ bits < 2 ^ 129:=by
  have : 150 * 2 ^ bits ≤ 150 * 2 ^ 121:=Nat.mul_le_mul_left 150 hpow
  exact Nat.lt_of_le_of_lt this (by decide +kernel : 150 * 2 ^ 121 < 2 ^ 129)
 rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
 omega
theorem eval_hash121 (h : World) (k l t idx arg step : Nat) (ns : List Node) :
  A156.Frozen.eval h (A156.Frozen.hash 121 k l t idx arg step ns) =
   project 121 (h (circuit k l t idx arg step ns)):=rfl
theorem walk_hash121_spec (h : World) (mk : Nat→ Node→ Query)
   (step : Nat→ Node→ CoreJob Node)
   (hstep : ∀ s x,A156.Frozen.eval h (step s x)=project 121 (h (mk s x)))
   (n i : Nat) (init : Node) :
   let hist:=A156.Frozen.eval h (A156.Frozen.walk step n i init)
   hist.finish=evalChain h mk n i init ∧
   hist.values.length=n + 1 ∧
   (∀ m ≤ n,hist.values.getD m 0=evalChain h mk m i init) ∧
   (init.toNat < 150 * 2 ^ 121→ ∀ m ≤ n,(hist.values.getD m 0).toNat < 150 * 2 ^ 121):=by
 induction n generalizing i init with
 | zero =>
   refine ⟨rfl,rfl,?_,?_⟩
   · intro m hm
     have hm0 : m=0:=by omega
     subst hm0; rfl
   · intro hinit m hm
     have hm0 : m=0:=by omega
     subst hm0; exact hinit
 | succ n ih =>
   have hrec:=ih (i + 1) (project 121 (h (mk i init)))
   have hwalk : A156.Frozen.eval h (A156.Frozen.walk step (n + 1) i init) =
       let z:=A156.Frozen.eval h (A156.Frozen.walk step n (i + 1) (project 121 (h (mk i init))))
       ⟨z.finish,init :: z.values⟩:=by
     conv=>lhs; arg 2; rw [A156.Frozen.walk]
     rw [A156.Frozen.eval_bind,hstep i init,A156.Frozen.eval_bind,A156.Frozen.eval_pure]
   have hfin : (A156.Frozen.eval h (A156.Frozen.walk step (n + 1) i init)).finish =
       (A156.Frozen.eval h (A156.Frozen.walk step n (i + 1) (project 121 (h (mk i init))))).finish:=by
     rw [hwalk]
   have hvals : (A156.Frozen.eval h (A156.Frozen.walk step (n + 1) i init)).values =
       init :: (A156.Frozen.eval h (A156.Frozen.walk step n (i + 1) (project 121 (h (mk i init))))).values:=by
     rw [hwalk]
   refine ⟨by rw [hfin,hrec.1,evalChain_succ],by rw [hvals,List.length_cons,hrec.2.1],?_,?_⟩
   · intro m hm
     rw [hvals]
     cases m with
     | zero=>rfl
     | succ m' =>
       simp only [List.getD_eq_getElem?_getD,List.getElem?_cons_succ]
       rw [evalChain_succ]
       exact hrec.2.2.1 m' (by omega)
   · intro hinit m hm
     rw [hvals]
     cases m with
     | zero=>exact hinit
     | succ m' =>
       simp only [List.getD_eq_getElem?_getD,List.getElem?_cons_succ]
       exact hrec.2.2.2 (project_lt 121 (Nat.le_refl _) _) m' (by omega)
theorem evalChain_opened_walk (h : World) (mk : Nat→ Node→ Query)
  (step : Nat→ Node→ CoreJob Node)
  (hstep : ∀ s x,A156.Frozen.eval h (step s x)=project 121 (h (mk s x)))
  (n i d : Nat) (hd : d ≤ n) (init : Node) :
  let hist:=A156.Frozen.eval h (A156.Frozen.walk step n i init)
  evalChain h mk d (i + (n - d)) (A156.Frozen.opened hist n d)=hist.finish:=by
 have hs:=walk_hash121_spec h mk step hstep n i init
 dsimp only
 unfold A156.Frozen.opened
 rw [hs.2.2.1 (n - d) (by omega),hs.1,← evalChain_add,show n - d + d=n by omega]
private theorem list_getD_map_range' {α : Type} [Inhabited α] (f : Nat → α) (n i k : Nat)
    (hk : k < n) (dflt : α) :
    ((List.range' i n).map f).getD k dflt = f (i + k) := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getElem?_range' hk, Option.map_some, Option.getD_some]
  simp
private theorem eval_many_getD {α : Type} [Inhabited α] (h : World) (f : Nat→ CoreJob α)
    (n k : Nat) (hk : k < n) (dflt : α) :
    (A156.Frozen.eval h (A156.Frozen.many f n 0)).getD k dflt=A156.Frozen.eval h (f k):=by
  rw [A156.Frozen.eval_many, list_getD_map_range' _ n 0 k hk dflt, Nat.zero_add]
private theorem eval_many_length {α : Type} (h : World) (f : Nat→ CoreJob α) (n i : Nat) :
    (A156.Frozen.eval h (A156.Frozen.many f n i)).length=n:=by
  rw [A156.Frozen.eval_many,List.length_map,List.length_range']
private theorem eval_collect_steps_length
  (h : World) (level : Nat→ List Node→ CoreJob (List Node × List History))
  (n : Nat) (xs : List Node) :
  (A156.Frozen.eval h (A156.Frozen.collect level n xs)).steps.length=n:=by
 induction n generalizing xs with
 | zero=>rfl
 | succ n ih =>
  simp only [A156.Frozen.collect,A156.Frozen.eval_bind,A156.Frozen.eval_pure,
   List.length_append,List.length_singleton,ih]
private theorem eval_collect_succ
   (h : World) (level : Nat→ List Node→ CoreJob (List Node × List History))
   (n : Nat) (xs : List Node) :
   let z:=A156.Frozen.eval h (level n xs)
   let r:=A156.Frozen.eval h (A156.Frozen.collect level n z.1)
   let full:=A156.Frozen.eval h (A156.Frozen.collect level (n + 1) xs)
   full.ends=r.ends ∧
   (∀ i < n,full.steps.getD i []=r.steps.getD i []) ∧
   full.steps.getD n []=z.2:=by
 have hfull : A156.Frozen.eval h (A156.Frozen.collect level (n + 1) xs) =
     let z:=A156.Frozen.eval h (level n xs)
     let r:=A156.Frozen.eval h (A156.Frozen.collect level n z.1)
     ⟨r.ends,r.steps ++ [z.2]⟩:=by
   simp only [A156.Frozen.collect,A156.Frozen.eval_bind,A156.Frozen.eval_pure]
 have hlen:=eval_collect_steps_length h level n (A156.Frozen.eval h (level n xs)).1
 rw [hfull]
 refine ⟨rfl,?_,?_⟩
 · intro i hi
   simp only [List.getD_eq_getElem?_getD]
   rw [List.getElem?_append_left (by omega)]
 · simp only [List.getD_eq_getElem?_getD]
   rw [List.getElem?_append_right (by omega),hlen,Nat.sub_self]
   rfl
private theorem ringLevel_body_eq (h : World) (d : Draw) (v : CodecValue)
   (i : Nat) (hi : i < 38) (xs : List Node) (paths : List History)
   (hpaths_len : paths.length=2053)
   (hpaths_get : ∀ j < 2053,paths.getD j default =
     A156.Frozen.eval h (A156.Frozen.walk
       (fun s x=>A156.Frozen.hash 121 6 0 (A156.Frozen.bg (positionWord d.pos) i 0) j 0 s [x])
       8 0 (xs.getD j 0)))
   (hchain : chainAt v (6 + i) =
     A156.Frozen.opened (paths.getD (A156.Frozen.ringSibling d i) default) 8 (ringDigit d i)) :
   (play h (ftsRingStep d v i (xs.getD (A156.Frozen.site d (i + 1)) 0))).2 =
     let ys:=paths.map History.finish
     project 121 (h (circuit 7 0 (A156.Frozen.bg (positionWord d.pos) i 0) (ringSite d i) 0 0
       [ys.getD (A156.Frozen.child i (ringSite d i) 0) 0,
        ys.getD (A156.Frozen.child i (ringSite d i) 1) 0])):=by
 have hsAct:=ringSite_lt d (i + 1)
 have hsSib:=ringSibSite_lt d i
 have hb:=bit_lt_two d (6 + i)
 have hdig:=ringDigit_le d i hi
 let pos:=positionWord d.pos
 let p:=ringSite d i
 let act:=ringSite d (i + 1)
 let sib:=ringSibSite d i
 let ys:=paths.map History.finish
 have hys_get : ∀ j < 2053,ys.getD j 0 =
     evalChain h (fun s x=>ringChainQ pos i j s x) 8 0 (xs.getD j 0):=by
   intro j hj
   dsimp only [ys]
   rw [List.getD_eq_getElem?_getD,List.getElem?_map,
     List.getElem?_eq_getElem (by omega : j < paths.length)]
   have hpj : paths[j]'(by omega) = paths.getD j default := by
     rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega)]
     simp only [Option.getD_some]
   rw [Option.map_some,Option.getD_some,hpj,hpaths_get j hj]
   exact (walk_hash121_spec h (fun s x=>ringChainQ pos i j s x)
     (fun s x=>A156.Frozen.hash 121 6 0 (A156.Frozen.bg pos i 0) j 0 s [x])
     (fun _ _=>rfl) 8 0 (xs.getD j 0)).1
 have hact_end : evalChain h (fun s x=>ringChainQ pos i act s x) 8 0
     (xs.getD (A156.Frozen.site d (i + 1)) 0)=ys.getD act 0:=by
   rw [← ringSite_eq_frozen d (i + 1),hys_get act hsAct]
 have hsib_end : evalChain h (fun s x=>ringChainQ pos i sib s x)
     (ringDigit d i) (8 - ringDigit d i) (chainAt v (6 + i))=ys.getD sib 0:=by
   rw [hchain,← ringSibSite_eq_frozen d i,hpaths_get sib hsSib,hys_get sib hsSib]
   have hopen:=evalChain_opened_walk h (fun s x=>ringChainQ pos i sib s x)
     (fun s x=>A156.Frozen.hash 121 6 0 (A156.Frozen.bg pos i 0) sib 0 s [x])
     (fun _ _=>rfl) 8 0 (ringDigit d i) hdig (xs.getD sib 0)
   have hfin:=(walk_hash121_spec h (fun s x=>ringChainQ pos i sib s x)
     (fun s x=>A156.Frozen.hash 121 6 0 (A156.Frozen.bg pos i 0) sib 0 s [x])
     (fun _ _=>rfl) 8 0 (xs.getD sib 0)).1
   simpa only [Nat.zero_add,hfin] using hopen
 have horient : orient (bit d (6 + i)) (ys.getD act 0) (ys.getD sib 0) =
     (ys.getD (A156.Frozen.child i p 0) 0,ys.getD (A156.Frozen.child i p 1) 0):=by
   have hact_eq : act=A156.Frozen.child i p (bit d (6 + i)):=by
     change ringSite d (i + 1)=_
     rw [ringSite,ringChild_eq_frozen i p _ hb]
   have hsib_eq : sib=A156.Frozen.child i p (1 - bit d (6 + i)):=by
     change ringSibSite d i=_
     rw [ringSibSite,ringChild_eq_frozen i p _ (by omega)]
   rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hb) with h0 | h1
   · have hb0 : bit d (6 + i) = 0 := by omega
     rw [hact_eq,hsib_eq,hb0]
     simp [orient]
   · rw [hact_eq,hsib_eq,h1]
     simp [orient]
 unfold ftsRingStep
 rw [link_result,play_chain_snd]
 change (play h (link (chain (fun st x=>ringChainQ pos i sib st x) (ringDigit d i)
     (8 - ringDigit d i) (chainAt v (6 + i))) fun sibEnd =>
   let pr := orient (bit d (6 + i))
     (evalChain h (fun st x=>ringChainQ pos i act st x) 8 0
       (xs.getD (A156.Frozen.site d (i + 1)) 0)) sibEnd
   step121 (ringNodeQ pos i p pr.1 pr.2))).2=_
 rw [hact_end,link_result,play_chain_snd,hsib_end,horient,play_step121]
 unfold ringNodeQ
 rw [bg_eq_frozen]
private theorem ringLevel_step_eq (h : World) (d : Draw) (v : CodecValue)
   (i : Nat) (hi : i < 38) (xs : List Node)
   (hchain : chainAt v (6 + i) =
     A156.Frozen.opened
       (((A156.Frozen.eval h (A156.Frozen.ringLevel (positionWord d.pos) i xs)).2).getD
         (A156.Frozen.ringSibling d i) default) 8 (ringDigit d i)) :
   (play h (ftsRingStep d v i (xs.getD (A156.Frozen.site d (i + 1)) 0))).2 =
     ((A156.Frozen.eval h (A156.Frozen.ringLevel (positionWord d.pos) i xs)).1).getD
       (A156.Frozen.site d i) 0:=by
 have hrl : A156.Frozen.eval h (A156.Frozen.ringLevel (positionWord d.pos) i xs) =
     let paths := A156.Frozen.eval h (A156.Frozen.many (fun j => A156.Frozen.walk
       (fun s x=>A156.Frozen.hash 121 6 0 (A156.Frozen.bg (positionWord d.pos) i 0) j 0 s [x])
       8 0 (xs.getD j 0)) 2053 0)
     let ys:=paths.map History.finish
     (A156.Frozen.eval h (A156.Frozen.many (fun j =>
       A156.Frozen.hash 121 7 0 (A156.Frozen.bg (positionWord d.pos) i 0) j 0 0
         [ys.getD (A156.Frozen.child i j 0) 0,ys.getD (A156.Frozen.child i j 1) 0]) 2053 0),
      paths):=by
   unfold A156.Frozen.ringLevel
   rw [A156.Frozen.eval_bind,A156.Frozen.eval_bind,A156.Frozen.eval_pure]
 rw [hrl] at hchain ⊢
 dsimp only at hchain ⊢
 rw [← ringSite_eq_frozen d i,
   eval_many_getD h _ 2053 (ringSite d i) (ringSite_lt d i) 0,eval_hash121]
 exact ringLevel_body_eq h d v i hi xs _
   (eval_many_length h _ 2053 0)
   (fun j hj=>eval_many_getD h _ 2053 j hj default) hchain
private theorem honest_ftsRing_aux (h : World) (d : Draw) (v : CodecValue) :
   ∀ n ≤ 38,∀ xs : List Node,
     (∀ i < n,chainAt v (6 + i) =
       A156.Frozen.takeChain
         (A156.Frozen.eval h (A156.Frozen.collect (A156.Frozen.ringLevel (positionWord d.pos)) n xs))
         i (A156.Frozen.ringSibling d i) 8 (ringDigit d i))→
     (play h (ftsRing d v n (xs.getD (A156.Frozen.site d n) 0))).2 =
       (A156.Frozen.eval h (A156.Frozen.collect (A156.Frozen.ringLevel (positionWord d.pos)) n xs)).ends.getD
         (A156.Frozen.site d 0) 0:=by
 intro n hn
 induction n with
 | zero =>
   intro xs _
   rfl
 | succ n ih =>
   intro xs hch
   have hcol:=eval_collect_succ h (A156.Frozen.ringLevel (positionWord d.pos)) n xs
   have hstep := ringLevel_step_eq h d v n (by omega) xs (by
     have hc:=hch n (Nat.lt_succ_self n)
     unfold A156.Frozen.takeChain at hc
     rwa [hcol.2.2] at hc)
   have hrec := ih (by omega) (A156.Frozen.eval h (A156.Frozen.ringLevel (positionWord d.pos) n xs)).1
     (fun i hi=>by
       have hc:=hch i (by omega)
       unfold A156.Frozen.takeChain at hc ⊢
       rwa [hcol.2.1 i hi] at hc)
   conv=>lhs; arg 1; arg 2; rw [ftsRing]
   rw [link_result,hstep,hrec,hcol.1]
private theorem subLevel_step_eq (h : World) (d : Draw) (v : CodecValue)
   (i : Nat) (xs : List Node)
   (hchain : chainAt v i =
     A156.Frozen.opened
       (((A156.Frozen.eval h (A156.Frozen.subLevel (positionWord d.pos) d.owner.val i xs)).2).getD
         (A156.Frozen.rootSibling d i) default) (A156.Fts.ownerDepth i) (rootDigit d i)) :
   let z:=A156.Frozen.eval h (A156.Frozen.subLevel (positionWord d.pos) d.owner.val i xs)
   let pr:=(play h (ftsSubLayer d v i (xs.getD (A156.Frozen.prefixAt d (i + 1)) 0))).2
   (i=0→ pr=(z.1.getD 0 0,z.1.getD 1 0)) ∧
   (i ≠ 0→ project 121 (h (subNodeQ (positionWord d.pos) d.owner.val i (subPrefix d i) pr.1 pr.2)) =
     z.1.getD (A156.Frozen.prefixAt d i) 0):=by
 have hp:=subPrefix_lt d i
 have hactLt:=subAct_lt d i
 have hsibLt:=subSib_lt d i
 have hb:=bit_lt_two d i
 have hdig : rootDigit d i ≤ ownerDepth i:=by
  by_cases hi : i < 5
  · rw [ownerDepth,if_pos hi]
    exact rootDigit_max d i
  · rw [ownerDepth,if_neg hi]
    exact Nat.le_trans (rootDigit_le d i) (by decide)
 let pos:=positionWord d.pos
 let own:=d.owner.val
 let p:=subPrefix d i
 let act:=subAct d i
 let sib:=subSib d i
 let paths := A156.Frozen.eval h
   (A156.Frozen.many (fun j=>A156.Frozen.walk
     (fun s x=>A156.Frozen.hash 121 4 i (bg pos 0 own) j 0 s [x]) (A156.Fts.ownerDepth i) 0 (xs.getD j 0))
     (2 ^ (i + 1)) 0)
 let ys:=paths.map History.finish
 have hsl : A156.Frozen.eval h (A156.Frozen.subLevel pos own i xs) =
     (if i=0 then ys
      else A156.Frozen.eval h (A156.Frozen.many (fun j =>
       A156.Frozen.hash 121 5 i (bg pos 0 own) j 0 0
         [ys.getD (2 * j) 0,ys.getD (2 * j + 1) 0]) (2 ^ i) 0),
      paths):=by
   unfold A156.Frozen.subLevel
   simp only [A156.Frozen.eval_bind,A156.Frozen.eval_pure]
   split <;> rfl
 have hpaths_len : paths.length=2 ^ (i + 1):=eval_many_length h _ (2 ^ (i + 1)) 0
 have hys_get : ∀ j < 2 ^ (i + 1),ys.getD j 0 =
     evalChain h (fun s x=>subChainQ pos own i j s x) (A156.Fts.ownerDepth i) 0 (xs.getD j 0):=by
   intro j hj
   dsimp only [ys]
   rw [List.getD_eq_getElem?_getD,List.getElem?_map,
     List.getElem?_eq_getElem (by omega : j < paths.length)]
   have hpj : paths[j]'(by omega) = paths.getD j default := by
     rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega)]
     rfl
   rw [Option.map_some,Option.getD_some,hpj,eval_many_getD h _ (2 ^ (i + 1)) j hj]
   exact (walk_hash121_spec h (fun s x=>subChainQ pos own i j s x)
     (fun s x=>A156.Frozen.hash 121 4 i (bg pos 0 own) j 0 s [x])
     (fun _ _=>rfl) (A156.Fts.ownerDepth i) 0 (xs.getD j 0)).1
 have hact_end : evalChain h (fun s x=>subChainQ pos own i act s x) (A156.Fts.ownerDepth i) 0
     (xs.getD (A156.Frozen.prefixAt d (i + 1)) 0)=ys.getD act 0:=by
   rw [← subPrefix_eq_frozen d (i + 1),subPrefix_succ,hys_get act hactLt]
 have hsib_end : evalChain h (fun s x=>subChainQ pos own i sib s x)
     (rootDigit d i) ((A156.Fts.ownerDepth i) - rootDigit d i) (chainAt v i)=ys.getD sib 0:=by
   rw [hchain,hsl,← subSib_eq_frozen d i]
   have hpj : paths.getD sib default =
       A156.Frozen.eval h (A156.Frozen.walk
         (fun s x=>A156.Frozen.hash 121 4 i (bg pos 0 own) sib 0 s [x])
         (A156.Fts.ownerDepth i) 0 (xs.getD sib 0)):=eval_many_getD h _ (2 ^ (i + 1)) sib hsibLt default
   rw [hpj,hys_get sib hsibLt]
   have hopen:=evalChain_opened_walk h (fun s x=>subChainQ pos own i sib s x)
     (fun s x=>A156.Frozen.hash 121 4 i (bg pos 0 own) sib 0 s [x])
     (fun _ _=>rfl) (A156.Fts.ownerDepth i) 0 (rootDigit d i) hdig (xs.getD sib 0)
   have hfin:=(walk_hash121_spec h (fun s x=>subChainQ pos own i sib s x)
     (fun s x=>A156.Frozen.hash 121 4 i (bg pos 0 own) sib 0 s [x])
     (fun _ _=>rfl) (A156.Fts.ownerDepth i) 0 (xs.getD sib 0)).1
   simpa only [Nat.zero_add,hfin] using hopen
 have horient : orient (bit d i) (ys.getD act 0) (ys.getD sib 0) =
     (ys.getD (2 * p) 0,ys.getD (2 * p + 1) 0):=by
   rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hb) with h0 | h1
   · have hb0 : bit d i = 0 := by omega
     simp [orient,act,sib,subAct,subSib,hb0,p]
   · simp [orient,act,sib,subAct,subSib,h1,p]
 have hpr : (play h (ftsSubLayer d v i (xs.getD (A156.Frozen.prefixAt d (i + 1)) 0))).2 =
     (ys.getD (2 * p) 0,ys.getD (2 * p + 1) 0):=by
   unfold ftsSubLayer
   rw [link_result,play_chain_snd]
   change (play h (link (chain (fun st x=>subChainQ pos own i sib st x) (rootDigit d i)
       ((A156.Fts.ownerDepth i) - rootDigit d i) (chainAt v i)) fun sibEnd =>
     .done (orient (bit d i)
       (evalChain h (fun st x=>subChainQ pos own i act st x) (A156.Fts.ownerDepth i) 0
         (xs.getD (A156.Frozen.prefixAt d (i + 1)) 0)) sibEnd))).2=_
   rw [hact_end,link_result,play_chain_snd,hsib_end,done_result,horient]
 rw [hpr,hsl]
 refine ⟨?_,?_⟩
 · intro hi0
   subst hi0
   simp [p,subPrefix]
 · intro hne
   rw [if_neg hne,← subPrefix_eq_frozen d i,eval_many_getD h _ (2 ^ i) p hp 0]
   rfl
private theorem honest_ftsSub_aux (h : World) (d : Draw) (v : CodecValue) :
   ∀ n,1 ≤ n→ ∀ xs : List Node,
     (∀ i < n,chainAt v i =
       A156.Frozen.takeChain
         (A156.Frozen.eval h
           (A156.Frozen.collect (A156.Frozen.subLevel (positionWord d.pos) d.owner.val) n xs))
         i (A156.Frozen.rootSibling d i) (A156.Fts.ownerDepth i) (rootDigit d i))→
     (play h (ftsSub d v n (xs.getD (A156.Frozen.prefixAt d n) 0))).2 =
       ((A156.Frozen.eval h
           (A156.Frozen.collect (A156.Frozen.subLevel (positionWord d.pos) d.owner.val) n xs)).ends.getD 0 0,
        (A156.Frozen.eval h
           (A156.Frozen.collect (A156.Frozen.subLevel (positionWord d.pos) d.owner.val) n xs)).ends.getD 1 0):=by
 intro n h1
 induction n with
 | zero=>omega
 | succ n ih =>
   intro xs hch
   have hcol:=eval_collect_succ h (A156.Frozen.subLevel (positionWord d.pos) d.owner.val) n xs
   have hstep:=subLevel_step_eq h d v n xs (by
     have hc:=hch n (Nat.lt_succ_self n)
     unfold A156.Frozen.takeChain at hc
     rwa [hcol.2.2] at hc)
   cases n with
   | zero =>
     conv=>lhs; arg 1; arg 2; rw [ftsSub]
     rw [link_result,if_pos rfl,done_result,hstep.1 rfl,hcol.1]
     rw [A156.Frozen.collect,A156.Frozen.eval_pure]
   | succ n' =>
     have hne : n' + 1 ≠ 0 := by omega
     conv=>lhs; arg 1; arg 2; rw [ftsSub]
     rw [link_result,if_neg hne,link_result,play_step121,hstep.2 hne]
     have hrec := ih (by omega)
       (A156.Frozen.eval h (A156.Frozen.subLevel (positionWord d.pos) d.owner.val (n' + 1) xs)).1
       (fun i hi=>by
         have hc:=hch i (by omega)
         unfold A156.Frozen.takeChain at hc ⊢
         rwa [hcol.2.1 i hi] at hc)
     rw [hrec,hcol.1]
private theorem honest_fts_forest_body (h : World) (seed : Key) (d : Draw) (v : CodecValue)
   (ts : List Terminal) (rs : Levels) (os : List Levels)
   (hts_len : ts.length=2053)
   (hts_38 : ts.getD (ringSite d 38) default =
     A156.Frozen.eval h (A156.Frozen.bottom seed (positionWord d.pos) (ringSite d 38)))
   (hrs_eq : rs=A156.Frozen.eval h
     (A156.Frozen.collect (A156.Frozen.ringLevel (positionWord d.pos)) 38 (ts.map Terminal.node)))
   (hos_len : os.length=owners d.pos)
   (hos_own : os.getD d.owner.val default =
     A156.Frozen.eval h (A156.Frozen.collect (A156.Frozen.subLevel (positionWord d.pos) d.owner.val) 6
       ((List.range 64).map fun j=>rs.ends.getD (A156.Frozen.entry d.owner.val j) 0)))
   (hgetChain : ∀ i < 46,chainAt v i =
     (A156.Frozen.ftsChains d ⟨ts,rs,os⟩).getD i 0) :
   let f : Forest:=⟨ts,rs,os⟩
   let v38:=(f.terminal.getD (A156.Frozen.site d 38) default).node
   let v0:=f.ring.ends.getD (A156.Frozen.entry d.owner.val (leaf d)) 0
   (play h (ftsTerminal d v)).2=v38 ∧
   (play h (ftsRing d v 38 v38)).2=v0 ∧
   (play h (ftsSub d v 6 v0)).2=(A156.Frozen.ownerPairs f).getD d.owner.val (0,0):=by
 let pos:=positionWord d.pos
 have hlenFirst : ((List.range 6).map fun i =>
     A156.Frozen.takeChain (os.getD d.owner.val default) i (A156.Frozen.rootSibling d i) (A156.Fts.ownerDepth i)
       ((A156.Frozen.rootWord d).getD i 0)).length=6:=by simp
 have hlenNext : ((List.range 38).map fun i =>
     A156.Frozen.takeChain rs i (A156.Frozen.ringSibling d i) 8
       (A156.Frozen.ringDigit d i)).length=38:=by simp
 have hterm : (play h (ftsTerminal d v)).2 =
     (ts.getD (A156.Frozen.site d 38) default).node:=by
   have h44 : chainNode v ⟨44, by decide⟩ =
       A156.Frozen.opened (ts.getD (A156.Frozen.site d 38) default).one 5 (termDigit1 d):=by
     have hc:=hgetChain 44 (by decide)
     simp only [chainAt,dif_pos (by decide : 44 < 132)] at hc
     rw [hc]
     unfold A156.Frozen.ftsChains
     dsimp only
     rw [List.getD_eq_getElem?_getD,
       List.getElem?_append_right (by rw [List.length_append,hlenFirst,hlenNext]; decide),
       List.length_append,hlenFirst,hlenNext]
     simp only [show 44 - (6 + 38) = 0 by decide, List.getElem?_cons_zero, Option.getD_some,
       termDigits_eq_frozen d]
   have h45 : chainNode v ⟨45, by decide⟩ =
       A156.Frozen.opened (ts.getD (A156.Frozen.site d 38) default).two 5 (termDigit2 d):=by
     have hc:=hgetChain 45 (by decide)
     simp only [chainAt,dif_pos (by decide : 45 < 132)] at hc
     rw [hc]
     unfold A156.Frozen.ftsChains
     dsimp only
     rw [List.getD_eq_getElem?_getD,
       List.getElem?_append_right (by rw [List.length_append,hlenFirst,hlenNext]; decide),
       List.length_append,hlenFirst,hlenNext]
     simp only [show 45 - (6 + 38) = 1 by decide, List.getElem?_cons_succ, List.getElem?_cons_zero,
       Option.getD_some,termDigits_eq_frozen d]
   rw [← ringSite_eq_frozen d 38,hts_38] at h44 h45 ⊢
   have hbot : A156.Frozen.eval h (A156.Frozen.bottom seed pos (ringSite d 38)) =
       let x:=A156.Frozen.eval h (A156.Frozen.privateChain seed pos (ringSite d 38) 1)
       let y:=A156.Frozen.eval h (A156.Frozen.privateChain seed pos (ringSite d 38) 2)
       ⟨project 121 (h (termMergeQ pos (ringSite d 38) x.finish y.finish)),x,y⟩:=by
     unfold A156.Frozen.bottom
     rw [A156.Frozen.eval_bind,A156.Frozen.eval_bind,A156.Frozen.eval_bind,
       A156.Frozen.eval_pure,eval_hash121]
     rfl
   rw [hbot] at h44 h45 ⊢
   have h1 : evalChain h (fun st x=>termChainQ pos (ringSite d 38) 1 st x)
       (termDigit1 d) (5 - termDigit1 d) (chainNode v ⟨44,by decide⟩) =
       (A156.Frozen.eval h (A156.Frozen.privateChain seed pos (ringSite d 38) 1)).finish:=by
     rw [h44]
     simpa only [A156.Frozen.privateChain,A156.Frozen.eval_bind,Nat.zero_add] using
       evalChain_opened_walk h (fun st x=>termChainQ pos (ringSite d 38) 1 st x)
         (fun i x=>A156.Frozen.hash 121 8 0 (A156.Frozen.bg pos 0 0) (ringSite d 38) 1 i [x])
         (fun _ _=>rfl) 5 0 (termDigit1 d) (termDigit1_le d)
         (project 121 (A156.Frozen.eval h
           (A156.Frozen.call (A156.Frozen.terminalPRF seed pos (ringSite d 38) 1)
             (A156.Frozen.terminal_core ..))))
   have h2 : evalChain h (fun st x=>termChainQ pos (ringSite d 38) 2 st x)
       (termDigit2 d) (5 - termDigit2 d) (chainNode v ⟨45,by decide⟩) =
       (A156.Frozen.eval h (A156.Frozen.privateChain seed pos (ringSite d 38) 2)).finish:=by
     rw [h45]
     simpa only [A156.Frozen.privateChain,A156.Frozen.eval_bind,Nat.zero_add] using
       evalChain_opened_walk h (fun st x=>termChainQ pos (ringSite d 38) 2 st x)
         (fun i x=>A156.Frozen.hash 121 8 0 (A156.Frozen.bg pos 0 0) (ringSite d 38) 2 i [x])
         (fun _ _=>rfl) 5 0 (termDigit2 d) (termDigit2_le d)
         (project 121 (A156.Frozen.eval h
           (A156.Frozen.call (A156.Frozen.terminalPRF seed pos (ringSite d 38) 2)
             (A156.Frozen.terminal_core ..))))
   unfold ftsTerminal
   rw [link_result,play_chain_snd]
   change (play h (link (chain (fun st x=>termChainQ pos (ringSite d 38) 2 st x)
       (termDigit2 d) (5 - termDigit2 d) (chainNode v ⟨45,by decide⟩)) fun end2 =>
     step121 (termMergeQ pos (ringSite d 38)
       (evalChain h (fun st x=>termChainQ pos (ringSite d 38) 1 st x)
         (termDigit1 d) (5 - termDigit1 d) (chainNode v ⟨44,by decide⟩)) end2))).2=_
   rw [h1,link_result,play_chain_snd,h2,play_step121]
 have hring : (play h (ftsRing d v 38 (ts.getD (A156.Frozen.site d 38) default).node)).2 =
     rs.ends.getD (A156.Frozen.entry d.owner.val (leaf d)) 0:=by
   have hs38 : A156.Frozen.site d 38 < 2053:=by
     rw [← ringSite_eq_frozen]; exact ringSite_lt d 38
   have hmap_get : (ts.map Terminal.node).getD (A156.Frozen.site d 38) 0 =
       (ts.getD (A156.Frozen.site d 38) default).node:=by
     rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
       List.getElem?_map,List.getElem?_eq_getElem (by omega : A156.Frozen.site d 38 < ts.length)]
     simp only [Option.map_some,Option.getD_some]
   rw [← hmap_get,hrs_eq]
   exact honest_ftsRing_aux h d v 38 (Nat.le_refl _) (ts.map Terminal.node) (fun i hi=>by
     have hc:=hgetChain (6 + i) (by omega)
     rw [hc]
     unfold A156.Frozen.ftsChains
     dsimp only
     rw [List.getD_eq_getElem?_getD,
       List.getElem?_append_left (by rw [List.length_append,hlenFirst,hlenNext]; omega),
       List.getElem?_append_right (by rw [hlenFirst]; omega),
       hlenFirst,Nat.add_sub_cancel_left,
       List.getElem?_map,List.getElem?_range hi,Option.map_some,Option.getD_some,
       ringDigit_eq_frozen d i,← hrs_eq])
 have hsub : (play h (ftsSub d v 6 (rs.ends.getD (A156.Frozen.entry d.owner.val (leaf d)) 0))).2 =
     (A156.Frozen.ownerPairs ⟨ts,rs,os⟩).getD d.owner.val (0,0):=by
   have ho : d.owner.val < owners d.pos:=d.owner.isLt
   have hleaf_lt : leaf d < 64:=(guard_rule d).1
   have hleaf_get : ((List.range 64).map fun j =>
       rs.ends.getD (A156.Frozen.entry d.owner.val j) 0).getD (A156.Frozen.prefixAt d 6) 0 =
       rs.ends.getD (A156.Frozen.entry d.owner.val (leaf d)) 0:=by
     rw [A156.Frozen.prefix_leaf,List.getD_eq_getElem?_getD,List.getElem?_map,
       List.getElem?_range hleaf_lt,Option.map_some,Option.getD_some]
   have hop_get : (A156.Frozen.ownerPairs ⟨ts,rs,os⟩).getD d.owner.val (0,0) =
       ((os.getD d.owner.val default).ends.getD 0 0,(os.getD d.owner.val default).ends.getD 1 0):=by
     unfold A156.Frozen.ownerPairs
     have hidx : d.owner.val < os.length:=by omega
     simp only [List.getD_eq_getElem?_getD,List.getElem?_map,
       List.getElem?_eq_getElem hidx,Option.map_some,Option.getD_some]
   rw [hop_get,hos_own,← hleaf_get]
   exact honest_ftsSub_aux h d v 6 (by decide)
     ((List.range 64).map fun j=>rs.ends.getD (A156.Frozen.entry d.owner.val j) 0) (fun i hi=>by
     have hc:=hgetChain i (by omega)
     rw [hc]
     unfold A156.Frozen.ftsChains
     dsimp only
     rw [List.getD_eq_getElem?_getD,
       List.getElem?_append_left (by rw [List.length_append,hlenFirst,hlenNext]; omega),
       List.getElem?_append_left (by rw [hlenFirst]; omega),
       List.getElem?_map,List.getElem?_range hi,Option.map_some,Option.getD_some,
       ← rootWord_eq_frozen d,← hos_own]
     rfl)
 exact ⟨hterm,hring,hsub⟩
theorem honest_fts_forest (h : World) (seed : Key) (d : Draw) (v : CodecValue)
   (hchains : ∀ i : Fin 46, chainNode v ⟨i.val, by omega⟩ =
     (A156.Frozen.ftsChains d (A156.Frozen.eval h (A156.Frozen.forest seed d.pos))).getD i.val 0) :
   let f:=A156.Frozen.eval h (A156.Frozen.forest seed d.pos)
   let v38:=(f.terminal.getD (A156.Frozen.site d 38) default).node
   let v0:=f.ring.ends.getD (A156.Frozen.entry d.owner.val (leaf d)) 0
   (play h (ftsTerminal d v)).2=v38 ∧
   (play h (ftsRing d v 38 v38)).2=v0 ∧
   (play h (ftsSub d v 6 v0)).2=(A156.Frozen.ownerPairs f).getD d.owner.val (0,0):=by
 have hf : A156.Frozen.eval h (A156.Frozen.forest seed d.pos) =
     let pos:=positionWord d.pos
     let ts:=A156.Frozen.eval h (A156.Frozen.many (A156.Frozen.bottom seed pos) 2053 0)
     let rs := A156.Frozen.eval h
       (A156.Frozen.collect (A156.Frozen.ringLevel pos) 38 (ts.map Terminal.node))
     let os := A156.Frozen.eval h
       (A156.Frozen.many (fun o=>A156.Frozen.collect (A156.Frozen.subLevel pos o) 6
         ((List.range 64).map fun j=>rs.ends.getD (A156.Frozen.entry o j) 0)) (owners d.pos) 0)
     ⟨ts,rs,os⟩:=by
   unfold A156.Frozen.forest
   rw [A156.Frozen.eval_bind,A156.Frozen.eval_bind,A156.Frozen.eval_bind,A156.Frozen.eval_pure]
 dsimp only
 rw [hf] at hchains ⊢
 exact honest_fts_forest_body h seed d v _ _ _
   (eval_many_length h _ 2053 0)
   (eval_many_getD h (A156.Frozen.bottom seed (positionWord d.pos)) 2053 (ringSite d 38)
     (ringSite_lt d 38) default)
   rfl
   (eval_many_length h _ (owners d.pos) 0)
   (eval_many_getD h _ (owners d.pos) d.owner.val d.owner.isLt default)
   (fun i hi=>by
     simp only [chainAt,dif_pos (by omega : i < 132)]
     exact hchains ⟨i,hi⟩)
inductive ValidOwnerVT (h : World) (p : Position) (tops : List Pair) :
   Nat→ Nat→ VT→ Prop where
 | low {i n : Nat} (hn : n < 33) :
     ValidOwnerVT h p tops 0 i
       (.low (project 120 (h (topOwnerQ (positionWord p) i n
         (tops.getD i (0,0)).1 (tops.getD i (0,0)).2))) n)
 | up {k i : Nat} {l r : VT}
     (hl : ValidOwnerVT h p tops k (2 * i) l)
     (hr : ValidOwnerVT h p tops k (2 * i + 1) r)
     (hagree : A156.Frozen.agree (Route156.matched (f1 p) (f3 p) k) l.val r.val=true) :
     ValidOwnerVT h p tops (k + 1) i
       (.up (project 120 (h (topMerkleQ (positionWord p) k i l.val r.val))) l r)
structure ValidOwnerPick (h : World) (p : Position) (tops : List Pair) (pick : Pick) : Prop where
 left : ValidOwnerVT h p tops (uLog p - 1) 0 pick.1
 right : ValidOwnerVT h p tops (uLog p - 1) 1 pick.2
 topAgree : A156.Frozen.agree (Route156.matched (f1 p) (f3 p) (uLog p - 1))
  pick.1.val pick.2.val=true
theorem validOwnerVT_lt {h : World} {p : Position} {tops : List Pair} {k i : Nat} {t : VT}
    (ht : ValidOwnerVT h p tops k i t) : t.val.toNat < 150 * 2 ^ 120:=by
  cases ht with
  | low _=>exact project_lt 120 (by decide) _
  | up _ _ _=>exact project_lt 120 (by decide) _
def HonestFtsPack (d : Draw) (f : Forest) (pick : Pick) (v : CodecValue) : Prop :=
 let opening:=A156.Frozen.openPair pick (A156.Frozen.route (A156.Frozen.ownerLog d.pos) d.owner.val)
 (∀ i : Fin 46,chainNode v ⟨i.val,by omega⟩=(A156.Frozen.ftsChains d f).getD i.val 0) ∧
 v.nonces.n4.val=opening.2 ∧
 (∀ k (hk : k < uLog d.pos),
  let sib:=opening.1.getD k 0
  let b:=Route156.matched (f1 d.pos) (f3 d.pos) k
  let s:=Route156.sent (f1 d.pos) (f3 d.pos) k
  let off:=R1R2.Wire.offset (Route156.sent (f1 d.pos) (f3 d.pos)) k
  (v.matched ⟨k,by have:=uLog_bounds d.pos; omega⟩).val=sib.toNat / 2 ^ 120 ∧
  (v.stream.extractLsb' off s).toNat = sib.toNat % 2 ^ 120 / 2 ^ b)
private theorem sibAt_reconstruct_eq (p : Position) (v : CodecValue) {k : Nat}
    (hk : k < 36) (cur sib : Node)
    (hsibLt : sib.toNat < 150 * 2 ^ 120)
    (hagree : A156.Frozen.agree (Route156.matched (f1 p) (f3 p) k) cur sib=true)
    (hhi : (v.matched ⟨k,hk⟩).val=sib.toNat / 2 ^ 120)
    (hmid : (v.stream.extractLsb'
        (R1R2.Wire.offset (Route156.sent (f1 p) (f3 p)) k)
        (Route156.sent (f1 p) (f3 p) k)).toNat =
      sib.toNat % 2 ^ 120 / 2 ^ (Route156.matched (f1 p) (f3 p) k)) :
    sibAt p v k cur=sib:=by
  have hb : Route156.matched (f1 p) (f3 p) k ≤ 9:=(Route156.shape (f1 p) (f3 p)).2.2 ⟨k,hk⟩
  have hmod : cur.toNat % 2 ^ Route156.matched (f1 p) (f3 p) k =
      sib.toNat % 2 ^ Route156.matched (f1 p) (f3 p) k:=by
    unfold A156.Frozen.agree at hagree
    exact beq_iff_eq.mp hagree
  apply BitVec.eq_of_toNat_eq
  unfold sibAt Route156.reconstruct
  simp only [matchedHigh,dif_pos hk,hhi,hmid,hmod,BitVec.toNat_ofNat]
  have hpow : 2 ^ Route156.matched (f1 p) (f3 p) k ∣ 2 ^ 120 :=
    Nat.pow_dvd_pow 2 (by omega)
  have hmod2 : sib.toNat % 2 ^ Route156.matched (f1 p) (f3 p) k =
      (sib.toNat % 2 ^ 120) % 2 ^ Route156.matched (f1 p) (f3 p) k :=
    (Nat.mod_mod_of_dvd sib.toNat hpow).symm
  have hlow : sib.toNat % 2 ^ 120 / 2 ^ Route156.matched (f1 p) (f3 p) k *
        2 ^ Route156.matched (f1 p) (f3 p) k +
      sib.toNat % 2 ^ Route156.matched (f1 p) (f3 p) k=sib.toNat % 2 ^ 120:=by
    rw [hmod2,Nat.mul_comm]
    exact Nat.div_add_mod (sib.toNat % 2 ^ 120) (2 ^ Route156.matched (f1 p) (f3 p) k)
  have hfull : sib.toNat / 2 ^ 120 * 2 ^ 120 +
      (sib.toNat % 2 ^ 120 / 2 ^ Route156.matched (f1 p) (f3 p) k *
        2 ^ Route156.matched (f1 p) (f3 p) k +
      sib.toNat % 2 ^ Route156.matched (f1 p) (f3 p) k)=sib.toNat:=by
    rw [hlow,Nat.mul_comm]
    exact Nat.div_add_mod sib.toNat (2 ^ 120)
  have hsum : sib.toNat / 2 ^ 120 * 2 ^ 120 +
      sib.toNat % 2 ^ 120 / 2 ^ Route156.matched (f1 p) (f3 p) k *
        2 ^ Route156.matched (f1 p) (f3 p) k +
      sib.toNat % 2 ^ Route156.matched (f1 p) (f3 p) k=sib.toNat:=by
    rw [Nat.add_assoc]
    exact hfull
  rw [hsum,Nat.mod_eq_of_lt (Nat.lt_trans hsibLt (by decide +kernel : 150 * 2 ^ 120 < 2 ^ 129))]
private theorem route_succ (k o : Nat) :
  A156.Frozen.route (k + 1) o=o.testBit k :: A156.Frozen.route k o:=by
 unfold A156.Frozen.route
 rw [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,
  List.map_cons]
private theorem route_mod (k o : Nat) :
  A156.Frozen.route k (o % 2 ^ k)=A156.Frozen.route k o:=by
 unfold A156.Frozen.route
 apply List.map_congr_left
 intro j hj
 have hlt : j < k:=List.mem_range.mp (List.mem_reverse.mp hj)
 rw [Nat.testBit_mod_two_pow,decide_eq_true hlt,Bool.true_and]
private theorem ftsClimb_add (h : World) (d : Draw) (v : CodecValue)
  (a b k idx : Nat) (cur : Node) :
  (play h (ftsClimb d v (a + b) k idx cur)).2 =
   (play h (ftsClimb d v b (k + a) (idx / 2 ^ a)
    (play h (ftsClimb d v a k idx cur)).2)).2:=by
 induction a generalizing k idx cur with
 | zero =>
  rw [Nat.zero_add,Nat.add_zero,Nat.pow_zero,Nat.div_one]
  conv=>rhs; arg 1; arg 2; arg 6; arg 1; arg 2; rw [ftsClimb]
  rw [done_result]
 | succ a ih =>
  rw [Nat.succ_add]
  conv=>lhs; arg 1; arg 2; rw [ftsClimb]
  rw [link_result]
  conv=>rhs; arg 1; arg 2; arg 6; arg 1; arg 2; rw [ftsClimb]
  rw [link_result]
  have hrec:=ih (k + 1) (idx / 2)
   (play h (step120 (topMerkleQ (positionWord d.pos) k (idx / 2)
    (orient (idx % 2) cur (sibAt d.pos v k cur)).1
    (orient (idx % 2) cur (sibAt d.pos v k cur)).2))).2
  have hdiv : idx / 2 / 2 ^ a=idx / 2 ^ (a + 1):=by
   rw [Nat.div_div_eq_div_mul,Nat.pow_succ']
  have hka : k + 1 + a=k + (a + 1):=by omega
  rw [hdiv,hka] at hrec
  exact hrec
private theorem agree_symm {b : Nat} {x y : Node}
    (h : A156.Frozen.agree b x y=true) : A156.Frozen.agree b y x=true:=by
  unfold A156.Frozen.agree at h ⊢
  exact beq_iff_eq.mpr (beq_iff_eq.mp h).symm
private theorem vt_path_climb (h : World) (d : Draw) (v : CodecValue) (tops : List Pair) :
   ∀ k idx t,ValidOwnerVT h d.pos tops k idx t→
   ∀ o < 2 ^ k,
     let fullIdx:=idx * 2 ^ k + o
     let res:=t.path (A156.Frozen.route k o)
     res.1.length=k ∧
     res.2 < 33 ∧
     (∀ j < k,(res.1.getD j 0).toNat < 150 * 2 ^ 120) ∧
     ((hku : k ≤ uLog d.pos - 1)→
       (∀ j (hj : j < k),
         let sib:=res.1.getD j 0
         let b:=Route156.matched (f1 d.pos) (f3 d.pos) j
         let s:=Route156.sent (f1 d.pos) (f3 d.pos) j
         let off:=R1R2.Wire.offset (Route156.sent (f1 d.pos) (f3 d.pos)) j
         (v.matched ⟨j,by have:=uLog_bounds d.pos; omega⟩).val=sib.toNat / 2 ^ 120 ∧
         (v.stream.extractLsb' off s).toNat = sib.toNat % 2 ^ 120 / 2 ^ b) →
       let pr0:=tops.getD fullIdx (0,0)
       let ownerRoot := project 120
         (h (topOwnerQ (positionWord d.pos) fullIdx res.2 pr0.1 pr0.2))
       (play h (ftsClimb d v k 0 fullIdx ownerRoot)).2=t.val):=by
 intro k idx t ht
 induction ht with
 | @low i n hn =>
   intro o ho
   have ho0 : o=0:=by simp at ho; omega
   subst ho0
   refine ⟨rfl,hn,fun j hj=>by omega,?_⟩
   intro _ _
   simp [ftsClimb,play,VT.path,VT.val]
 | @up k i l r hl hr hagree ihl ihr =>
   intro o ho
   have hpow : 2 ^ (k + 1)=2 * 2 ^ k:=by rw [Nat.pow_succ']
   let o' := o % 2 ^ k
   have ho' : o' < 2 ^ k := Nat.mod_lt o (Nat.pow_pos (by decide))
   have hbit_eq : o.testBit k=decide (o / 2 ^ k % 2=1):=by
     rw [Nat.testBit,Nat.shiftRight_eq_div_pow]
     cases hq : o / 2 ^ k % 2 with
     | zero=>simp [hq]
     | succ m =>
       have hm : m=0:=by omega
       subst hm
       simp [hq]
   have hq_lt : o / 2 ^ k < 2:=by
     rw [hpow] at ho
     exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ho)
   have hq_mod : o / 2 ^ k % 2=o / 2 ^ k:=Nat.mod_eq_of_lt hq_lt
   have hdecomp : o = (o / 2 ^ k) * 2 ^ k + o' := by
     have:=Nat.div_add_mod o (2 ^ k)
     rw [Nat.mul_comm] at this
     exact this.symm
   have hpath : (VT.up (project 120 (h (topMerkleQ (positionWord d.pos) k i l.val r.val))) l r).path
       (A156.Frozen.route (k + 1) o) =
       let b:=o.testBit k
       let rest:=(if b then r else l).path (A156.Frozen.route k o')
       (rest.1 ++ [(if b then l else r).val],rest.2):=by
     rw [route_succ,VT.path,route_mod]
   cases hb : o.testBit k with
   | false =>
     have hq0 : o / 2 ^ k=0:=by
       rw [hbit_eq] at hb
       have : o / 2 ^ k % 2 ≠ 1:=by simpa using hb
       omega
     have hfull : i * 2 ^ (k + 1) + o = (2 * i) * 2 ^ k + o' := by
       rw [hdecomp,hq0,Nat.zero_mul,Nat.zero_add,hpow,
         show i * (2 * 2 ^ k)=(2 * i) * 2 ^ k by rw [Nat.mul_comm 2 i,Nat.mul_assoc]]
     have hrec := ihl o' ho'
     rw [hpath,hb]
     simp only [Bool.false_eq_true,ite_false]
     refine ⟨by rw [List.length_append,List.length_singleton,hrec.1],hrec.2.1,?_,?_⟩
     · intro j hj
       by_cases hjk : j < k
       · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
         exact hrec.2.2.1 j hjk
       · have heq : j = k := by omega
         subst heq
         rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
           hrec.1,Nat.sub_self]
         exact validOwnerVT_lt hr
     · intro hku hpack
       have hstepk : (play h (ftsClimb d v k 0 ((2 * i) * 2 ^ k + o')
           (project 120 (h (topOwnerQ (positionWord d.pos) ((2 * i) * 2 ^ k + o')
             (l.path (A156.Frozen.route k o')).2
             (tops.getD ((2 * i) * 2 ^ k + o') (0,0)).1
             (tops.getD ((2 * i) * 2 ^ k + o') (0,0)).2))))).2=l.val:=by
         apply hrec.2.2.2 (by omega)
         intro j hj
         have hpj:=hpack j (by omega)
         have hget : ((l.path (A156.Frozen.route k o')).1 ++ [r.val]).getD j 0 =
             (l.path (A156.Frozen.route k o')).1.getD j 0:=by
           rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
             List.getElem?_append_left (by omega)]
         simpa only [hget] using hpj
       have hpackK:=hpack k (Nat.lt_succ_self k)
       have hgetK : ((l.path (A156.Frozen.route k o')).1 ++ [r.val]).getD k 0=r.val:=by
         rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
           hrec.1,Nat.sub_self]
         rfl
       rw [hgetK] at hpackK
       rw [hfull,ftsClimb_add h d v k 1 0 _ _,hstepk,Nat.zero_add]
       have hidxDiv : ((2 * i) * 2 ^ k + o') / 2 ^ k=2 * i:=by
         rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
           Nat.div_eq_of_lt ho',Nat.zero_add]
       rw [hidxDiv]
       have hsibEq : sibAt d.pos v k l.val=r.val :=
         sibAt_reconstruct_eq d.pos v (by have := uLog_bounds d.pos; omega) l.val r.val
           (validOwnerVT_lt hr) hagree hpackK.1 hpackK.2
       conv=>lhs; arg 1; arg 2; rw [ftsClimb]
       rw [link_result, play_step120, hsibEq, show 2 * i % 2 = 0 by omega, orient_zero,
         show 2 * i / 2=i by omega]
       conv=>lhs; arg 1; arg 2; rw [ftsClimb]
       rw [done_result]
       rfl
   | true =>
     have hq1 : o / 2 ^ k=1:=by
       rw [hbit_eq] at hb
       have : o / 2 ^ k % 2=1:=by simpa using hb
       omega
     have hfull : i * 2 ^ (k + 1) + o = (2 * i + 1) * 2 ^ k + o' := by
       rw [hdecomp,hq1,Nat.one_mul,hpow,Nat.add_mul,Nat.one_mul,
         show i * (2 * 2 ^ k)=(2 * i) * 2 ^ k by rw [Nat.mul_comm 2 i,Nat.mul_assoc],
         Nat.add_assoc]
     have hrec := ihr o' ho'
     rw [hpath,hb]
     simp only [ite_true]
     refine ⟨by rw [List.length_append,List.length_singleton,hrec.1],hrec.2.1,?_,?_⟩
     · intro j hj
       by_cases hjk : j < k
       · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
         exact hrec.2.2.1 j hjk
       · have heq : j = k := by omega
         subst heq
         rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
           hrec.1,Nat.sub_self]
         exact validOwnerVT_lt hl
     · intro hku hpack
       have hstepk : (play h (ftsClimb d v k 0 ((2 * i + 1) * 2 ^ k + o')
           (project 120 (h (topOwnerQ (positionWord d.pos) ((2 * i + 1) * 2 ^ k + o')
             (r.path (A156.Frozen.route k o')).2
             (tops.getD ((2 * i + 1) * 2 ^ k + o') (0,0)).1
             (tops.getD ((2 * i + 1) * 2 ^ k + o') (0,0)).2))))).2=r.val:=by
         apply hrec.2.2.2 (by omega)
         intro j hj
         have hpj:=hpack j (by omega)
         have hget : ((r.path (A156.Frozen.route k o')).1 ++ [l.val]).getD j 0 =
             (r.path (A156.Frozen.route k o')).1.getD j 0:=by
           rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
             List.getElem?_append_left (by omega)]
         simpa only [hget] using hpj
       have hpackK:=hpack k (Nat.lt_succ_self k)
       have hgetK : ((r.path (A156.Frozen.route k o')).1 ++ [l.val]).getD k 0=l.val:=by
         rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
           hrec.1,Nat.sub_self]
         rfl
       rw [hgetK] at hpackK
       rw [hfull,ftsClimb_add h d v k 1 0 _ _,hstepk,Nat.zero_add]
       have hidxDiv : ((2 * i + 1) * 2 ^ k + o') / 2 ^ k=2 * i + 1:=by
         rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
           Nat.div_eq_of_lt ho',Nat.zero_add]
       rw [hidxDiv]
       have hsibEq : sibAt d.pos v k r.val=l.val :=
         sibAt_reconstruct_eq d.pos v (by have := uLog_bounds d.pos; omega) r.val l.val
           (validOwnerVT_lt hl) (agree_symm hagree) hpackK.1 hpackK.2
       conv=>lhs; arg 1; arg 2; rw [ftsClimb]
       rw [link_result, play_step120, hsibEq, show (2 * i + 1) % 2 = 1 by omega, orient_one,
         show (2 * i + 1) / 2=i by omega]
       conv=>lhs; arg 1; arg 2; rw [ftsClimb]
       rw [done_result]
       rfl
theorem honest_fts_reconstruct (h : World) (seed : Key) (d : Draw)
   (pick : Pick) (v : CodecValue)
   (hpick : ValidOwnerPick h d.pos
     (A156.Frozen.ownerPairs (A156.Frozen.eval h (A156.Frozen.forest seed d.pos))) pick)
   (hpack : HonestFtsPack d (A156.Frozen.eval h (A156.Frozen.forest seed d.pos)) pick v) :
   (play h (fts d v)).2=A156.Frozen.nodes pick:=by
 let f:=A156.Frozen.eval h (A156.Frozen.forest seed d.pos)
 let tops:=A156.Frozen.ownerPairs f
 have hforest:=honest_fts_forest h seed d v hpack.1
 have hu:=uLog_bounds d.pos
 let kTop:=uLog d.pos - 1
 have huEq : uLog d.pos=kTop + 1:=by omega
 have hoLt : d.owner.val < 2 ^ (kTop + 1):=by
   have ho : d.owner.val < owners d.pos:=d.owner.isLt
   have h2:=two_pow_uLog d.pos
   rw [huEq] at h2
   omega
 have hpow : 2 ^ (kTop + 1)=2 * 2 ^ kTop:=by rw [Nat.pow_succ']
 let o' := d.owner.val % 2 ^ kTop
 have ho' : o' < 2 ^ kTop := Nat.mod_lt _ (Nat.pow_pos (by decide))
 have hbit_eq : d.owner.val.testBit kTop=decide (d.owner.val / 2 ^ kTop % 2=1):=by
   rw [Nat.testBit,Nat.shiftRight_eq_div_pow]
   cases hq : d.owner.val / 2 ^ kTop % 2 with
   | zero=>simp [hq]
   | succ m =>
     have hm : m=0:=by omega
     subst hm
     simp [hq]
 have hqLt : d.owner.val / 2 ^ kTop < 2:=by
   rw [hpow] at hoLt
   exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hoLt)
 have hqMod : d.owner.val / 2 ^ kTop % 2=d.owner.val / 2 ^ kTop:=Nat.mod_eq_of_lt hqLt
 have hdecomp : d.owner.val = (d.owner.val / 2 ^ kTop) * 2 ^ kTop + o' := by
   have:=Nat.div_add_mod d.owner.val (2 ^ kTop)
   rw [Nat.mul_comm] at this
   exact this.symm
 have hopen : A156.Frozen.openPair pick
     (A156.Frozen.route (A156.Frozen.ownerLog d.pos) d.owner.val) =
     let b:=d.owner.val.testBit kTop
     let rest:=(if b then pick.2 else pick.1).path (A156.Frozen.route kTop o')
     (rest.1 ++ [(if b then pick.1 else pick.2).val],rest.2):=by
   rw [← uLog_eq_frozen_ownerLog d.pos,huEq,route_succ,A156.Frozen.openPair,route_mod]
 unfold fts
 rw [link_result,hforest.1,link_result,hforest.2.1,link_result,hforest.2.2,
   link_result,play_step120,link_result,done_result]
 cases hb : d.owner.val.testBit kTop with
 | false =>
   have hq0 : d.owner.val / 2 ^ kTop=0:=by
     rw [hbit_eq] at hb
     have : d.owner.val / 2 ^ kTop % 2 ≠ 1:=by simpa using hb
     omega
   have hoEq : d.owner.val = 0 * 2 ^ kTop + o' := by
     rw [hdecomp,hq0]
   have hvt := vt_path_climb h d v tops kTop 0 pick.1 hpick.left o' ho'
   have hn4 : v.nonces.n4.val=(pick.1.path (A156.Frozen.route kTop o')).2:=by
     have:=hpack.2.1
     rw [hopen,hb] at this
     exact this
   have hclimb : (play h (ftsClimb d v kTop 0 d.owner.val
       (project 120 (h (topOwnerQ (positionWord d.pos) d.owner.val v.nonces.n4.val
         (tops.getD d.owner.val (0,0)).1 (tops.getD d.owner.val (0,0)).2))))).2 =
       pick.1.val:=by
     rw [hn4,hoEq]
     apply hvt.2.2.2 (Nat.le_refl _)
     intro j hj
     have hpj:=hpack.2.2 j (by omega)
     rw [hopen,hb] at hpj
     have hget : ((pick.1.path (A156.Frozen.route kTop o')).1 ++ [pick.2.val]).getD j 0 =
         (pick.1.path (A156.Frozen.route kTop o')).1.getD j 0:=by
       rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
         List.getElem?_append_left (by omega)]
     simpa only [Bool.false_eq_true,ite_false,hget] using hpj
   have hpTop:=hpack.2.2 kTop (by omega)
   rw [hopen,hb] at hpTop
   have hgetTop : ((pick.1.path (A156.Frozen.route kTop o')).1 ++ [pick.2.val]).getD kTop 0 =
       pick.2.val:=by
     rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),hvt.1,Nat.sub_self]
     rfl
   simp only [Bool.false_eq_true,ite_false,hgetTop] at hpTop
   have hsibTop : sibAt d.pos v kTop pick.1.val=pick.2.val :=
     sibAt_reconstruct_eq d.pos v (by omega) pick.1.val pick.2.val
       (validOwnerVT_lt hpick.right) hpick.topAgree hpTop.1 hpTop.2
   rw [hclimb,hsibTop,hq0]
   rfl
 | true =>
   have hq1 : d.owner.val / 2 ^ kTop=1:=by
     rw [hbit_eq] at hb
     have : d.owner.val / 2 ^ kTop % 2=1:=by simpa using hb
     omega
   have hoEq : d.owner.val = 1 * 2 ^ kTop + o' := by
     rw [hdecomp,hq1]
   have hvt := vt_path_climb h d v tops kTop 1 pick.2 hpick.right o' ho'
   have hn4 : v.nonces.n4.val=(pick.2.path (A156.Frozen.route kTop o')).2:=by
     have:=hpack.2.1
     rw [hopen,hb] at this
     exact this
   have hclimb : (play h (ftsClimb d v kTop 0 d.owner.val
       (project 120 (h (topOwnerQ (positionWord d.pos) d.owner.val v.nonces.n4.val
         (tops.getD d.owner.val (0,0)).1 (tops.getD d.owner.val (0,0)).2))))).2 =
       pick.2.val:=by
     rw [hn4,hoEq]
     apply hvt.2.2.2 (Nat.le_refl _)
     intro j hj
     have hpj:=hpack.2.2 j (by omega)
     rw [hopen,hb] at hpj
     have hget : ((pick.2.path (A156.Frozen.route kTop o')).1 ++ [pick.1.val]).getD j 0 =
         (pick.2.path (A156.Frozen.route kTop o')).1.getD j 0:=by
       rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
         List.getElem?_append_left (by omega)]
     simpa only [ite_true,hget] using hpj
   have hpTop:=hpack.2.2 kTop (by omega)
   rw [hopen,hb] at hpTop
   have hgetTop : ((pick.2.path (A156.Frozen.route kTop o')).1 ++ [pick.1.val]).getD kTop 0 =
       pick.1.val:=by
     rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),hvt.1,Nat.sub_self]
     rfl
   simp only [ite_true,hgetTop] at hpTop
   have hsibTop : sibAt d.pos v kTop pick.2.val=pick.1.val :=
     sibAt_reconstruct_eq d.pos v (by omega) pick.2.val pick.1.val
       (validOwnerVT_lt hpick.left) (agree_symm hpick.topAgree) hpTop.1 hpTop.2
   rw [hclimb,hsibTop,hq1]
   rfl
end A156.Fts
end
section
namespace A156.Fts
open A156.Flow A156.Sampling A156.Window
open A156.Frozen (CoreJob History Terminal Levels Forest)
theorem node_zero_lt121 : (0 : Node).toNat < 150 * 2 ^ 121:=by
 decide +kernel
private theorem eval_many_getD' {α : Type} [Inhabited α] (h : World) (f : Nat → CoreJob α)
    (n k : Nat) (hk : k < n) (dflt : α) :
    (A156.Frozen.eval h (A156.Frozen.many f n 0)).getD k dflt=A156.Frozen.eval h (f k):=by
  rw [A156.Frozen.eval_many,List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getElem?_range' hk, Option.map_some, Option.getD_some]
  simp
private theorem eval_many_length' {α : Type} (h : World) (f : Nat → CoreJob α) (n i : Nat) :
    (A156.Frozen.eval h (A156.Frozen.many f n i)).length=n:=by
  rw [A156.Frozen.eval_many,List.length_map,List.length_range']
private theorem eval_many_getD_eq {α : Type} [Inhabited α] (h : World) (f : Nat→ CoreJob α)
    (n j : Nat) (dflt : α) :
    (A156.Frozen.eval h (A156.Frozen.many f n 0)).getD j dflt =
      if j < n then A156.Frozen.eval h (f j) else dflt:=by
  by_cases hj : j < n
  · rw [if_pos hj, eval_many_getD' h f n j hj dflt]
  · have hlen := eval_many_length' h f n 0
    rw [if_neg hj,List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega),Option.getD_none]
private theorem nil_getD_lt121 (m : Nat) : (([] : List Node).getD m 0).toNat < 150 * 2 ^ 121:=by
 rw [List.getD_eq_getElem?_getD,List.getElem?_nil,Option.getD_none]
 exact node_zero_lt121
theorem walk_all_lt121 (h : World) (mk : Nat→ Node→ Query)
   (step : Nat→ Node→ CoreJob Node)
   (hstep : ∀ s x,A156.Frozen.eval h (step s x)=project 121 (h (mk s x)))
   (n i : Nat) (init : Node) (hinit : init.toNat < 150 * 2 ^ 121) :
   let hist:=A156.Frozen.eval h (A156.Frozen.walk step n i init)
   hist.finish.toNat < 150 * 2 ^ 121 ∧
   (∀ m,(hist.values.getD m 0).toNat < 150 * 2 ^ 121):=by
 have hs:=walk_hash121_spec h mk step hstep n i init
 dsimp only at hs ⊢
 have hvals : ∀ m,((A156.Frozen.eval h (A156.Frozen.walk step n i init)).values.getD m 0).toNat <
     150 * 2 ^ 121:=by
   intro m
   by_cases hm : m ≤ n
   · exact hs.2.2.2 hinit m hm
   · have hge : (A156.Frozen.eval h (A156.Frozen.walk step n i init)).values.length ≤ m:=by
       omega
     rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none hge,Option.getD_none]
     exact node_zero_lt121
 have hfin : (A156.Frozen.eval h (A156.Frozen.walk step n i init)).finish =
     (A156.Frozen.eval h (A156.Frozen.walk step n i init)).values.getD n 0:=by
   rw [hs.1,hs.2.2.1 n (Nat.le_refl n)]
 exact ⟨hfin ▸ hvals n,hvals⟩
theorem privateChain_lt121 (h : World) (seed : Key) (pos j a : Nat) :
  let hist:=A156.Frozen.eval h (A156.Frozen.privateChain seed pos j a)
  hist.finish.toNat < 150 * 2 ^ 121 ∧
  (∀ m,(hist.values.getD m 0).toNat < 150 * 2 ^ 121):=by
 unfold A156.Frozen.privateChain
 rw [A156.Frozen.eval_bind]
 exact walk_all_lt121 h (fun i x=>termChainQ pos j a i x)
  (fun i x=>A156.Frozen.hash 121 8 0 (A156.Frozen.bg pos 0 0) j a i [x])
  (fun _ _=>rfl) 5 0 _ (project_lt 121 (Nat.le_refl _) _)
theorem bottom_lt121 (h : World) (seed : Key) (pos j : Nat) :
  let t:=A156.Frozen.eval h (A156.Frozen.bottom seed pos j)
  t.node.toNat < 150 * 2 ^ 121 ∧
  (∀ m,(t.one.values.getD m 0).toNat < 150 * 2 ^ 121) ∧
  (∀ m,(t.two.values.getD m 0).toNat < 150 * 2 ^ 121):=by
 unfold A156.Frozen.bottom
 rw [A156.Frozen.eval_bind,A156.Frozen.eval_bind,A156.Frozen.eval_bind,
  A156.Frozen.eval_pure,eval_hash121]
 exact ⟨project_lt 121 (Nat.le_refl _) _,
  (privateChain_lt121 h seed pos j 1).2,
  (privateChain_lt121 h seed pos j 2).2⟩
theorem ringLevel_lt121 (h : World) (pos i : Nat) (xs : List Node)
   (hxs : ∀ j,(xs.getD j 0).toNat < 150 * 2 ^ 121) :
   let z:=A156.Frozen.eval h (A156.Frozen.ringLevel pos i xs)
   (∀ j,(z.1.getD j 0).toNat < 150 * 2 ^ 121) ∧
   (∀ j m,((z.2.getD j default).values.getD m 0).toNat < 150 * 2 ^ 121):=by
 unfold A156.Frozen.ringLevel
 rw [A156.Frozen.eval_bind,A156.Frozen.eval_bind,A156.Frozen.eval_pure]
 dsimp only
 refine ⟨?_,?_⟩
 · intro j
   rw [eval_many_getD_eq]
   split
   · rw [eval_hash121]
     exact project_lt 121 (Nat.le_refl _) _
   · exact node_zero_lt121
 · intro j m
   rw [eval_many_getD_eq]
   split
   · exact (walk_all_lt121 h (fun s x=>ringChainQ pos i j s x)
       (fun s x=>A156.Frozen.hash 121 6 0 (A156.Frozen.bg pos i 0) j 0 s [x])
       (fun _ _=>rfl) 8 0 (xs.getD j 0) (hxs j)).2 m
   · exact nil_getD_lt121 m
theorem subLevel_lt121 (h : World) (pos o i : Nat) (xs : List Node)
   (hxs : ∀ j,(xs.getD j 0).toNat < 150 * 2 ^ 121) :
   let z:=A156.Frozen.eval h (A156.Frozen.subLevel pos o i xs)
   (∀ j,(z.1.getD j 0).toNat < 150 * 2 ^ 121) ∧
   (∀ j m,((z.2.getD j default).values.getD m 0).toNat < 150 * 2 ^ 121):=by
 have hpaths : ∀ j,
     let p := (A156.Frozen.eval h (A156.Frozen.many (fun j => A156.Frozen.walk
       (fun s x=>A156.Frozen.hash 121 4 i (A156.Frozen.bg pos 0 o) j 0 s [x])
       (A156.Fts.ownerDepth i) 0 (xs.getD j 0)) (2 ^ (i + 1)) 0)).getD j default
     p.finish.toNat < 150 * 2 ^ 121 ∧
     (∀ m,(p.values.getD m 0).toNat < 150 * 2 ^ 121):=by
   intro j
   dsimp only
   rw [eval_many_getD_eq]
   split
   · exact walk_all_lt121 h (fun s x=>subChainQ pos o i j s x)
       (fun s x=>A156.Frozen.hash 121 4 i (A156.Frozen.bg pos 0 o) j 0 s [x])
       (fun _ _=>rfl) (A156.Fts.ownerDepth i) 0 (xs.getD j 0) (hxs j)
   · exact ⟨node_zero_lt121,nil_getD_lt121⟩
 unfold A156.Frozen.subLevel
 rw [A156.Frozen.eval_bind,A156.Frozen.eval_bind,A156.Frozen.eval_pure]
 dsimp only
 refine ⟨?_,fun j m=>(hpaths j).2 m⟩
 intro j
 split
 · rw [A156.Frozen.eval_pure]
   by_cases hj : j < (A156.Frozen.eval h (A156.Frozen.many (fun j=>A156.Frozen.walk
       (fun s x=>A156.Frozen.hash 121 4 i (A156.Frozen.bg pos 0 o) j 0 s [x])
       (A156.Fts.ownerDepth i) 0 (xs.getD j 0)) (2 ^ (i + 1)) 0)).length
   · rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj,
       Option.map_some,Option.getD_some]
     have hp:=(hpaths j).1
     rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some] at hp
     exact hp
   · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (by omega),
       Option.map_none,Option.getD_none]
     exact node_zero_lt121
 · rw [eval_many_getD_eq]
   split
   · rw [eval_hash121]
     exact project_lt 121 (Nat.le_refl _) _
   · exact node_zero_lt121
theorem collect_lt121 (h : World)
   (level : Nat→ List Node→ CoreJob (List Node × List History))
   (hstep : ∀ i xs,(∀ j,(xs.getD j 0).toNat < 150 * 2 ^ 121)→
     let z:=A156.Frozen.eval h (level i xs)
     (∀ j,(z.1.getD j 0).toNat < 150 * 2 ^ 121) ∧
     (∀ j m,((z.2.getD j default).values.getD m 0).toNat < 150 * 2 ^ 121))
   (n : Nat) (xs : List Node)
   (hxs : ∀ j,(xs.getD j 0).toNat < 150 * 2 ^ 121) :
   let r:=A156.Frozen.eval h (A156.Frozen.collect level n xs)
   (∀ j,(r.ends.getD j 0).toNat < 150 * 2 ^ 121) ∧
   (∀ i j m,(((r.steps.getD i []).getD j default).values.getD m 0).toNat < 150 * 2 ^ 121):=by
 induction n generalizing xs with
 | zero =>
   refine ⟨hxs,fun i j m => ?_⟩
   have h1 : ([] : List (List History)).getD i []=[]:=by
     rw [List.getD_eq_getElem?_getD,List.getElem?_nil,Option.getD_none]
   have h2 : ([] : List History).getD j default=default:=by
     rw [List.getD_eq_getElem?_getD,List.getElem?_nil,Option.getD_none]
   change (((([] : List (List History)).getD i []).getD j default).values.getD m 0).toNat <
     150 * 2 ^ 121
   rw [h1,h2]
   exact nil_getD_lt121 m
 | succ n ih =>
   have hz:=hstep n xs hxs
   have hr:=ih (A156.Frozen.eval h (level n xs)).1 hz.1
   have hfull : A156.Frozen.eval h (A156.Frozen.collect level (n + 1) xs) =
       let z:=A156.Frozen.eval h (level n xs)
       let r:=A156.Frozen.eval h (A156.Frozen.collect level n z.1)
       ⟨r.ends,r.steps ++ [z.2]⟩:=by
     simp only [A156.Frozen.collect,A156.Frozen.eval_bind,A156.Frozen.eval_pure]
   rw [hfull]
   dsimp only at hz hr ⊢
   refine ⟨hr.1,fun i j m => ?_⟩
   generalize A156.Frozen.eval h (A156.Frozen.collect level n (A156.Frozen.eval h (level n xs)).1)=r at hr ⊢
   by_cases hlt : i < r.steps.length
   · have hget : (r.steps ++ [(A156.Frozen.eval h (level n xs)).2]).getD i []=r.steps.getD i []:=by
       rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_left hlt]
     rw [hget]
     exact hr.2 i j m
   · by_cases heq : i=r.steps.length
     · subst heq
       have hget : (r.steps ++ [(A156.Frozen.eval h (level n xs)).2]).getD r.steps.length [] =
           (A156.Frozen.eval h (level n xs)).2:=by
         rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_refl _),
           Nat.sub_self,List.getElem?_cons_zero,Option.getD_some]
       rw [hget]
       exact hz.2 j m
     · have hgt : (r.steps ++ [(A156.Frozen.eval h (level n xs)).2]).length ≤ i:=by
         rw [List.length_append,List.length_singleton]
         omega
       have hget : (r.steps ++ [(A156.Frozen.eval h (level n xs)).2]).getD i []=[]:=by
         rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none hgt,Option.getD_none]
       have h2 : ([] : List History).getD j default=default:=by
         rw [List.getD_eq_getElem?_getD,List.getElem?_nil,Option.getD_none]
       rw [hget,h2]
       exact nil_getD_lt121 m
private theorem forest_bounds_body (h : World) (p : Position)
   (ts : List Terminal) (rs : Levels) (os : List Levels)
   (hts : ∀ j,(ts.getD j default).node.toNat < 150 * 2 ^ 121 ∧
     (∀ m,((ts.getD j default).one.values.getD m 0).toNat < 150 * 2 ^ 121) ∧
     (∀ m,((ts.getD j default).two.values.getD m 0).toNat < 150 * 2 ^ 121))
   (hrs_eq : rs=A156.Frozen.eval h
     (A156.Frozen.collect (A156.Frozen.ringLevel (positionWord p)) 38 (ts.map Terminal.node)))
   (hos_eq : os=A156.Frozen.eval h
     (A156.Frozen.many (fun o=>A156.Frozen.collect
       (A156.Frozen.subLevel (positionWord p) o) 6
       ((List.range 64).map fun j=>rs.ends.getD (A156.Frozen.entry o j) 0)) (owners p) 0)) :
   let f : Forest:=⟨ts,rs,os⟩
   (∀ j,(f.terminal.getD j default).node.toNat < 150 * 2 ^ 121) ∧
   (∀ j m,((f.terminal.getD j default).one.values.getD m 0).toNat < 150 * 2 ^ 121) ∧
   (∀ j m,((f.terminal.getD j default).two.values.getD m 0).toNat < 150 * 2 ^ 121) ∧
   (∀ j,(f.ring.ends.getD j 0).toNat < 150 * 2 ^ 121) ∧
   (∀ i j m,(((f.ring.steps.getD i []).getD j default).values.getD m 0).toNat < 150 * 2 ^ 121) ∧
   (∀ o j,((f.roots.getD o default).ends.getD j 0).toNat < 150 * 2 ^ 121) ∧
   (∀ o i j m,((((f.roots.getD o default).steps.getD i []).getD j default).values.getD m 0).toNat <
     150 * 2 ^ 121):=by
 have hts_nodes : ∀ j,((ts.map Terminal.node).getD j 0).toNat < 150 * 2 ^ 121:=by
   intro j
   by_cases hj : j < ts.length
   · rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj,
       Option.map_some,Option.getD_some]
     have htj:=(hts j).1
     rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some] at htj
     exact htj
   · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (by omega),
       Option.map_none,Option.getD_none]
     exact node_zero_lt121
 have hrs : (∀ j,(rs.ends.getD j 0).toNat < 150 * 2 ^ 121) ∧
     (∀ i j m,(((rs.steps.getD i []).getD j default).values.getD m 0).toNat < 150 * 2 ^ 121):=by
   rw [hrs_eq]
   exact collect_lt121 h (A156.Frozen.ringLevel (positionWord p))
     (fun i xs hxs=>ringLevel_lt121 h (positionWord p) i xs hxs) 38 _ hts_nodes
 have hos : ∀ o,
     (∀ j,((os.getD o default).ends.getD j 0).toNat < 150 * 2 ^ 121) ∧
     (∀ i j m,((((os.getD o default).steps.getD i []).getD j default).values.getD m 0).toNat <
       150 * 2 ^ 121):=by
   intro o
   rw [hos_eq,eval_many_getD_eq]
   split
   · apply collect_lt121 h (A156.Frozen.subLevel (positionWord p) o)
       (fun i xs hxs=>subLevel_lt121 h (positionWord p) o i xs hxs) 6
     intro j
     by_cases hj : j < 64
     · rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hj,
         Option.map_some,Option.getD_some]
       exact hrs.1 (A156.Frozen.entry o j)
     · rw [List.getD_eq_getElem?_getD,List.getElem?_map,
         List.getElem?_eq_none (by rw [List.length_range]; omega),
         Option.map_none,Option.getD_none]
       exact node_zero_lt121
   · refine ⟨fun j=>nil_getD_lt121 j,fun i j m => ?_⟩
     have h1 : ([] : List (List History)).getD i []=[]:=by
       rw [List.getD_eq_getElem?_getD,List.getElem?_nil,Option.getD_none]
     have h2 : ([] : List History).getD j default=default:=by
       rw [List.getD_eq_getElem?_getD,List.getElem?_nil,Option.getD_none]
     change (((([] : List (List History)).getD i []).getD j default).values.getD m 0).toNat <
       150 * 2 ^ 121
     rw [h1,h2]
     exact nil_getD_lt121 m
 exact ⟨fun j=>(hts j).1,fun j m=>(hts j).2.1 m,fun j m=>(hts j).2.2 m,
   hrs.1,hrs.2,fun o=>(hos o).1,fun o=>(hos o).2⟩
theorem forest_bounds (h : World) (seed : Key) (p : Position) :
   let f:=A156.Frozen.eval h (A156.Frozen.forest seed p)
   (∀ j,(f.terminal.getD j default).node.toNat < 150 * 2 ^ 121) ∧
   (∀ j m,((f.terminal.getD j default).one.values.getD m 0).toNat < 150 * 2 ^ 121) ∧
   (∀ j m,((f.terminal.getD j default).two.values.getD m 0).toNat < 150 * 2 ^ 121) ∧
   (∀ j,(f.ring.ends.getD j 0).toNat < 150 * 2 ^ 121) ∧
   (∀ i j m,(((f.ring.steps.getD i []).getD j default).values.getD m 0).toNat < 150 * 2 ^ 121) ∧
   (∀ o j,((f.roots.getD o default).ends.getD j 0).toNat < 150 * 2 ^ 121) ∧
   (∀ o i j m,((((f.roots.getD o default).steps.getD i []).getD j default).values.getD m 0).toNat <
     150 * 2 ^ 121):=by
 have hf : A156.Frozen.eval h (A156.Frozen.forest seed p) =
     ⟨A156.Frozen.eval h (A156.Frozen.many (A156.Frozen.bottom seed (positionWord p)) 2053 0),
      A156.Frozen.eval h (A156.Frozen.collect (A156.Frozen.ringLevel (positionWord p)) 38
        ((A156.Frozen.eval h (A156.Frozen.many (A156.Frozen.bottom seed (positionWord p)) 2053 0)).map Terminal.node)),
      A156.Frozen.eval h (A156.Frozen.many (fun o=>A156.Frozen.collect
        (A156.Frozen.subLevel (positionWord p) o) 6
        ((List.range 64).map fun j =>
          (A156.Frozen.eval h (A156.Frozen.collect (A156.Frozen.ringLevel (positionWord p)) 38
            ((A156.Frozen.eval h (A156.Frozen.many (A156.Frozen.bottom seed (positionWord p)) 2053 0)).map Terminal.node))).ends.getD
            (A156.Frozen.entry o j) 0)) (owners p) 0)⟩:=by
   unfold A156.Frozen.forest
   rw [A156.Frozen.eval_bind,A156.Frozen.eval_bind,A156.Frozen.eval_bind,A156.Frozen.eval_pure]
 have hts : ∀ j,
     let t:=(A156.Frozen.eval h (A156.Frozen.many (A156.Frozen.bottom seed (positionWord p)) 2053 0)).getD j default
     t.node.toNat < 150 * 2 ^ 121 ∧
     (∀ m,(t.one.values.getD m 0).toNat < 150 * 2 ^ 121) ∧
     (∀ m,(t.two.values.getD m 0).toNat < 150 * 2 ^ 121):=by
   intro j
   dsimp only
   rw [eval_many_getD_eq]
   split
   · exact bottom_lt121 h seed (positionWord p) j
   · exact ⟨node_zero_lt121,nil_getD_lt121,nil_getD_lt121⟩
 dsimp only
 rw [hf]
 exact forest_bounds_body h p _ _ _ hts rfl rfl
theorem forest_ftsChains_lt (h : World) (seed : Key) (d : Draw) (i : Nat) :
   ((A156.Frozen.ftsChains d (A156.Frozen.eval h (A156.Frozen.forest seed d.pos))).getD i 0).toNat <
     150 * 2 ^ 121:=by
 have hb:=forest_bounds h seed d.pos
 dsimp only at hb
 generalize A156.Frozen.eval h (A156.Frozen.forest seed d.pos)=f at hb ⊢
 unfold A156.Frozen.ftsChains
 dsimp only
 have hlen1 : ((List.range 6).map (fun k =>
     A156.Frozen.takeChain (f.roots.getD d.owner.val default) k
       (A156.Frozen.rootSibling d k) (A156.Fts.ownerDepth k) ((A156.Frozen.rootWord d).getD k 0))).length=6:=by
   simp
 have hlen2 : ((List.range 38).map (fun k =>
     A156.Frozen.takeChain f.ring k
       (A156.Frozen.ringSibling d k) 8 (A156.Frozen.ringDigit d k))).length=38:=by
   simp
 by_cases hi1 : i < 6
 · rw [List.getD_eq_getElem?_getD,
     List.getElem?_append_left (by rw [List.length_append,hlen1,hlen2]; omega),
     List.getElem?_append_left (by omega),
     List.getElem?_map,List.getElem?_range hi1,Option.map_some,Option.getD_some]
   exact hb.2.2.2.2.2.2 d.owner.val i (A156.Frozen.rootSibling d i) _
 · by_cases hi2 : i < 44
   · rw [List.getD_eq_getElem?_getD,
       List.getElem?_append_left (by rw [List.length_append,hlen1,hlen2]; omega),
       List.getElem?_append_right (by omega),hlen1,
       List.getElem?_map,List.getElem?_range (by omega : i - 6 < 38),
       Option.map_some,Option.getD_some]
     exact hb.2.2.2.2.1 (i - 6) (A156.Frozen.ringSibling d (i - 6)) _
   · by_cases hi3 : i=44
     · subst hi3
       rw [List.getD_eq_getElem?_getD,
         List.getElem?_append_right (by rw [List.length_append,hlen1,hlen2]; decide),
         List.length_append,hlen1,hlen2,
         show 44 - (6 + 38)=0 by decide,List.getElem?_cons_zero,Option.getD_some]
       exact hb.2.1 (A156.Frozen.site d 38) _
     · by_cases hi4 : i=45
       · subst hi4
         rw [List.getD_eq_getElem?_getD,
           List.getElem?_append_right (by rw [List.length_append,hlen1,hlen2]; decide),
           List.length_append,hlen1,hlen2,
           show 45 - (6 + 38)=1 by decide,List.getElem?_cons_succ,List.getElem?_cons_zero,
           Option.getD_some]
         exact hb.2.2.1 (A156.Frozen.site d 38) _
       · have hge : 46 ≤ i := by omega
         rw [List.getD_eq_getElem?_getD,
           List.getElem?_eq_none (by simp; omega),
           Option.getD_none]
         exact node_zero_lt121
end A156.Fts
end
section
namespace A156.Frozen
open A156.Flow A156.Sampling A156.Window A156.Trace A156.Detach A156.Paid
abbrev Matched:=List Node × Option Pick
def witnessRows (p : Job (List Node)) (f : List Node→ Job (Option Pick)) : Job Matched :=
 link p fun rs=>link (f rs) fun v => .done (rs,v)
def retained (k : Key) : Job Matched :=
 witnessRows (topRows k) (fun rs=>(topMatch rs).run)
def forget (v : Matched) : Tab:=(v.1,v.2.map (projectTop v.1))
def generate (sk : Secret) : Job Key :=
 link (retained (seedOf sk)) fun v => .ask (rootKey (root (forget v))) fun z => .done (pkOf z)
def withTop (pack : Packer) (v : Matched):=renderWith pack (v.2.getD default)
def signFull (pack : Packer) (sk : Secret) (m : Message) : Job (Option Signature) :=
 link (retained (seedOf sk)) fun v =>
  after (signer (withTop pack v)) sk m (2^26) (forget v)
def chosen (pack : Packer) (sk : Secret) (h : World) :=
 withTop pack (play h (retained (seedOf sk))).2
attribute [local irreducible] topRows topMatch prepare finish pull save after scan attempt stage
 search fullLeaf upper body
variable (render : Renderer) (pack : Packer) (sk : Secret) (h : World) (m : Message)
theorem mapped (rs : List Node) :
  play h (choose rs).run =
  ((play h (topMatch rs).run).1,(play h (topMatch rs).run).2.map (projectTop rs)):=by
 change play h (link (topMatch rs).run (fun v => .done (v.map (projectTop rs))))=_
 rw [play_link]
 simp only [play,List.append_nil]
theorem match_eq (rs : List Node) : (signer render).chooseTop rs=(choose rs).run:=rfl
private theorem project_rows (s : Signer Material) (p : Job (List Node))
  (f : List Node→ Job (Option Pick)) (he : ∀ rs,play h (s.chooseTop rs) =
   ((play h (f rs)).1,(play h (f rs)).2.map (projectTop rs))) :
  play h (link p (Flow.choose s)) =
   ((play h (witnessRows p f)).1,forget (play h (witnessRows p f)).2):=by
 simp only [witnessRows,Flow.choose,play_link,he,play,List.append_nil,forget]
theorem table_eq (k : Key) :
  play h (table (signer render) k) =
   ((play h (retained k)).1,forget (play h (retained k)).2):=by
 exact project_rows h (signer render) (topRows k) (fun rs=>(topMatch rs).run)
  (fun rs=>(congrArg (play h) (match_eq render rs)).trans (mapped h rs))
attribute [local irreducible] retained table
theorem key_eq : play h (generate sk)=play h (keygen (signer render) sk):=by
 rw [generate,keygen,play_link,play_link,table_eq]
theorem sign_eq :
  play h (signFull pack sk m)=play h (sign (signer (chosen pack sk h)) sk m):=by
 rw [signFull,sign,runSign,play_link,play_link,table_eq]
 rfl
theorem same_prefix :
  let t:=play h (retained (seedOf sk))
  let rootQuery:=rootKey (root (forget t.2))
  (play h (generate sk)).1=t.1 ++ [(rootQuery,h rootQuery)] ∧
  ∃ rest,(play h (signFull pack sk m)).1=t.1 ++ rest:=by
 dsimp only
 rw [generate,signFull,play_link,play_link]
 exact ⟨rfl,_,rfl⟩
theorem top_miss (noneTop : (play h (retained (seedOf sk))).2.2=none) :
  play h (signFull pack sk m)=((play h (retained (seedOf sk))).1,none):=by
 rw [signFull,play_link]
 dsimp only [forget]
 rw [noneTop]
 simp only [Option.map_none,after,play,List.append_nil]
end A156.Frozen
end
section
namespace A156.Frozen
open A156.Flow A156.Sampling A156.Window A156.Trace A156.Detach A156.Paid
open A156.Codec (CodecValue)
attribute [local irreducible] topRows topMatch choose prepare pull save upper
 body search judge launch advance table retained
variable (a b : Renderer) (h : World) (k : Key) (t : Top) (d : Draw)
private theorem stage_log (l : Layer) (x : Material)
  (f g : Material→ Job (Nat ⊕ CodecValue))
  (eq : ∀ y,(play h (f y)).1=(play h (g y)).1) :
  (play h (stage (signer a) k t d l x f)).1 =
  (play h (stage (signer b) k t d l x g)).1:=by
 simp only [stage,signer,play_link]
 split <;> split <;> simp only [play,eq]
attribute [local irreducible] stage
theorem attempt_log (rs : Nodes) (r : Salt) :
  (play h (attempt (signer a) k rs t r d)).1 =
  (play h (attempt (signer b) k rs t r d)).1:=by
 unfold attempt
 refine stage_log a b h k t d 0 blank _ _ (fun x =>
  stage_log a b h k t d 1 x _ _ (fun y =>
  stage_log a b h k t d 2 y _ _ (fun z =>
  stage_log a b h k t d 3 z _ _ ?_)))
 intro w
 have fin (render : Renderer) :
   (play h ((signer render).finish k t r d w)).1 =
   (play h (upper k d.pos.f3.val).run).1:=by
  change (play h (link (upper k d.pos.f3.val).run
   (fun v => .done (render r d (body d t w.saved v))))).1=_
  rw [play_link]
  simp only [play,List.append_nil]
 simp only [play_link,fin,play]
def choice (x : Hit CodecValue):=x.map (fun v=>(v.1,v.2.1))
def observe {A : Type} (p : Job (Option A)) (h : World) :=
  ((play h p).1,(play h p).2.isSome)
private theorem retry (ta : Target) (msg : Message) (r : Salt)
   (f g : Attempt CodecValue)
   (logs : ∀ v e,(play h (f v e)).1=(play h (g v e)).1)
   (code : ∀ v e,outcome (play h (f v e)).2=outcome (play h (g v e)).2)
   (n i j : Nat) (dead : Dead) :
   (play h (scan ta msg r f n i j dead)).1=(play h (scan ta msg r g n i j dead)).1 ∧
   choice (play h (scan ta msg r f n i j dead)).2=choice (play h (scan ta msg r g n i j dead)).2:=by
 induction n generalizing i j dead with
 | zero=>exact ⟨rfl,rfl⟩
 | succ n ih =>
   simp only [scan,play]
   split
   · let e := readDraw (h (hashMsg (salt r i) msg))
     have same:=code (salt r i) e
     simp only [play_link,logs]
     unfold e at same
     cases left : (play h (f (salt r i) (readDraw (h (hashMsg (salt r i) msg))))).2 <;>
       cases right : (play h (g (salt r i) (readDraw (h (hashMsg (salt r i) msg))))).2 <;>
         simp only [left,right,outcome] at same <;> try contradiction
     · cases Option.some.inj same
       dsimp only
       split
       · exact ⟨rfl,rfl⟩
       · simp only [(ih _ _ _).1,(ih _ _ _).2,and_self]
     · exact ⟨rfl,rfl⟩
   · simp only [(ih _ _ _).1,(ih _ _ _).2,and_self]
attribute [local irreducible] attempt scan
theorem same_choice (rs : Nodes) (msg : Message) (r : Salt) (n i j : Nat) (dead : Dead) :
  let f:=attempt (signer a) k rs t
  let g:=attempt (signer b) k rs t
  (play h (scan t.target msg r f n i j dead)).1=(play h (scan t.target msg r g n i j dead)).1 ∧
  choice (play h (scan t.target msg r f n i j dead)).2 =
   choice (play h (scan t.target msg r g n i j dead)).2 :=
 retry h t.target msg r _ _ (fun v e=>attempt_log a b h k t e rs v)
  (fun v e=>(agrees a h k t rs v e).trans (agrees b h k t rs v e).symm) n i j dead
variable (sk : Secret) (msg : Message)
private theorem after_run (s : Signer Material) (rs : Nodes) (top : Top) (n : Nat) :
  let q:=secretMsg (prfOf sk) msg
  let p:=scan top.target msg (starts sk h msg) (attempt s (seedOf sk) rs top) n 0 0 ⟨[],[]⟩
  observe (after s sk msg n (rs,some top)) h=((q,h q)::(play h p).1,(play h p).2.isSome):=by
 simp only [observe,after,play,play_link,encoded,Option.isSome_map,starts,List.append_nil]
private theorem after_eq (sa sb : Signer Material) (u : Tab) (n : Nat)
   (proof : ∀ (rs : Nodes) (top : Top),
     let x:=scan top.target msg (starts sk h msg) (attempt sa (seedOf sk) rs top) n 0 0 ⟨[],[]⟩
     let y:=scan top.target msg (starts sk h msg) (attempt sb (seedOf sk) rs top) n 0 0 ⟨[],[]⟩
     (play h x).1=(play h y).1∧choice (play h x).2=choice (play h y).2) :
   observe (after sa sk msg n u) h=observe (after sb sk msg n u) h:=by
 rcases u with ⟨rs,_ | top⟩
 · rfl
 have same:=proof rs top
 have someEq:=congrArg Option.isSome same.2
 simp only [choice,Option.isSome_map] at someEq
 rw [after_run,after_run,same.1,someEq]
theorem after_obs (u : Tab) (n : Nat) :
  observe (after (signer a) sk msg n u) h=observe (after (signer b) sk msg n u) h :=
 after_eq h sk msg (signer a) (signer b) u n (fun rs top =>
  same_choice a b h (seedOf sk) top rs msg (starts sk h msg) n 0 0 ⟨[],[]⟩)
attribute [local irreducible] after
private theorem bind_obs {A B : Type} (x : Job A) (f : A→ Job (Option B)) :
    observe (link x f) h =
      ((play h x).1 ++ (observe (f (play h x).2) h).1,(observe (f (play h x).2) h).2):=by
  simp only [observe,play_link]
theorem render_obs :
  observe (sign (signer a) sk msg) h=observe (sign (signer b) sk msg) h:=by
 have e:=after_obs a b h sk msg (forget (play h (retained (seedOf sk))).2) (2^26)
 simp only [sign,runSign,bind_obs,table_eq,e]
theorem physical (pack : Packer) :
  observe (signFull pack sk msg) h=observe (sign (signer a) sk msg) h:=by
 apply Eq.trans _ (render_obs (chosen pack sk h) a h sk msg)
 rw [observe,observe,sign_eq]
theorem same_failure (pack : Packer) :
  (play h (signFull pack sk msg)).2=none ↔
  (play h (sign (signer a) sk msg)).2=none:=by
 have e:=congrArg Prod.snd (physical a h sk msg pack)
 change (play h (signFull pack sk msg)).2.isSome =
   (play h (sign (signer a) sk msg)).2.isSome at e
 rw [← Option.isNone_iff_eq_none,← Option.isNone_iff_eq_none,← Option.isSome_eq_false_iff,
  ← Option.isSome_eq_false_iff,e]
end A156.Frozen
end

