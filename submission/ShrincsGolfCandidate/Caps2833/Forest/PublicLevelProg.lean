import ShrincsGolfCandidate.Caps2833.Forest.PublicTraceTypes
import ShrincsGolfCandidate.Caps2833.Verify.LayerProduct

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address Blind PacketWords OracleComp OracleSpec F5_2871.SecPlanting F5_2871.SecTransfer
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
noncomputable section

abbrev slice (p:Position) (r:Fin 12) (o c i k x n:Nat):OracleComp HashSpec Nat:=
  walkM p (chainTag r o c i 0) 28 k x n
abbrev mergeQ (p:Position) (r:Fin 12) (o c i a b:Nat):Query:=
  hashAt p (mergeTag r o c (i/2)) (pairAt i a b).1 (pairAt i a b).2
def levelProg (p:Position) (r:Fin 12) (o c i lim digit x y:Nat):OracleComp HashSpec Nat:=do
  let a←slice p r o c i 0 x lim
  let b←slice p r o c (i^^^1) (lim-digit) y digit
  let raw←query (mergeQ p r o c i a b)
  return project false raw

theorem chain_start_row (d:Decoded) (r:Fin 12) (c i:Nat) :
    12+ChainDisclosure.baseTag d r+c*2^20+i*2^23=chainTag r (ownerAt d r) c i 0:=by
  have add (a b c e stride:Nat):12+(a+b)+c+e=12+a+b+c+e+0*stride:=by omega
  exact add _ _ _ _ (2^28)

theorem merge_row_tag (d:Decoded) (r:Fin 12) (c i:Nat):
    16+ChainDisclosure.baseTag d r+c*2^20+i*2^23=mergeTag r (ownerAt d r) c i:=by
  have add (a b c e:Nat):16+(a+b)+c+e=16+a+b+c+e:=by omega
  exact add _ _ _ _

theorem level_program (d:Decoded) (r:Fin 12) (op:Nat→Nat) (u j:Nat) (rt:d.route=(canonical d.position).route):
    let c:=rowDepth r-1-j
    ChainDisclosure.levelOp d r op u j=levelProg d.position r (ownerAt d r) c (d.leaves r>>>j) (cap d.position r c)
      (d.digits r c) u (op (offset r+(guarded r).toNat+c)):=by
  dsimp only
  unfold ChainDisclosure.levelOp levelProg
  simp only [slice,walkM,mergeQ,hashAt,pairAt,chain_start_row,merge_row_tag,rowLimit,cap,←rt]
  try rfl

theorem both_merge {E:Finset Query} {t:Table Vertex} {b:Words E} {s:Cache Vertex} (ctx:OriginsAt E t b s)
    (p:Position) (r:Fin 12) (o c i a v:Nat) (ho:o<nOwners (canonical p) r) (hc:c<rowDepth r) (hi:i<2^(c+1))
    (xa:a<Logical.ChainSize) (xv:v<Logical.ChainSize)
    (memo:s.memo (mergeQ p r o c i a v)=some (originHash E t b (mergeQ p r o c i a v)))
    (eq:project false (originHash E t b (mergeQ p r o c i a v))=projected t p (mergeTag r o c (i/2))):
    Evident t s.seen (term (outputFrom p (chainTag r o c i (cap p r c-1)))) a ∧
    Evident t s.seen (term (outputFrom p (chainTag r o c (i^^^1) (cap p r c-1)))) v:=by
  apply pairProp (fun idx z=>Evident t s.seen (term (outputFrom p (chainTag r o c idx (cap p r c-1)))) z) i a v
  have inside:i/2<2^c:=by rw [Nat.pow_succ] at hi;omega
  have fit:(pairAt i a v).1<Logical.ChainSize ∧ (pairAt i a v).2<Logical.ChainSize:=by unfold pairAt;split <;>simp_all
  exact merge_back ctx p r o c (i/2) _ _ ho hc inside fit.1 fit.2 memo eq

theorem level_reads {E:Finset Query} {t:Table Vertex} {b:Words E} {s:Cache Vertex} (ctx:OriginsAt E t b s)
    (p:Position) (r:Fin 12) (o c i dig x y:Nat) (ho:o<nOwners (canonical p) r) (hc:c<rowDepth r) (hi:i<2^(c+1))
    (fx:x<Logical.ChainSize) (fy:y<Logical.ChainSize)
    (memo:memoFor (originHash E t b) s (levelProg p r o c i (cap p r c) dig x y))
    (eq:evalWithAnswerFn (originHash E t b) (levelProg p r o c i (cap p r c) dig x y)=projected t p (mergeTag r o c (i/2))):
    let h:=originHash E t b
    let lim:=cap p r c
    let l:=slice p r o c i 0 x lim
    let m:=slice p r o c (i^^^1) (lim-dig) y dig
    memoFor h s l ∧ memoFor h s m ∧
    Evident t s.seen (term (outputFrom p (chainTag r o c i (lim-1)))) (evalWithAnswerFn h l) ∧
    Evident t s.seen (term (outputFrom p (chainTag r o c (i^^^1) (lim-1)))) (evalWithAnswerFn h m):=by
  intro h lim l m
  let a:=evalWithAnswerFn h l
  let v:=evalWithAnswerFn h m
  let q:=mergeQ p r o c i a v
  unfold levelProg at memo eq
  obtain ⟨hl,rest⟩:=mem_bind h s l _ memo
  obtain ⟨hm,mq⟩:=mem_bind h s m _ rest
  have head:=mem_query h s q _ mq
  have out:project false (h q)=projected t p (mergeTag r o c (i/2)):=by
    simp only [evalWithAnswerFn_bind] at eq
    exact eq
  exact ⟨hl,hm,both_merge ctx p r o c i a v ho hc hi (walk_small h _ _ _ _ _ _ fx) (walk_small h _ _ _ _ _ _ fy) head.1 out⟩
#print axioms level_reads
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address Blind PacketWords OracleComp OracleSpec F5_2871.SecPlanting F5_2871.SecTransfer
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
noncomputable section

abbrev heightTerm (d:Decoded) (r:Fin 12) (j:Nat):Arg:=term (treeInput d.position r (ownerAt d r) j (d.leaves r>>>j))
abbrev siblingAtWire (r:Fin 12) (j:Nat):Nat:=offset r+(guarded r).toNat+(rowDepth r-(j+1))

theorem slice_back {E:Finset Query} {t:Table Vertex} {b:Words E} {s:Cache Vertex} (ctx:OriginsAt E t b s)
    (p:Position) (r:Fin 12) (o c i k x n:Nat) (ho:o<nOwners (canonical p) r) (hc:c<rowDepth r) (hi:i<2^(c+1))
    (endPhase:k+n=cap p r c) (fit:x<Logical.ChainSize)
    (memo:memoFor (originHash E t b) s (slice p r o c i k x n))
    (endVal:Evident t s.seen (term (outputFrom p (chainTag r o c i (cap p r c-1))))
      (evalWithAnswerFn (originHash E t b) (slice p r o c i k x n))):
    Evident t s.seen (term (chainInput p (chainTag r o c i 0) 28 (chainStart p r o c i) k)) x:=by
  apply chain_back _ t s p (chainTag r o c i 0) 28 (chainStart p r o c i) k x n fit
  · intro j low high
    apply internal_back ctx p r o c i j ho hc hi
    omega
  · exact memo
  · rw [endPhase,chain_ending _ _ _ _ _ (level_pos p r c hc),chain_delay p]
    exact (walk_eval (originHash E t b) p (chainTag r o c i 0) 28 k x n) ▸ endVal

theorem level_back {E:Finset Query} {t:Table Vertex} {b:Words E} {s:Cache Vertex} (ctx:OriginsAt E t b s)
    (d:Decoded) (raw:BitVec 256) (hit:decode raw=some d) (r:Fin 12) (op:Nat→Nat)
    (j cur:Nat) (hj:j<rowDepth r) (small:cur<Logical.ChainSize) (bound:∀i,i<49→ op i<Logical.ChainSize)
    (memo:memoFor (originHash E t b) s (ChainDisclosure.levelOp d r op cur j))
    (endVal:(heightTerm d r (j+1)).read t=evalWithAnswerFn (originHash E t b) (ChainDisclosure.levelOp d r op cur j)):
    Evident t s.seen (heightTerm d r j) cur ∧ Evident t s.seen (term (siblingInput d r j)) (op (siblingAtWire r j)):=by
  let p:=d.position
  let o:=ownerAt d r
  let i:=d.leaves r>>>j
  let c:=rowDepth r-(j+1)
  let lim:=cap p r c
  let dig:=d.digits r c
  let y:=op (siblingAtWire r j)
  let h:=originHash E t b
  have hc:c<rowDepth r:=by dsimp[c];omega
  have index:c+1=rowDepth r-j:=by dsimp[c];omega
  have ineq:rowDepth r-1-j=c:=by dsimp[c];omega
  have geometry:=decoded_limits _ _ hit
  have iRange:i<2^(c+1):=by rw [index];exact idx_fits r _ _ (geometry.2.1 r) hj
  have side:(i^^^1)<2^(c+1):=by rw[index];exact side_bound r _ _ (geometry.2.1 r) hj
  have ho:=row_fits hit r
  have bd:dig≤lim:=digit_bound hit r c (by omega)
  have by_:y<Logical.ChainSize:=bound _ (level_slot r c hc)
  have rt:d.route=(canonical d.position).route:=decoded_route raw d hit
  have prog:ChainDisclosure.levelOp d r op cur j=levelProg p r o c i lim dig cur y:=by
    have same:=level_program d r op cur j rt
    dsimp only at same
    simpa only [ineq] using same
  have projectedEnd:evalWithAnswerFn h (levelProg p r o c i lim dig cur y)=projected t p (mergeTag r o c (i/2)):=by
    have out:=endVal.symm
    rw [prog] at out
    unfold heightTerm treeInput at out
    rw [if_neg (Nat.succ_ne_zero _),parent_index] at out
    exact out
  obtain ⟨l,m,la,ma⟩:=level_reads ctx p r o c i dig cur y ho hc iRange small by_ (prog ▸ memo) projectedEnd
  have a:=slice_back ctx p r o c i 0 cur lim ho hc iRange (Nat.zero_add _) small l la
  have b':=slice_back ctx p r o c (i^^^1) (lim-dig) y dig ho hc side (by omega) by_ m ma
  have lStart:=level_start p r o j i hj
  have rStart:=level_start p r o j (i^^^1) hj
  change Evident t s.seen (term (chainStart p r o c i)) cur at a
  rw [lStart] at a
  rw [rStart] at b'
  exact ⟨a,b'⟩
#print axioms level_back
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest Verify F5Caps2833 Blind PacketWords OracleComp OracleSpec
set_option autoImplicit false
noncomputable section

theorem verifier_memo_prefix (h:Hash) (cache:Cache Vertex) (pk:PublicKey) (msg:Message) (bytes:Wire.Raw)
    (queries:∀q∈SecretRead.reads h (OracleProgram.program pk msg bytes), cache.memo q=some (h q)):
    memoFor h cache (verifyForestM bytes msg):=by
  unfold OracleProgram.program at queries
  exact (mem_bind h cache (verifyForestM bytes msg) _ queries).1

#print axioms verifier_memo_prefix
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address Blind PacketWords OracleComp OracleSpec F5_2871.SecPlanting F5_2871.SecTransfer
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
noncomputable section

abbrev levelsM (d:Decoded) (r:Fin 12) (op:Nat→Nat) (start n:Nat):OracleComp HashSpec Nat:=
  (List.range n).foldlM (ChainDisclosure.levelOp d r op) start

theorem levels_succ (d:Decoded) (r:Fin 12) (op:Nat→Nat) (start n:Nat):
    levelsM d r op start (n+1)=(levelsM d r op start n >>= fun cur=>ChainDisclosure.levelOp d r op cur n):=by
  simp only [levelsM,List.range_succ,List.foldlM_append,List.foldlM_cons,List.foldlM_nil,bind_pure]

theorem step_small (h:Hash) (d:Decoded) (r:Fin 12) (op:Nat→Nat) (cur j:Nat):
    evalWithAnswerFn h (ChainDisclosure.levelOp d r op cur j)<Logical.ChainSize:=by
  unfold ChainDisclosure.levelOp
  simp only [evalWithAnswerFn_bind,evalWithAnswerFn_pure]
  exact Logical.project_lt 113 _

theorem levels_small (h:Hash) (d:Decoded) (r:Fin 12) (op:Nat→Nat) (cur n:Nat) (small:cur<Logical.ChainSize):
    evalWithAnswerFn h (levelsM d r op cur n)<Logical.ChainSize:=by
  cases n with
  | zero=>exact small
  | succ n=>rw [levels_succ,evalWithAnswerFn_bind];exact step_small ..

theorem heights_back {E:Finset Query} {t:Table Vertex} {b:Words E} {s:Cache Vertex} (ctx:OriginsAt E t b s)
    (d:Decoded) (raw:BitVec 256) (hit:decode raw=some d) (r:Fin 12) (op:Nat→Nat)
    (start n:Nat) (size:n+1≤rowDepth r) (small:start<Logical.ChainSize) (bound:∀i,i<49→ op i<Logical.ChainSize)
    (memo:memoFor (originHash E t b) s (levelsM d r op start (n+1)))
    (endVal:(heightTerm d r (n+1)).read t=evalWithAnswerFn (originHash E t b) (levelsM d r op start (n+1))):
    Evident t s.seen (heightTerm d r 0) start ∧
       ∀j,j<n+1→ Evident t s.seen (term (siblingInput d r j)) (op (siblingAtWire r j)):=by
  let h:=originHash E t b
  induction n with
  | zero=>
    rw [levels_succ] at memo endVal
    obtain ⟨_,m⟩:=mem_bind h s _ _ memo
    rw [evalWithAnswerFn_bind] at endVal
    have result:=level_back ctx d raw hit r op 0 start (by omega) small bound m endVal
    refine ⟨result.1,?_⟩
    intro j lt
    have eq:j=0:=by omega
    exact eq ▸ result.2
  | succ n ih=>
    rw [levels_succ] at memo endVal
    let cur:=evalWithAnswerFn h (levelsM d r op start (n+1))
    obtain ⟨mp,ms⟩:=mem_bind h s _ _ memo
    rw [evalWithAnswerFn_bind] at endVal
    obtain ⟨ev,last⟩:=level_back ctx d raw hit r op (n+1) cur (by omega) (levels_small h d r op start _ small) bound ms endVal
    obtain ⟨first,previous⟩:=ih (by omega) mp ev.1
    refine ⟨first,?_⟩
    intro j lt
    by_cases eq:j=n+1
    · exact eq ▸ last
    · exact previous j (by omega)
#print axioms heights_back
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address Blind PacketWords OracleComp OracleSpec F5_2871.SecPlanting F5_2871.SecTransfer
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
noncomputable section

private theorem guard_eq {raw:BitVec 256}{d:Decoded}(hit:decode raw=some d)(r:Fin 12)(op:Nat→Nat)
    (on:guarded r=true):
    ChainDisclosure.guardM d r op=walkM d.position (guardTag r (ownerAt d r) (d.leaves r) 0) 24
      (cap d.position r (rowDepth r)-d.digits r (rowDepth r)) (op (offset r)) (d.digits r (rowDepth r)):=by
  have rt:d.route=(canonical d.position).route:=decoded_route raw d hit
  simp only [ChainDisclosure.guardM,on,if_true,rowLimit,cap,←rt]
  rw [show 4+ChainDisclosure.baseTag d r+d.leaves r*2^20=guardTag r (ownerAt d r) (d.leaves r) 0 from guard_start_eq ..]

theorem row_head_back {E:Finset Query}{t:Table Vertex}{b:Words E}{s:Cache Vertex}
    (ctx:OriginsAt E t b s)(d:Decoded)(raw:BitVec 256)(hit:decode raw=some d)(r:Fin 12)(op:Nat→Nat)(cur:Nat)
    (small:∀i:Nat, i<49 → op i<Logical.ChainSize)(sc:cur<Logical.ChainSize)(last:r.val=11→cur=0)
    (seen:memoFor (originHash E t b) s (ChainDisclosure.guardM d r op))
    (leaf:let g:=evalWithAnswerFn (originHash E t b) (ChainDisclosure.guardM d r op)
          let q:=ChainDisclosure.leafQ d r g cur
          s.memo q=some (originHash E t b q))
    (parent:let g:=evalWithAnswerFn (originHash E t b) (ChainDisclosure.guardM d r op)
            let q:=ChainDisclosure.leafQ d r g cur
            Evident t s.seen (term (treeInput d.position r (ownerAt d r) 0 (d.leaves r))) (project false (originHash E t b q))):
    Evident t s.seen (term (leafNode d.position r (ownerAt d r) (d.leaves r)).y) cur ∧
    (guarded r=true→Evident t s.seen (term (guardInput d r)) (op (offset r))):=by
  let h:=originHash E t b
  let p:=d.position
  let o:=ownerAt d r
  let i:=d.leaves r
  let g:=evalWithAnswerFn h (ChainDisclosure.guardM d r op)
  have ss:offset r<49:=by
    have all:∀u:Fin 12,offset u<49:=by decide +kernel
    exact all r
  have iz:i<2^rowDepth r:=(decoded_limits raw d hit).2.1 r
  have oz:o<nOwners (canonical p) r:=row_fits hit r
  have off (no:guarded r=false):g=0:=by dsimp only [g];simp only [ChainDisclosure.guardM,no,Bool.false_eq_true,if_false];rfl
  have sg:g<Logical.ChainSize:=by
    cases on:guarded r with
    | false=>rw [off on];decide
    | true=>dsimp only [g];rw [guard_eq hit r op on];apply walk_small;exact small _ ss
  have qeq:ChainDisclosure.leafQ d r g cur=hashAt p (leafTag r o i) g cur:=by
    unfold ChainDisclosure.leafQ ChainDisclosure.baseTag hashAt leafTag
    rw [←Nat.add_assoc 8]
  have val:=parent.1.symm
  change project false (h (ChainDisclosure.leafQ d r g cur))=projected t p (leafTag r o i) at val
  dsimp only at leaf
  have res:=leaf_back ctx p r o i g cur oz iz sg sc off last (qeq ▸ leaf) (qeq ▸ val)
  refine ⟨res.2,?_⟩
  intro on
  let K:=cap p r (rowDepth r)
  let k:=d.digits r (rowDepth r)
  have kp:k≤K:=digit_bound hit r _ (by rw [on];simp)
  have pos:0<K:=by
    have chk:∀rt:Bool,∀j:Fin 12,guarded j=true→0<((rowCaps rt j)[rowDepth j]?).getD 0:=by decide +kernel
    exact chk _ r on
  have total:K-k+k=K:=by omega
  have bounds:∀j,K-k≤j→j<K-k+k→EdgeBack h t s p (guardTag r o i 0) 24 (guardStart p r o i) j:=
    fun j _ high=>guard_back ctx p r o i j oz on iz (by omega)
  have mem:memoFor h s (walkM p (guardTag r o i 0) 24 (K-k) (op (offset r)) k):=by rw [←guard_eq hit r op on];exact seen
  have endTerm:chainInput p (guardTag r o i 0) 24 (guardStart p r o i) (K-k+k)=(leafNode p r o i).x:=by
    rw [total,chain_ending _ _ _ _ _ pos,guard_delay p r o i (K-1)]
    simp only [leafNode,on,if_true];rfl
  have gv:g=chainM (m:=Id) h (flat p) (guardTag r o i 0) 24 (K-k) (op (offset r)) k:=by
    dsimp only [g];rw [guard_eq hit r op on];exact walk_eval ..
  exact chain_back h t s p (guardTag r o i 0) 24 (guardStart p r o i) (K-k) (op (offset r)) k (small _ ss) bounds mem
    (by rw [endTerm,←gv];exact res.1)

#print axioms row_head_back
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section

namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address F5Caps2833.Occupancy Blind PacketWords OracleComp OracleSpec F5_2871.SecPlanting F5_2871.SecTransfer
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

private theorem top_height {raw : BitVec 256} {d : Decoded} (hit : decode raw = some d)
    (t : Table Vertex) (r : Fin 12) :
    (heightTerm d r (rowDepth r)).read t =
      project false (publicAt t (headerSite (mergeTag r (ownerAt d r) 0 0) (flat d.position))) := by
  have size : 0 < rowDepth r := (show ∀ u : Fin 12, 0 < rowDepth u by decide +kernel) r
  have rootIdx : d.leaves r >>> rowDepth r = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt ((decoded_limits raw d hit).2.1 r)
  simp only [heightTerm,treeInput,rootIdx,if_neg (Nat.ne_of_gt size),Nat.sub_self]
  rfl

private theorem opening_position (r : Fin 12) (c : Fin 5) (active : ChainDisclosure.active r c) :
    (c.val = depth r → guarded r = true ∧ cutIndex r c = offset r) ∧
    (c.val ≠ depth r → rowDepth r - (c.val + 1) < rowDepth r ∧
      siblingAtWire r (rowDepth r - (c.val + 1)) = cutIndex r c) := by
  have all : ∀ (u : Fin 12) (v : Fin 5), ChainDisclosure.active u v →
    (v.val = depth u → guarded u = true ∧ cutIndex u v = offset u) ∧
    (v.val ≠ depth u → rowDepth u - (v.val + 1) < rowDepth u ∧
      siblingAtWire u (rowDepth u - (v.val + 1)) = cutIndex u v) := by
    unfold ChainDisclosure.active
    decide +kernel
  exact all r c active

/-- Invert one entire accepted row of the concrete hash transcript, including guarded rows 5 and 11. -/
theorem row_back : RowBack := by
  intro E t b s ctx d raw hit r op cur small sc last memo parent
  let h := originHash E t b
  let g := evalWithAnswerFn h (ChainDisclosure.guardM d r op)
  let q := ChainDisclosure.leafQ d r g cur
  let start := project false (h q)
  rw [ChainDisclosure.row_parts] at memo parent
  obtain ⟨guards,rest⟩ := mem_bind h s _ _ memo
  obtain ⟨leaf,levels⟩ := mem_query h s q _ rest
  have lengthPos : 0 < rowDepth r :=
    (show ∀ u : Fin 12, 0 < rowDepth u by decide +kernel) r
  have lengthEq : rowDepth r - 1 + 1 = rowDepth r := by omega
  have finalValue : (heightTerm d r (rowDepth r)).read t =
      evalWithAnswerFn h (levelsM d r op start (rowDepth r)) := by
    rw [top_height hit]
    rw [evalWithAnswerFn_bind,evalWithAnswerFn_bind] at parent
    exact parent.symm
  have finish := heights_back ctx d raw hit r op start (rowDepth r - 1) (by omega)
    (Logical.project_lt 113 _) small (lengthEq.symm ▸ levels) (lengthEq.symm ▸ finalValue)
  rw [lengthEq] at finish
  have bottom : Evident t s.seen (term (treeInput d.position r (ownerAt d r) 0 (d.leaves r))) start := by
    simpa only [heightTerm,Nat.shiftRight_zero] using finish.1
  have head := row_head_back ctx d raw hit r op cur small sc last guards leaf bottom
  refine ⟨head.1,?_⟩
  intro c active
  have place := opening_position r c active
  rw [openingTerm,(cutIndex_opening d r c active).2]
  split
  next endCol =>
    obtain ⟨on,loc⟩ := place.1 endCol
    rw [loc]
    exact head.2 on
  next internal =>
    obtain ⟨lt,atWire⟩ := place.2 internal
    simpa only [atWire] using finish.2 _ lt

#print axioms row_back
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end
