import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignOwnerModel
namespace ShrincsGolfCandidate.Sparse2928.SignOwnerMeaning
open ShrincsGolf OracleComp ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests PublicVerify PublicSign VerifyForestRows
set_option maxRecDepth 16000
set_option maxHeartbeats 850000
private theorem merged (r:Fin 11) (active:Prop) [Decidable active] (xs:List Label) (z:Label) (sz:xs.length=depth r.val) (i:Fin 180):
    (SignGuardIdeal.slice r active xs i).orElse (fun _=>SignGuardReduce.saved (SignOwnerConfig.slot r) (if active then some z else none) i) =
      SignGuardIdeal.slice r active (xs++[z]) i:=by
  let k:=baseSlot r.val
  have eqv:i=SignOwnerConfig.slot r ↔ i.val=k+xs.length:=⟨fun e=>by rw [e,sz];rfl,fun e=>by apply Fin.ext;rw [sz] at e;exact e⟩
  by_cases act:active
  · by_cases low : k ≤ i.val
    · simp only [SignGuardIdeal.slice,act,true_and,if_pos (show baseSlot r.val ≤ i.val from low),SignGuardReduce.saved,eqv,if_true]
      rcases lt_trichotomy (i.val-k) xs.length with lt|eq|gt
      · rw [List.getElem?_append_left lt,List.getElem?_eq_getElem lt,Option.orElse_some]
      · rw [List.getElem?_eq_none (by omega),Option.orElse_none,if_pos (by omega : i.val=k+xs.length),List.getElem?_append_right (by omega)]
        rw [show i.val-k-xs.length=0 by omega];rfl
      · rw [List.getElem?_eq_none (by omega),Option.orElse_none,if_neg (by omega : i.val≠k+xs.length),List.getElem?_eq_none (by simp only [List.length_append,List.length_cons,List.length_nil];omega)]
    · simp only [SignGuardIdeal.slice,act,true_and,if_neg (show ¬baseSlot r.val ≤ i.val from low),Option.orElse_none,SignGuardReduce.saved,eqv,if_neg (show i.val≠k+xs.length by omega)]
  · simp [SignGuardIdeal.slice,act,SignGuardReduce.saved]

theorem owner (h:Hash) (off:Nat) (sk:SecretKey) (co:DigestGate.Coordinates) (r:Fin 11) (who:Fin 256) (src:Table)
    (shape:GuardShape) (row:OpenRow shape) (next:Option Table)
    (aligned:SignGuardIdeal.Alignment shape row r (VerifyForestRowRun.index co r) (SignGuardGeometry.digit co r)
      (SignGuardGeometry.address co who) (BitVec.ofNat 64 who.val) (SignGuardGeometry.chosen co r) who.val)
    (leaves:∀ i:Nat,i<2^shape.depth→ SignLeafGeometry.fields h off sk co r who src i=
      let v:=evalWithAnswerFn h (guardedLeaf sk r row who.val i next)
      (v.1,if who.val=row.owner.addr ∧ i=row.edge.val then some v.2 else none)):
    let raw:=evalWithAnswerFn h (guardedRow sk r row who.val next)
    let a:=model h off sk co r who src
    a.plane 0=raw.1 ∧ raw.2.length=shape.depth+1 ∧ ∀ i,a.values i=SignGuardIdeal.slice r (who.val=row.owner.addr) raw.2 i:=by
  intro raw a
  let b (i:Nat):=evalWithAnswerFn h (guardedLeaf sk r row who.val i next)
  let ord:=extend zero (fun i:Fin (2^shape.depth)=>(b i.val).1)
  let f:=SignLeafGeometry.fields h off sk co r who src
  let xs:List Label:=[(b row.edge.val).2]
  let agg:=evalWithAnswerFn h ((List.finRange shape.depth).reverse.foldlM (guardLevel r row who.val) (ord,xs))
  have rawEq:raw=(agg.1 0,agg.2):=by
    simp only [raw,guardedRow,evalWithAnswerFn_bind,PublicKeygen.eval_gather,evalWithAnswerFn_pure];rfl
  have same:SignGuardIdeal.agreed (2^shape.depth) (fun i=>(f i).1) ord:=by
    intro i hi;simp only [f,leaves i hi,ord,extend,dif_pos hi,b]
  obtain ⟨zs,size,tail,root,slots⟩:=SignGuardIdeal.complete h shape row r _ _ _ _ _ who.val aligned (off+count r)
    (fun i=>(f i).1) ord xs same
  change agg.2=zs++xs at tail
  have captured (n:Nat) (within:n≤2^shape.depth):
      SignGuardNodes.opening (fun i=>(f i).2) n=(if who.val=row.owner.addr ∧ row.edge.val<n then some ((b row.edge.val).2) else none):=by
    induction n with
    | zero=>simp [SignGuardNodes.opening]
    | succ n ih=>
      rw [SignGuardNodes.opening,ih (by omega)]
      have z:=congrArg Prod.snd (leaves n (by omega))
      change (f n).2=(if who.val=row.owner.addr ∧ n=row.edge.val then some (b n).2 else none) at z
      rw [z];by_cases hit:who.val=row.owner.addr <;> simp [hit]
      by_cases k:n=row.edge.val
      · subst n;simp
      · simp [k,show row.edge.val≤n ↔ row.edge.val<n by omega]
  have choice:=captured (2^(depth r.val)) (le_of_eq (congrArg (fun d:Nat=>2^d) aligned.depth.symm))
  have elem:row.edge.val<2^(depth r.val):=lt_of_lt_of_eq row.edge.isLt (congrArg (fun d:Nat=>2^d) aligned.depth)
  simp only [elem,and_true] at choice
  rw [rawEq];change _ ∧ agg.2.length=_ ∧ ∀ i, _=SignGuardIdeal.slice r _ agg.2 i
  refine ⟨root,by simp [tail,xs,size],?_⟩
  intro i
  change ((SignGuardInner.result (fun _=>h) (off+count r) r (VerifyForestRowRun.index co r) (SignGuardGeometry.digit co r) (SignGuardGeometry.address co who) (BitVec.ofNat 64 who.val) (SignGuardGeometry.chosen co r) (fun j=>(f j).1)).values i).orElse (fun _=>SignGuardReduce.saved (SignOwnerConfig.slot r) (SignGuardNodes.opening (fun i=>(f i).2) _) i)=_
  rw [slots,choice,tail];exact merged r _ zs _ (size.trans aligned.depth) i
end ShrincsGolfCandidate.Sparse2928.SignOwnerMeaning
#print axioms ShrincsGolfCandidate.Sparse2928.SignOwnerMeaning.owner
